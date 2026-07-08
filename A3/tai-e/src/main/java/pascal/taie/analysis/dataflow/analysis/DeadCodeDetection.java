/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.analysis.dataflow.analysis;

import pascal.taie.analysis.MethodAnalysis;
import pascal.taie.analysis.dataflow.analysis.constprop.CPFact;
import pascal.taie.analysis.dataflow.analysis.constprop.ConstantPropagation;
import pascal.taie.analysis.dataflow.analysis.constprop.Value;
import pascal.taie.analysis.dataflow.fact.DataflowResult;
import pascal.taie.analysis.dataflow.fact.SetFact;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.analysis.graph.cfg.Edge;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.NewExp;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.AssignStmt;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;

import java.util.ArrayDeque;
import java.util.Comparator;
import java.util.List;
import java.util.Queue;
import java.util.Set;
import java.util.TreeSet;

public class DeadCodeDetection extends MethodAnalysis {

    public static final String ID = "deadcode";

    public DeadCodeDetection(AnalysisConfig config) {
        super(config);
    }

    @Override
    public Set<Stmt> analyze(IR ir) {
        // obtain CFG
        CFG<Stmt> cfg = ir.getResult(CFGBuilder.ID);
        // obtain result of constant propagation
        DataflowResult<Stmt, CPFact> constants =
                ir.getResult(ConstantPropagation.ID);
        // obtain result of live variable analysis
        DataflowResult<Stmt, SetFact<Var>> liveVars =
                ir.getResult(LiveVariableAnalysis.ID);
        // keep statements (dead code) sorted in the resulting set
        Set<Stmt> deadCode = new TreeSet<>(Comparator.comparing(Stmt::getIndex));
        // Your task is to recognize dead code in ir and add it to deadCode

        // Traverse the CFG from the entry, following only *reachable* control
        // flow. Statements that are never visited are unreachable (control-flow
        // unreachable code plus branches pruned by constant conditions).
        Set<Stmt> reachable = new TreeSet<>(Comparator.comparing(Stmt::getIndex));
        Queue<Stmt> workList = new ArrayDeque<>();
        workList.add(cfg.getEntry());
        reachable.add(cfg.getEntry());
        while (!workList.isEmpty()) {
            Stmt stmt = workList.poll();

            if (stmt instanceof If ifStmt) {
                // Evaluate the branch condition with constant propagation.
                Value cond = ConstantPropagation.evaluate(
                        ifStmt.getCondition(), constants.getInFact(stmt));
                if (cond.isConstant()) {
                    // Only one outgoing edge is feasible.
                    boolean taken = cond.getConstant() == 1;
                    for (Edge<Stmt> edge : cfg.getOutEdgesOf(stmt)) {
                        boolean isTrueEdge = edge.getKind() == Edge.Kind.IF_TRUE;
                        if (isTrueEdge == taken) {
                            addReachable(edge.getTarget(), reachable, workList);
                        }
                    }
                    continue;
                }
            } else if (stmt instanceof SwitchStmt switchStmt) {
                // Evaluate the switch selector with constant propagation.
                Value selector = ConstantPropagation.evaluate(
                        switchStmt.getVar(), constants.getInFact(stmt));
                if (selector.isConstant()) {
                    int value = selector.getConstant();
                    boolean matched = false;
                    for (var caseTarget : switchStmt.getCaseTargets()) {
                        if (caseTarget.first() == value) {
                            addReachable(caseTarget.second(), reachable, workList);
                            matched = true;
                        }
                    }
                    // No case matched: only the default branch is feasible.
                    if (!matched) {
                        addReachable(switchStmt.getDefaultTarget(),
                                reachable, workList);
                    }
                    continue;
                }
            }

            // A statement of the form "x = expr" is a dead assignment if x is
            // not live after the statement and expr has no side effect. The
            // statement is still reachable, but its result is dead code.
            if (stmt instanceof AssignStmt<?, ?> assign
                    && assign.getLValue() instanceof Var lhs) {
                SetFact<Var> live = liveVars.getOutFact(stmt);
                if (!live.contains(lhs) && hasNoSideEffect(assign.getRValue())) {
                    deadCode.add(stmt);
                }
            }

            // Continue traversal along all outgoing edges of the statement.
            for (Edge<Stmt> edge : cfg.getOutEdgesOf(stmt)) {
                addReachable(edge.getTarget(), reachable, workList);
            }
        }

        // Every statement that the reachable traversal never visited (except
        // the synthetic exit node) is unreachable dead code.
        for (Stmt stmt : ir) {
            if (!reachable.contains(stmt)) {
                deadCode.add(stmt);
            }
        }
        return deadCode;
    }

    /**
     * Marks {@code stmt} as reachable and enqueues it for traversal if it has
     * not been visited yet.
     */
    private static void addReachable(Stmt stmt, Set<Stmt> reachable,
                                     Queue<Stmt> workList) {
        if (reachable.add(stmt)) {
            workList.add(stmt);
        }
    }

    /**
     * @return true if given RValue has no side effect, otherwise false.
     */
    private static boolean hasNoSideEffect(RValue rvalue) {
        // new expression modifies the heap
        if (rvalue instanceof NewExp ||
                // cast may trigger ClassCastException
                rvalue instanceof CastExp ||
                // static field access may trigger class initialization
                // instance field access may trigger NPE
                rvalue instanceof FieldAccess ||
                // array access may trigger NPE
                rvalue instanceof ArrayAccess) {
            return false;
        }
        if (rvalue instanceof ArithmeticExp) {
            ArithmeticExp.Op op = ((ArithmeticExp) rvalue).getOperator();
            // may trigger DivideByZeroException
            return op != ArithmeticExp.Op.DIV && op != ArithmeticExp.Op.REM;
        }
        return true;
    }
}
