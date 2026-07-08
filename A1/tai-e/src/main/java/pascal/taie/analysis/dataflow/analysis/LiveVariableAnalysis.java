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

import pascal.taie.analysis.dataflow.fact.SetFact;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.exp.LValue;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Stmt;

import java.util.Optional;

/**
 * Implementation of classic live variable analysis.
 */
public class LiveVariableAnalysis extends
        AbstractDataflowAnalysis<Stmt, SetFact<Var>> {

    public static final String ID = "livevar";

    public LiveVariableAnalysis(AnalysisConfig config) {
        super(config);
    }

    @Override
    public boolean isForward() {
        return false;
    }

    @Override
    public SetFact<Var> newBoundaryFact(CFG<Stmt> cfg) {
        // For backward analysis, the boundary fact is the OUT fact of the
        // exit node, which for live variable analysis is the empty set.
        return new SetFact<>();
    }

    @Override
    public SetFact<Var> newInitialFact() {
        // Initialize non-boundary facts to the empty set (bottom for a
        // may-analysis whose meet is set union).
        return new SetFact<>();
    }

    @Override
    public void meetInto(SetFact<Var> fact, SetFact<Var> target) {
        // Live variable analysis is a may-analysis: the meet operator
        // is set union.
        target.union(fact);
    }

    @Override
    public boolean transferNode(Stmt stmt, SetFact<Var> in, SetFact<Var> out) {
        // Backward transfer: IN[s] = use(s) U (OUT[s] - def(s)).
        // Compute the new IN fact starting from OUT[s].
        SetFact<Var> newIn = out.copy();
        // Remove the defined variable (if it is a Var): OUT[s] - def(s).
        Optional<LValue> defOpt = stmt.getDef();
        if (defOpt.isPresent() && defOpt.get() instanceof Var defVar) {
            newIn.remove(defVar);
        }
        // Add the used variables: U use(s).
        for (RValue use : stmt.getUses()) {
            if (use instanceof Var useVar) {
                newIn.add(useVar);
            }
        }
        // Update IN[s] and report whether it changed.
        if (newIn.equals(in)) {
            return false;
        }
        in.set(newIn);
        return true;
    }
}
