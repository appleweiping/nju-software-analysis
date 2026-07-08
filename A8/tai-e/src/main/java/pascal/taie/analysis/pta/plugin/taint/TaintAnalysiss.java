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

package pascal.taie.analysis.pta.plugin.taint;

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.CallGraph;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.cs.Solver;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

public class TaintAnalysiss {

    private static final Logger logger = LogManager.getLogger(TaintAnalysiss.class);

    private final TaintManager manager;

    private final TaintConfig config;

    private final Solver solver;

    private final CSManager csManager;

    private final Context emptyContext;

    /**
     * A taint-transfer edge in the taint flow graph: taint objects reaching the
     * {@code from} pointer are re-created with {@code type} and flow to {@code to}.
     */
    private record TransferEdge(CSVar to, Type type) {
    }

    /** Registered taint-transfer edges, keyed by their source pointer. */
    private final Map<CSVar, Set<TransferEdge>> transferEdges = new HashMap<>();

    public TaintAnalysiss(Solver solver) {
        manager = new TaintManager();
        this.solver = solver;
        csManager = solver.getCSManager();
        emptyContext = solver.getContextSelector().getEmptyContext();
        config = TaintConfig.readConfig(
                solver.getOptions().getString("taint-config"),
                World.get().getClassHierarchy(),
                World.get().getTypeSystem());
        logger.info(config);
    }

    /**
     * Handles a newly discovered call edge: seeds source taints on the result
     * variable and registers taint-transfer edges declared for the callee.
     */
    public void handleCall(CSCallSite csCallSite, JMethod callee) {
        Context callerContext = csCallSite.getContext();
        Invoke callSite = csCallSite.getCallSite();
        Var resultVar = callSite.getResult();
        InvokeExp invokeExp = callSite.getInvokeExp();
        Var baseVar = invokeExp instanceof InvokeInstanceExp iie ? iie.getBase() : null;

        // Sources: calling a source method taints its result variable.
        if (resultVar != null) {
            for (Source source : config.getSources()) {
                if (source.method().equals(callee)) {
                    Obj taint = manager.makeTaint(callSite, source.type());
                    CSVar csResult = csManager.getCSVar(callerContext, resultVar);
                    solver.addTaintToWorkList(csResult,
                            csManager.getCSObj(emptyContext, taint));
                }
            }
        }

        // Transfers: register base/arg/result taint-transfer edges.
        for (TaintTransfer transfer : config.getTransfers()) {
            if (!transfer.method().equals(callee)) {
                continue;
            }
            CSVar from = indexToCSVar(transfer.from(),
                    callerContext, baseVar, resultVar, invokeExp);
            CSVar to = indexToCSVar(transfer.to(),
                    callerContext, baseVar, resultVar, invokeExp);
            if (from != null && to != null) {
                addTransferEdge(from, to, transfer.type());
            }
        }
    }

    /**
     * When the points-to set of {@code csVar} grows by {@code delta}, forwards
     * any new taint objects along the transfer edges leaving {@code csVar}.
     */
    public void handleTransferChange(CSVar csVar, PointsToSet delta) {
        Set<TransferEdge> edges = transferEdges.get(csVar);
        if (edges == null) {
            return;
        }
        for (TransferEdge edge : edges) {
            for (CSObj csObj : delta) {
                propagateTaint(csObj, edge.to(), edge.type());
            }
        }
    }

    private void addTransferEdge(CSVar from, CSVar to, Type type) {
        Set<TransferEdge> edges =
                transferEdges.computeIfAbsent(from, k -> new HashSet<>());
        if (edges.add(new TransferEdge(to, type))) {
            // Propagate taints already present at the source of the new edge.
            PointsToSet fromPts = from.getPointsToSet();
            if (fromPts != null) {
                for (CSObj csObj : fromPts) {
                    propagateTaint(csObj, to, type);
                }
            }
        }
    }

    /**
     * If {@code csObj} is a taint object, transfers it (re-typed to {@code type},
     * keeping its source call) to the {@code to} pointer.
     */
    private void propagateTaint(CSObj csObj, CSVar to, Type type) {
        Obj obj = csObj.getObject();
        if (manager.isTaint(obj)) {
            Obj newTaint = manager.makeTaint(manager.getSourceCall(obj), type);
            solver.addTaintToWorkList(to, csManager.getCSObj(emptyContext, newTaint));
        }
    }

    private CSVar indexToCSVar(int index, Context context,
                               Var base, Var result, InvokeExp invokeExp) {
        Var var;
        if (index == TaintTransfer.BASE) {
            var = base;
        } else if (index == TaintTransfer.RESULT) {
            var = result;
        } else if (index >= 0 && index < invokeExp.getArgs().size()) {
            var = invokeExp.getArgs().get(index);
        } else {
            var = null;
        }
        return var == null ? null : csManager.getCSVar(context, var);
    }

    public void onFinish() {
        Set<TaintFlow> taintFlows = collectTaintFlows();
        solver.getResult().storeResult(getClass().getName(), taintFlows);
    }

    private Set<TaintFlow> collectTaintFlows() {
        Set<TaintFlow> taintFlows = new TreeSet<>();
        PointerAnalysisResult result = solver.getResult();
        CallGraph<Invoke, JMethod> callGraph = result.getCallGraph();
        // For every call to a sink method, report taint objects that reach the
        // sink's designated argument.
        for (Sink sink : config.getSinks()) {
            JMethod method = sink.method();
            int index = sink.index();
            callGraph.edges()
                    .filter(edge -> edge.getCallee().equals(method))
                    .map(Edge::getCallSite)
                    .forEach(callSite -> {
                        InvokeExp invokeExp = callSite.getInvokeExp();
                        if (index < 0 || index >= invokeExp.getArgs().size()) {
                            return;
                        }
                        Var arg = invokeExp.getArgs().get(index);
                        for (Obj obj : result.getPointsToSet(arg)) {
                            if (manager.isTaint(obj)) {
                                taintFlows.add(new TaintFlow(
                                        manager.getSourceCall(obj), callSite, index));
                            }
                        }
                    });
        }
        return taintFlows;
    }
}
