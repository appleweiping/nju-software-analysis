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

package pascal.taie.analysis.dataflow.inter;

import pascal.taie.analysis.dataflow.fact.DataflowResult;
import pascal.taie.analysis.graph.icfg.ICFG;
import pascal.taie.analysis.graph.icfg.ICFGEdge;
import pascal.taie.util.collection.SetQueue;

import java.util.Queue;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * Solver for inter-procedural data-flow analysis.
 * The workload of inter-procedural analysis is heavy, thus we always
 * adopt work-list algorithm for efficiency.
 */
class InterSolver<Method, Node, Fact> {

    private final InterDataflowAnalysis<Node, Fact> analysis;

    private final ICFG<Method, Node> icfg;

    private DataflowResult<Node, Fact> result;

    private Queue<Node> workList;

    InterSolver(InterDataflowAnalysis<Node, Fact> analysis,
                ICFG<Method, Node> icfg) {
        this.analysis = analysis;
        this.icfg = icfg;
    }

    DataflowResult<Node, Fact> solve() {
        result = new DataflowResult<>();
        initialize();
        doSolve();
        return result;
    }

    /**
     * @return the (in-progress) analysis result, so that an alias-aware
     * analysis can read the facts of related statements (e.g. field stores).
     */
    DataflowResult<Node, Fact> getResult() {
        return result;
    }

    /**
     * Adds a node back to the work-list. Used by alias-aware analyses to
     * re-evaluate load statements when a related store's fact changes, since
     * those statements are not connected by ICFG edges.
     */
    void addToWorkList(Node node) {
        workList.add(node);
    }

    private void initialize() {
        // Entry nodes of entry methods receive the boundary fact; every other
        // node starts from the initial (bottom) fact.
        Set<Node> entryNodes = icfg.entryMethods()
                .map(icfg::getEntryOf)
                .collect(Collectors.toSet());
        for (Node node : icfg) {
            if (entryNodes.contains(node)) {
                result.setInFact(node, analysis.newBoundaryFact(node));
                result.setOutFact(node, analysis.newBoundaryFact(node));
            } else {
                result.setInFact(node, analysis.newInitialFact());
                result.setOutFact(node, analysis.newInitialFact());
            }
        }
    }

    private void doSolve() {
        // Work-list algorithm over the ICFG. IN[node] is the meet of the
        // edge-transferred OUT facts of all predecessors; OUT is then computed
        // by the node transfer function. Successors are re-queued on change.
        workList = new SetQueue<>();
        for (Node node : icfg) {
            workList.add(node);
        }
        while (!workList.isEmpty()) {
            Node node = workList.poll();
            Fact in = result.getInFact(node);
            for (ICFGEdge<Node> edge : icfg.getInEdgesOf(node)) {
                Fact predOut = result.getOutFact(edge.getSource());
                analysis.meetInto(analysis.transferEdge(edge, predOut), in);
            }
            Fact out = result.getOutFact(node);
            if (analysis.transferNode(node, in, out)) {
                workList.addAll(icfg.getSuccsOf(node));
            }
        }
    }
}
