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

package pascal.taie.analysis.dataflow.solver;

import pascal.taie.analysis.dataflow.analysis.DataflowAnalysis;
import pascal.taie.analysis.dataflow.fact.DataflowResult;
import pascal.taie.analysis.graph.cfg.CFG;

import java.util.ArrayDeque;
import java.util.Queue;

class WorkListSolver<Node, Fact> extends Solver<Node, Fact> {

    WorkListSolver(DataflowAnalysis<Node, Fact> analysis) {
        super(analysis);
    }

    @Override
    protected void doSolveForward(CFG<Node> cfg, DataflowResult<Node, Fact> result) {
        // Initialize the worklist with all non-entry nodes.
        Queue<Node> workList = new ArrayDeque<>();
        for (Node node : cfg) {
            if (!cfg.isEntry(node)) {
                workList.add(node);
            }
        }
        while (!workList.isEmpty()) {
            Node node = workList.poll();
            // IN[B] = U (OUT[P]) for each predecessor P of B.
            Fact in = result.getInFact(node);
            for (Node pred : cfg.getPredsOf(node)) {
                analysis.meetInto(result.getOutFact(pred), in);
            }
            // OUT[B] = transfer(IN[B]); if OUT changed, enqueue successors.
            if (analysis.transferNode(node, in, result.getOutFact(node))) {
                for (Node succ : cfg.getSuccsOf(node)) {
                    if (!workList.contains(succ)) {
                        workList.add(succ);
                    }
                }
            }
        }
    }

    @Override
    protected void doSolveBackward(CFG<Node> cfg, DataflowResult<Node, Fact> result) {
        // Initialize the worklist with all non-exit nodes.
        Queue<Node> workList = new ArrayDeque<>();
        for (Node node : cfg) {
            if (!cfg.isExit(node)) {
                workList.add(node);
            }
        }
        while (!workList.isEmpty()) {
            Node node = workList.poll();
            // OUT[B] = U (IN[S]) for each successor S of B.
            Fact out = result.getOutFact(node);
            for (Node succ : cfg.getSuccsOf(node)) {
                analysis.meetInto(result.getInFact(succ), out);
            }
            // IN[B] = transfer(OUT[B]); if IN changed, enqueue predecessors.
            if (analysis.transferNode(node, result.getInFact(node), out)) {
                for (Node pred : cfg.getPredsOf(node)) {
                    if (!workList.contains(pred)) {
                        workList.add(pred);
                    }
                }
            }
        }
    }
}
