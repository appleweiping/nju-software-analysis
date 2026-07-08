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

package pascal.taie.analysis.graph.callgraph;

import pascal.taie.World;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.ArrayDeque;
import java.util.HashSet;
import java.util.Queue;
import java.util.Set;

/**
 * Implementation of the CHA algorithm.
 */
class CHABuilder implements CGBuilder<Invoke, JMethod> {

    private ClassHierarchy hierarchy;

    @Override
    public CallGraph<Invoke, JMethod> build() {
        hierarchy = World.get().getClassHierarchy();
        return buildCallGraph(World.get().getMainMethod());
    }

    private CallGraph<Invoke, JMethod> buildCallGraph(JMethod entry) {
        DefaultCallGraph callGraph = new DefaultCallGraph();
        callGraph.addEntryMethod(entry);
        // Standard CHA reachability fixpoint (Tai-e / lecture algorithm):
        // process each newly-reachable method, resolve every call site it
        // contains, and enqueue the resolved callees.
        Queue<JMethod> workList = new ArrayDeque<>();
        workList.add(entry);
        while (!workList.isEmpty()) {
            JMethod method = workList.poll();
            // addReachableMethod returns false if already processed, which
            // both marks the method reachable and populates its call sites.
            if (!callGraph.addReachableMethod(method)) {
                continue;
            }
            for (Invoke callSite : callGraph.getCallSitesIn(method)) {
                CallKind kind = CallGraphs.getCallKind(callSite);
                for (JMethod callee : resolve(callSite)) {
                    callGraph.addEdge(new Edge<>(kind, callSite, callee));
                    workList.add(callee);
                }
            }
        }
        return callGraph;
    }

    /**
     * Resolves call targets (callees) of a call site via CHA.
     */
    private Set<JMethod> resolve(Invoke callSite) {
        Set<JMethod> targets = new HashSet<>();
        MethodRef ref = callSite.getMethodRef();
        Subsignature subsignature = ref.getSubsignature();
        JClass declaringClass = ref.getDeclaringClass();
        switch (CallGraphs.getCallKind(callSite)) {
            case STATIC ->
                // Static call: the declared method itself is the sole target.
                    targets.add(declaringClass.getDeclaredMethod(subsignature));
            case SPECIAL ->
                // Special call (private / constructor / super): dispatch from
                // the declaring class of the reference.
                    targets.add(dispatch(declaringClass, subsignature));
            case VIRTUAL, INTERFACE -> {
                // Virtual / interface call: every subtype of the declared
                // receiver type may be the runtime type, so dispatch from each.
                Queue<JClass> queue = new ArrayDeque<>();
                queue.add(declaringClass);
                while (!queue.isEmpty()) {
                    JClass c = queue.poll();
                    targets.add(dispatch(c, subsignature));
                    if (c.isInterface()) {
                        queue.addAll(hierarchy.getDirectSubinterfacesOf(c));
                        queue.addAll(hierarchy.getDirectImplementorsOf(c));
                    } else {
                        queue.addAll(hierarchy.getDirectSubclassesOf(c));
                    }
                }
            }
        }
        // dispatch / getDeclaredMethod may yield null when no method matches.
        targets.remove(null);
        return targets;
    }

    /**
     * Looks up the target method based on given class and method subsignature.
     *
     * @return the dispatched target method, or null if no satisfying method
     * can be found.
     */
    private JMethod dispatch(JClass jclass, Subsignature subsignature) {
        if (jclass == null) {
            return null;
        }
        JMethod method = jclass.getDeclaredMethod(subsignature);
        // A concrete (non-abstract) declared method wins; otherwise keep
        // walking up the superclass chain.
        if (method != null && !method.isAbstract()) {
            return method;
        }
        return dispatch(jclass.getSuperClass(), subsignature);
    }
}
