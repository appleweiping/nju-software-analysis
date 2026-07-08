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

import pascal.taie.World;
import pascal.taie.analysis.dataflow.analysis.constprop.CPFact;
import pascal.taie.analysis.dataflow.analysis.constprop.ConstantPropagation;
import pascal.taie.analysis.dataflow.analysis.constprop.Value;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.analysis.graph.cfg.CFGBuilder;
import pascal.taie.analysis.graph.icfg.CallEdge;
import pascal.taie.analysis.graph.icfg.CallToReturnEdge;
import pascal.taie.analysis.graph.icfg.NormalEdge;
import pascal.taie.analysis.graph.icfg.ReturnEdge;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Implementation of interprocedural constant propagation for int values.
 */
public class InterConstantPropagation extends
        AbstractInterDataflowAnalysis<JMethod, Stmt, CPFact> {

    public static final String ID = "inter-constprop";

    private final ConstantPropagation cp;

    private PointerAnalysisResult pta;

    /** For each variable, the set of variables that may alias it. */
    private final Map<Var, Set<Var>> aliasMap = new HashMap<>();

    /** Static field -> the load/store statements of that field. */
    private final Map<JField, Set<LoadField>> staticLoads = new HashMap<>();

    private final Map<JField, Set<StoreField>> staticStores = new HashMap<>();

    public InterConstantPropagation(AnalysisConfig config) {
        super(config);
        cp = new ConstantPropagation(new AnalysisConfig(ConstantPropagation.ID));
    }

    @Override
    protected void initialize() {
        String ptaId = getOptions().getString("pta");
        pta = World.get().getResult(ptaId);
        // Build alias information: two variables are aliases iff their
        // points-to sets share at least one abstract object.
        Map<Obj, Set<Var>> obj2vars = new HashMap<>();
        for (Var var : pta.getVars()) {
            for (Obj obj : pta.getPointsToSet(var)) {
                obj2vars.computeIfAbsent(obj, k -> new HashSet<>()).add(var);
            }
        }
        for (Var var : pta.getVars()) {
            Set<Var> aliases = new HashSet<>();
            for (Obj obj : pta.getPointsToSet(var)) {
                aliases.addAll(obj2vars.get(obj));
            }
            aliasMap.put(var, aliases);
        }
        // Index static field loads/stores so a static store can re-trigger the
        // matching loads (which are not connected to it by ICFG edges).
        for (Stmt stmt : icfg) {
            if (stmt instanceof LoadField load && load.isStatic()) {
                staticLoads.computeIfAbsent(load.getFieldRef().resolve(),
                        k -> new HashSet<>()).add(load);
            } else if (stmt instanceof StoreField store && store.isStatic()) {
                staticStores.computeIfAbsent(store.getFieldRef().resolve(),
                        k -> new HashSet<>()).add(store);
            }
        }
    }

    private Set<Var> aliasesOf(Var var) {
        return aliasMap.getOrDefault(var, Set.of());
    }

    /** Reads the value of a variable in the IN fact of the given statement. */
    private Value factValueAt(Stmt stmt, Var var) {
        return solver.getResult().getInFact(stmt).get(var);
    }

    /**
     * Index-alias rule for arrays: two indices may reference the same element
     * unless they are known to be distinct constants (UNDEF matches nothing).
     */
    private static boolean indexAlias(Value i, Value j) {
        if (i.isUndef() || j.isUndef()) {
            return false;
        }
        if (i.isNAC() || j.isNAC()) {
            return true;
        }
        return i.getConstant() == j.getConstant();
    }

    @Override
    public boolean isForward() {
        return cp.isForward();
    }

    @Override
    public CPFact newBoundaryFact(Stmt boundary) {
        IR ir = icfg.getContainingMethodOf(boundary).getIR();
        return cp.newBoundaryFact(ir.getResult(CFGBuilder.ID));
    }

    @Override
    public CPFact newInitialFact() {
        return cp.newInitialFact();
    }

    @Override
    public void meetInto(CPFact fact, CPFact target) {
        cp.meetInto(fact, target);
    }

    @Override
    protected boolean transferCallNode(Stmt stmt, CPFact in, CPFact out) {
        return out.copyFrom(in);
    }

    @Override
    protected boolean transferNonCallNode(Stmt stmt, CPFact in, CPFact out) {
        // Field/array loads read from the heap using alias information; field/
        // array stores are identity on locals but re-trigger dependent loads.
        if (stmt instanceof LoadField load) {
            return transferLoadField(load, in, out);
        }
        if (stmt instanceof LoadArray load) {
            return transferLoadArray(load, in, out);
        }
        if (stmt instanceof StoreField store) {
            boolean changed = out.copyFrom(in);
            if (changed && ConstantPropagation.canHoldInt(store.getRValue())) {
                triggerStoreField(store);
            }
            return changed;
        }
        if (stmt instanceof StoreArray store) {
            boolean changed = out.copyFrom(in);
            if (changed && ConstantPropagation.canHoldInt(store.getRValue())) {
                triggerStoreArray(store);
            }
            return changed;
        }
        return cp.transferNode(stmt, in, out);
    }

    private boolean transferLoadField(LoadField load, CPFact in, CPFact out) {
        Var lhs = load.getLValue();
        if (!ConstantPropagation.canHoldInt(lhs)) {
            return out.copyFrom(in);
        }
        JField field = load.getFieldRef().resolve();
        Value value = Value.getUndef();
        if (load.isStatic()) {
            for (StoreField store : staticStores.getOrDefault(field, Set.of())) {
                value = cp.meetValue(value, factValueAt(store, store.getRValue()));
            }
        } else {
            Var base = ((InstanceFieldAccess) load.getFieldAccess()).getBase();
            for (Var alias : aliasesOf(base)) {
                for (StoreField store : alias.getStoreFields()) {
                    if (store.getFieldRef().resolve().equals(field)) {
                        value = cp.meetValue(value, factValueAt(store, store.getRValue()));
                    }
                }
            }
        }
        CPFact newOut = in.copy();
        newOut.update(lhs, value);
        return out.copyFrom(newOut);
    }

    private boolean transferLoadArray(LoadArray load, CPFact in, CPFact out) {
        Var lhs = load.getLValue();
        if (!ConstantPropagation.canHoldInt(lhs)) {
            return out.copyFrom(in);
        }
        ArrayAccess access = load.getArrayAccess();
        Var base = access.getBase();
        Value loadIndex = in.get(access.getIndex());
        Value value = Value.getUndef();
        if (!loadIndex.isUndef()) {
            for (Var alias : aliasesOf(base)) {
                for (StoreArray store : alias.getStoreArrays()) {
                    CPFact storeIn = solver.getResult().getInFact(store);
                    Value storeIndex = storeIn.get(store.getArrayAccess().getIndex());
                    if (indexAlias(loadIndex, storeIndex)) {
                        value = cp.meetValue(value, storeIn.get(store.getRValue()));
                    }
                }
            }
        }
        CPFact newOut = in.copy();
        newOut.update(lhs, value);
        return out.copyFrom(newOut);
    }

    private void triggerStoreField(StoreField store) {
        JField field = store.getFieldRef().resolve();
        if (store.isStatic()) {
            for (LoadField load : staticLoads.getOrDefault(field, Set.of())) {
                solver.addToWorkList(load);
            }
        } else {
            Var base = ((InstanceFieldAccess) store.getFieldAccess()).getBase();
            for (Var alias : aliasesOf(base)) {
                for (LoadField load : alias.getLoadFields()) {
                    if (load.getFieldRef().resolve().equals(field)) {
                        solver.addToWorkList(load);
                    }
                }
            }
        }
    }

    private void triggerStoreArray(StoreArray store) {
        Var base = store.getArrayAccess().getBase();
        for (Var alias : aliasesOf(base)) {
            for (LoadArray load : alias.getLoadArrays()) {
                solver.addToWorkList(load);
            }
        }
    }

    @Override
    protected CPFact transferNormalEdge(NormalEdge<Stmt> edge, CPFact out) {
        return out;
    }

    @Override
    protected CPFact transferCallToReturnEdge(CallToReturnEdge<Stmt> edge, CPFact out) {
        CPFact result = out.copy();
        Var lhs = ((Invoke) edge.getSource()).getResult();
        if (lhs != null) {
            result.remove(lhs);
        }
        return result;
    }

    @Override
    protected CPFact transferCallEdge(CallEdge<Stmt> edge, CPFact callSiteOut) {
        JMethod callee = edge.getCallee();
        InvokeExp invokeExp = ((Invoke) edge.getSource()).getInvokeExp();
        List<Var> args = invokeExp.getArgs();
        List<Var> params = callee.getIR().getParams();
        CPFact result = new CPFact();
        for (int i = 0; i < params.size(); i++) {
            Var param = params.get(i);
            if (ConstantPropagation.canHoldInt(param)) {
                result.update(param, callSiteOut.get(args.get(i)));
            }
        }
        return result;
    }

    @Override
    protected CPFact transferReturnEdge(ReturnEdge<Stmt> edge, CPFact returnOut) {
        CPFact result = new CPFact();
        Var lhs = ((Invoke) edge.getCallSite()).getResult();
        if (lhs != null && ConstantPropagation.canHoldInt(lhs)) {
            Value retValue = Value.getUndef();
            for (Var retVar : edge.getReturnVars()) {
                retValue = cp.meetValue(retValue, returnOut.get(retVar));
            }
            result.update(lhs, retValue);
        }
        return result;
    }
}
