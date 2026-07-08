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

package pascal.taie.analysis.dataflow.analysis.constprop;

import pascal.taie.analysis.dataflow.analysis.AbstractDataflowAnalysis;
import pascal.taie.analysis.graph.cfg.CFG;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.BinaryExp;
import pascal.taie.ir.exp.BitwiseExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.Exp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.ShiftExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.Type;
import pascal.taie.util.AnalysisException;

public class ConstantPropagation extends
        AbstractDataflowAnalysis<Stmt, CPFact> {

    public static final String ID = "constprop";

    public ConstantPropagation(AnalysisConfig config) {
        super(config);
    }

    @Override
    public boolean isForward() {
        return true;
    }

    @Override
    public CPFact newBoundaryFact(CFG<Stmt> cfg) {
        // The boundary fact holds the entry facts of the analyzed method:
        // every parameter that can hold an int value is NAC (unknown input).
        CPFact fact = new CPFact();
        for (Var param : cfg.getIR().getParams()) {
            if (canHoldInt(param)) {
                fact.update(param, Value.getNAC());
            }
        }
        return fact;
    }

    @Override
    public CPFact newInitialFact() {
        // A fresh empty fact; absence of a variable is interpreted as UNDEF.
        return new CPFact();
    }

    @Override
    public void meetInto(CPFact fact, CPFact target) {
        // Meet is applied variable-by-variable using the lattice meet on values.
        fact.forEach((var, value) ->
                target.update(var, meetValue(value, target.get(var))));
    }

    /**
     * Meets two Values.
     */
    public Value meetValue(Value v1, Value v2) {
        // NAC is the top of the lattice: NAC meet anything = NAC.
        if (v1.isNAC() || v2.isNAC()) {
            return Value.getNAC();
        }
        // UNDEF is the bottom: UNDEF meet v = v.
        if (v1.isUndef()) {
            return v2;
        }
        if (v2.isUndef()) {
            return v1;
        }
        // Both are constants: equal constants meet to that constant,
        // different constants meet to NAC.
        if (v1.getConstant() == v2.getConstant()) {
            return v1;
        }
        return Value.getNAC();
    }

    @Override
    public boolean transferNode(Stmt stmt, CPFact in, CPFact out) {
        // Only definition statements of the form "x = expr" change the fact,
        // and only when x can hold an int value.
        if (stmt instanceof DefinitionStmt<?, ?> def
                && def.getLValue() instanceof Var lhs
                && canHoldInt(lhs)) {
            // OUT = gen U (IN - {x}), where gen = {x = eval(expr)}.
            CPFact newOut = in.copy();
            newOut.update(lhs, evaluate(def.getRValue(), in));
            return out.copyFrom(newOut);
        }
        // Non-defining statement (or non-int def): the fact is identity.
        return out.copyFrom(in);
    }

    /**
     * @return true if the given variable can hold integer value, otherwise false.
     */
    public static boolean canHoldInt(Var var) {
        Type type = var.getType();
        if (type instanceof PrimitiveType) {
            switch ((PrimitiveType) type) {
                case BYTE:
                case SHORT:
                case INT:
                case CHAR:
                case BOOLEAN:
                    return true;
            }
        }
        return false;
    }

    /**
     * Evaluates the {@link Value} of given expression.
     *
     * @param exp the expression to be evaluated
     * @param in  IN fact of the statement
     * @return the resulting {@link Value}
     */
    public static Value evaluate(Exp exp, CPFact in) {
        // Integer literal: a compile-time constant.
        if (exp instanceof IntLiteral intLiteral) {
            return Value.makeConstant(intLiteral.getValue());
        }
        // Variable: look up its abstract value in the IN fact.
        if (exp instanceof Var var) {
            return in.get(var);
        }
        // Binary expression: evaluate both operands, then combine.
        if (exp instanceof BinaryExp binaryExp) {
            Value v1 = in.get(binaryExp.getOperand1());
            Value v2 = in.get(binaryExp.getOperand2());
            BinaryExp.Op op = binaryExp.getOperator();
            // Special case: division / remainder by a constant 0 makes the
            // whole expression UNDEF, regardless of the dividend's value.
            if (op instanceof ArithmeticExp.Op arithOp
                    && (arithOp == ArithmeticExp.Op.DIV || arithOp == ArithmeticExp.Op.REM)
                    && v2.isConstant() && v2.getConstant() == 0) {
                return Value.getUndef();
            }
            // If either operand is NAC, the result is NAC.
            if (v1.isNAC() || v2.isNAC()) {
                return Value.getNAC();
            }
            // If both operands are constants, compute the concrete result.
            if (v1.isConstant() && v2.isConstant()) {
                return evaluateBinary(op, v1.getConstant(), v2.getConstant());
            }
            // Otherwise at least one operand is UNDEF: the result is UNDEF.
            return Value.getUndef();
        }
        // Any other expression (method call, field access, new, ...) is
        // conservatively treated as NAC.
        return Value.getNAC();
    }

    /**
     * Evaluates a binary operation on two concrete integer operands.
     *
     * @return the {@link Value} of the operation (constant, or NAC if the
     * operation is undefined for the given operands, e.g. shift results that
     * cannot occur here are still constants).
     */
    private static Value evaluateBinary(BinaryExp.Op op, int i1, int i2) {
        if (op instanceof ArithmeticExp.Op arithOp) {
            return switch (arithOp) {
                case ADD -> Value.makeConstant(i1 + i2);
                case SUB -> Value.makeConstant(i1 - i2);
                case MUL -> Value.makeConstant(i1 * i2);
                // DIV / REM by zero handled by caller; here i2 != 0.
                case DIV -> Value.makeConstant(i1 / i2);
                case REM -> Value.makeConstant(i1 % i2);
            };
        }
        if (op instanceof ConditionExp.Op condOp) {
            boolean r = switch (condOp) {
                case EQ -> i1 == i2;
                case NE -> i1 != i2;
                case LT -> i1 < i2;
                case GT -> i1 > i2;
                case LE -> i1 <= i2;
                case GE -> i1 >= i2;
            };
            return Value.makeConstant(r ? 1 : 0);
        }
        if (op instanceof ShiftExp.Op shiftOp) {
            return switch (shiftOp) {
                case SHL -> Value.makeConstant(i1 << i2);
                case SHR -> Value.makeConstant(i1 >> i2);
                case USHR -> Value.makeConstant(i1 >>> i2);
            };
        }
        if (op instanceof BitwiseExp.Op bitwiseOp) {
            return switch (bitwiseOp) {
                case OR -> Value.makeConstant(i1 | i2);
                case AND -> Value.makeConstant(i1 & i2);
                case XOR -> Value.makeConstant(i1 ^ i2);
            };
        }
        throw new AnalysisException("Unexpected binary operator: " + op);
    }
}
