from ast_nodes import Term, Formula, Variable, Constant, Function, Predicate, Not, And, Or, Implies, ForAll, Exists
from typing import Set, Union, List

class VariableCaptureError(Exception):
    """Raised when substitution would cause variable capture"""
    pass

def free_variables(node: Union[Term, Formula]) -> Set[Variable]:
    if isinstance(node, Variable):
        return {node}
    elif isinstance(node, (Constant, Function)):
        if isinstance(node, Function):
            return set().union(*(free_variables(arg) for arg in node.args))
        return set()
    elif isinstance(node, Predicate):
        return set().union(*(free_variables(arg) for arg in node.args))
    elif isinstance(node, Not):
        return free_variables(node.formula)
    elif isinstance(node, (And, Or, Implies)):
        return free_variables(node.left) | free_variables(node.right)
    elif isinstance(node, (ForAll, Exists)):
        return free_variables(node.formula) - {node.variable}
    else:
        raise TypeError(f"Unsupported type: {type(node)}")

def bound_variables(formula: Formula) -> Set[Variable]:
    if isinstance(formula, (Predicate, Constant, Function)):
        return set()
    elif isinstance(formula, Not):
        return bound_variables(formula.formula)
    elif isinstance(formula, (And, Or, Implies)):
        return bound_variables(formula.left) | bound_variables(formula.right)
    elif isinstance(formula, (ForAll, Exists)):
        return {formula.variable} | bound_variables(formula.formula)
    else:
        raise TypeError(f"Unsupported type: {type(formula)}")

def all_variables(node: Union[Term, Formula]) -> Set[Variable]:
    return free_variables(node) | bound_variables(node) if isinstance(node, Formula) else free_variables(node)

def substitute_term(term: Term, target_var: Variable, replacement: Term) -> Term:
    if isinstance(term, Variable):
        return replacement if term == target_var else term
    elif isinstance(term, Constant):
        return term
    elif isinstance(term, Function):
        new_args = [substitute_term(arg, target_var, replacement) for arg in term.args]
        return Function(term.name, new_args)
    else:
        raise TypeError(f"Unsupported term type: {type(term)}")

def substitute_formula(formula: Formula, target_var: Variable, replacement: Term) -> Formula:
    if isinstance(formula, Predicate):
        new_args = [substitute_term(arg, target_var, replacement) for arg in formula.args]
        return Predicate(formula.name, new_args)
    elif isinstance(formula, Not):
        return Not(substitute_formula(formula.formula, target_var, replacement))
    elif isinstance(formula, (And, Or, Implies)):
        left = substitute_formula(formula.left, target_var, replacement)
        right = substitute_formula(formula.right, target_var, replacement)
        if isinstance(formula, And):
            return And(left, right)
        elif isinstance(formula, Or):
            return Or(left, right)
        else:
            return Implies(left, right)
    elif isinstance(formula, ForAll):
        if formula.variable == target_var:
            return formula
        elif formula.variable in free_variables(replacement):
            raise VariableCaptureError(f"Replacement term contains free variable '{formula.variable.name}' "
                                    f"that would be captured by quantifier")
        else:
            new_body = substitute_formula(formula.formula, target_var, replacement)
            return ForAll(formula.variable, new_body)
    elif isinstance(formula, Exists):
        if formula.variable == target_var:
            return formula
        elif formula.variable in free_variables(replacement):
            raise VariableCaptureError(f"Replacement term contains free variable '{formula.variable.name}' "
                                    f"that would be captured by quantifier")
        else:
            new_body = substitute_formula(formula.formula, target_var, replacement)
            return Exists(formula.variable, new_body)
    else:
        raise TypeError(f"Unsupported formula type: {type(formula)}")

def rename_bound_variable(formula: Formula, old_var: Variable, new_var: Variable) -> Formula:
    if isinstance(formula, (ForAll, Exists)):
        if formula.variable != old_var:
            raise ValueError("Quantifier does not bind the specified variable")
        if new_var in all_variables(formula.formula):
            raise ValueError(f"New variable '{new_var.name}' already exists in formula")
        new_body = substitute_formula(formula.formula, old_var, new_var)
        if isinstance(formula, ForAll):
            return ForAll(new_var, new_body)
        else:
            return Exists(new_var, new_body)
    else:
        raise TypeError("Alpha renaming only applicable to quantified formulas")
