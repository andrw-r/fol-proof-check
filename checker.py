from ast_nodes import *
from substitution import substitute_formula, VariableCaptureError
from typing import List, Tuple, Dict, Optional, Set, Union
from collections import deque

class VerificationError(Exception):
    """Exception raised during proof verification with detailed message"""
    pass

def find_conflicting_subproof(line_num: int, discharged_ranges: List[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    """Find the subproof range that contains a given line number"""
    for start, end in discharged_ranges:
        if start <= line_num <= end:
            return (start, end)
    return None

class ScopeManager:
    def __init__(self):
        self.scope_stack = [[]]  # Start with global scope
        
    def current_scope(self) -> list:
        return self.scope_stack[-1]
        
    def enter_subproof(self):
        """Push a new scope for a subproof"""
        self.scope_stack.append([])
        
    def exit_subproof(self):
        """Pop the current subproof scope and return its lines"""
        if len(self.scope_stack) > 1:
            return self.scope_stack.pop()
        return None
        
    def accessible_lines(self) -> Set[int]:
        """Get all lines accessible in current scope context"""
        accessible = set()
        for scope in self.scope_stack:
            accessible |= set(scope)
        return accessible
        
    def add_line(self, line_number: int):
        """Add a line to the current scope"""
        self.current_scope().append(line_number)

def extract_term(pattern: Union[Term, Formula], instance: Union[Term, Formula], var: Variable) -> Optional[Term]:
    """Extracts the substitution term for 'var' by comparing pattern and instance at first occurrence"""
    if pattern == var:
        if isinstance(instance, Term):
            return instance
        return None
    
    if type(pattern) != type(instance):
        return None
    
    if isinstance(pattern, Constant):
        return None  # Constants match only if identical (handled by type check)
    
    if isinstance(pattern, Function):
        if not (isinstance(instance, Function) and pattern.name == instance.name and len(pattern.args) == len(instance.args)):
            return None
        for i in range(len(pattern.args)):
            t = extract_term(pattern.args[i], instance.args[i], var)
            if t is not None:
                return t
        return None
    
    if isinstance(pattern, Predicate):
        if not (isinstance(instance, Predicate) and pattern.name == instance.name and len(pattern.args) == len(instance.args)):
            return None
        for i in range(len(pattern.args)):
            t = extract_term(pattern.args[i], instance.args[i], var)
            if t is not None:
                return t
        return None
    
    if isinstance(pattern, Not):
        return extract_term(pattern.formula, instance.formula, var)
    
    if isinstance(pattern, (And, Or, Implies)):
        left_term = extract_term(pattern.left, instance.left, var)
        if left_term is not None:
            return left_term
        return extract_term(pattern.right, instance.right, var)
    
    if isinstance(pattern, (ForAll, Exists)):
        if pattern.variable == var:
            return None  # Bound variable, skip
        return extract_term(pattern.formula, instance.formula, var)
    
    return None

def verify_line(proof: Proof, line_index: int) -> None:
    """Verify a single proof line against its premises"""
    line = proof.lines[line_index]
    prev_formulas: Dict[int, Formula] = {}
    
    # Build mapping of previous line numbers to formulas
    for i in range(line_index):
        prev_line = proof.lines[i]
        prev_formulas[prev_line.line_number] = prev_line.formula
    
    # Validate premise references
    for prem in line.premises:
        if prem not in prev_formulas:
            raise VerificationError(f"Premise line {prem} referenced before line {line.line_number} doesn't exist")
    
    # Rule-specific verification
    if line.rule == InferenceRule.PREMISE:
        if line.premises:
            raise VerificationError("PREMISE must not have supporting premises")
        return
    
    premises = [prev_formulas[p] for p in line.premises]
    
    if line.rule == InferenceRule.MODUS_PONENS:
        if len(premises) != 2:
            raise VerificationError("MODUS_PONENS requires exactly 2 premises")
        impl, ante = None, None
        for p in premises:
            if isinstance(p, Implies):
                impl = p
            elif impl and impl.left == p:
                ante = p
        if not impl or not ante:
            # Check reverse order
            for p in premises:
                if isinstance(p, Implies):
                    impl = p
                elif impl and p == impl.left:
                    ante = p
        if not impl or not ante:
            raise VerificationError("MODUS_PONENS premises must include Implies and its antecedent")
        if impl.right != line.formula:
            raise VerificationError(f"Conclusion {line.formula} doesn't match Implies consequence {impl.right}")
    
    elif line.rule == InferenceRule.AND_INTRO:
        if len(premises) != 2:
            raise VerificationError("AND_INTRO requires exactly 2 premises")
        if line.formula != And(premises[0], premises[1]):
            raise VerificationError(f"Conclusion {line.formula} doesn't match AND combination of premises")
    
    elif line.rule == InferenceRule.AND_ELIM:
        if len(premises) != 1:
            raise VerificationError("AND_ELIM requires exactly 1 premise")
        if not isinstance(premises[0], And):
            raise VerificationError("AND_ELIM premise must be an AND formula")
        and_form = premises[0]
        if line.formula != and_form.left and line.formula != and_form.right:
            raise VerificationError(f"Conclusion {line.formula} doesn't match either side of AND premise")
    
    elif line.rule == InferenceRule.UNIVERSAL_ELIM:
        if len(premises) != 1:
            raise VerificationError("UNIVERSAL_ELIM requires exactly 1 premise")
        if not isinstance(premises[0], ForAll):
            raise VerificationError("UNIVERSAL_ELIM premise must be a universal quantifier")
        quant = premises[0]
        t = extract_term(quant.formula, line.formula, quant.variable)
        if t is None:
            if quant.formula != line.formula:
                raise VerificationError("Conclusion doesn't match universal body")
        else:
            try:
                substituted = substitute_formula(quant.formula, quant.variable, t)
            except VariableCaptureError as e:
                raise VerificationError(f"Substitution error: {str(e)}")
            if substituted != line.formula:
                raise VerificationError(f"Substituted formula {substituted} doesn't match conclusion")
    
    elif line.rule == InferenceRule.EXISTENTIAL_INTRO:
        if len(premises) != 1:
            raise VerificationError("EXISTENTIAL_INTRO requires exactly 1 premise")
        if not isinstance(line.formula, Exists):
            raise VerificationError("Conclusion must be an existential quantifier")
        quant = line.formula
        t = extract_term(quant.formula, premises[0], quant.variable)
        if t is None:
            if quant.formula != premises[0]:
                raise VerificationError("Premise doesn't match existential body")
        else:
            try:
                substituted = substitute_formula(quant.formula, quant.variable, t)
            except VariableCaptureError as e:
                raise VerificationError(f"Substitution error: {str(e)}")
            if substituted != premises[0]:
                raise VerificationError(f"Substituted formula {substituted} doesn't match premise")

def verify_proof(proof: Proof) -> Tuple[bool, List[str]]:
    """Verify entire proof with explicit scope stack"""
    errors = []
    # Map: line_number -> line index in proof.lines
    line_num_to_index = {line.line_number: i for i, line in enumerate(proof.lines)}
    scope_manager = ScopeManager()
    discharged_ranges = []  # Track discharged subproof ranges
    
    # Rules that open subproofs (assumption-based rules)
    SUBPROOF_OPEN_RULES = {
        InferenceRule.CONDITIONAL_INTRO, 
        InferenceRule.NEGATION_INTRO,
        InferenceRule.DISJUNCTION_ELIM
    }
    
    # Rules that close subproofs (discharge-based rules)
    SUBPROOF_CLOSE_RULES = {
        InferenceRule.CONDITIONAL_INTRO, 
        InferenceRule.NEGATION_ELIM,
        InferenceRule.DISJUNCTION_ELIM
    }
    
    for i, line in enumerate(proof.lines):
        current_line_num = line.line_number
        
        # 1. Check premises against accessible lines
        accessible = scope_manager.accessible_lines()
        for prem_num in line.premises:
            if prem_num not in line_num_to_index:
                errors.append(f"Line {current_line_num}: Premise {prem_num} doesn't exist")
                continue
                
            if prem_num not in accessible:
                # Check if premise is in a discharged subproof
                conflict_range = find_conflicting_subproof(prem_num, discharged_ranges)
                if conflict_range:
                    start, end = conflict_range
                    errors.append(
                        f"Line {current_line_num}: Cannot reference line {prem_num} because "
                        f"it is inside discharged subproof {start}-{end}."
                    )
                else:
                    errors.append(f"Line {current_line_num}: Cannot reference line {prem_num} - out of scope")
        
        # 2. Add current line to scope before processing rules
        scope_manager.add_line(current_line_num)
        
        # 3. Handle subproof transitions
        if line.rule in SUBPROOF_OPEN_RULES:
            # Enter new subproof
            scope_manager.enter_subproof()
            
        if line.rule in SUBPROOF_CLOSE_RULES:
            # Exit current subproof and record range
            popped_scope = scope_manager.exit_subproof()
            if popped_scope:
                start = min(popped_scope)
                end = max(popped_scope)
                discharged_ranges.append((start, end))
        
        # 4. Verify line derivation
        try:
            verify_line(proof, i)
        except VerificationError as e:
            errors.append(f"Line {current_line_num}: {str(e)}")
    
    return (len(errors) == 0, errors)
