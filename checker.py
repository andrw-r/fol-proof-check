from ast_nodes import *
from substitution import substitute_formula, VariableCaptureError
from typing import List, Tuple, Dict, Optional, Set
from collections import deque

class VerificationError(Exception):
    """Exception raised during proof verification with detailed message"""
    pass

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

def is_accessible(referenced_line: int, current_line: int, subproof_ranges: List[Tuple[int, int]]) -> bool:
    """Check if referenced_line is accessible from current_line given closed subproofs"""
    # Check if referenced_line is inside any closed subproof
    for start, end in subproof_ranges:
        if start <= referenced_line < end:
            # Referenced line is in subproof, check if current line is in same subproof
            if not (start <= current_line < end):
                return False
    return True

def verify_proof(proof: Proof) -> Tuple[bool, List[str]]:
    """Verify entire proof with subproof scope tracking"""
    errors = []
    # Map: line_number -> line index in proof.lines
    line_num_to_index = {line.line_number: i for i, line in enumerate(proof.lines)}
    
    # Store all closed subproof ranges: (start_line, end_line)
    subproof_ranges = []
    
    for i, line in enumerate(proof.lines):
        # Check premises accessibility
        for prem_num in line.premises:
            if prem_num not in line_num_to_index:
                errors.append(f"Line {line.line_number}: Premise {prem_num} doesn't exist")
                continue
                
            prem_index = line_num_to_index[prem_num]
            prem_line = proof.lines[prem_index]
            
            # Check if premise appears after current line
            if prem_line.line_number > line.line_number:
                errors.append(f"Line {line.line_number}: Premise {prem_num} appears after current line")
                continue
                
            # Check if premise is in any closed subproof
            if not is_accessible(prem_line.line_number, line.line_number, subproof_ranges):
                errors.append(f"Line {line.line_number}: Premise {prem_num} is inside a closed subproof and cannot be referenced")
        
        # If line closes a subproof, record its range
        if line.rule in {InferenceRule.CONDITIONAL_INTRO, 
                         InferenceRule.NEGATION_ELIM,
                         InferenceRule.DISJUNCTION_ELIM}:
            # Find the most recent open subproof start
            subproof_start = None
            for j in range(i-1, -1, -1):
                if proof.lines[j].rule in {InferenceRule.CONDITIONAL_INTRO, 
                                          InferenceRule.NEGATION_INTRO,
                                          InferenceRule.DISJUNCTION_ELIM}:
                    subproof_start = proof.lines[j].line_number
                    break
                    
            if subproof_start is not None:
                # Record subproof range (start inclusive, current exclusive)
                subproof_ranges.append((subproof_start, line.line_number))
    
        # Verify line derivation
        try:
            verify_line(proof, i)
        except VerificationError as e:
            errors.append(f"Line {line.line_number}: {str(e)}")
    
    return (len(errors) == 0, errors)
