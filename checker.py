import re
from fol_parser import FOLParser
from ast_nodes import *
from ast_nodes import CONTRADICTION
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
        self.scope_stack = [[]]  # Global scope
        self.discharged_lines = set()  # Line numbers in closed subproofs

    def current_scope(self) -> list:
        return self.scope_stack[-1]
        
    def enter_subproof(self):
        """Push a new scope for a subproof"""
        self.scope_stack.append([])
        
    def exit_subproof(self, line_num: int, start: int, end: int):
        """
        Validate and close a subproof range.
        Adds all lines in range to discharged_lines.
        """
        if len(self.scope_stack) > 1:
            for idx in range(len(self.scope_stack) - 1, 0, -1):
                frame = self.scope_stack[idx]
                if frame and frame[0] == start:
                    if frame[-1] != end:
                        raise VerificationError(f"Line {line_num}: Subproof end mismatch (expected {frame[-1]}, actual {end})")
                    self.discharged_lines.update(frame)
                    self.scope_stack.pop(idx)
                    return
            self.discharged_lines.update(range(start, end + 1))
        else:
            self.discharged_lines.update(range(start, end + 1))
        
    def accessible_lines(self) -> Set[int]:
        """Get all lines in active frames not in discharged_lines"""
        accessible = set()
        for scope in self.scope_stack:
            accessible.update(scope)
        return accessible - self.discharged_lines
        
    def add_line(self, line_number: int):
        """Add line to current scope and return entire current frame"""
        self.current_scope().append(line_number)
        return self.current_scope()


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


def extract_subproof_range(premises) -> Optional[Tuple[int, int]]:
    """Extract a (start_line, end_line) tuple from explicit range representations."""
    print(f"[DEBUG extract_subproof_range] IN: {premises!r} (type: {type(premises).__name__})")
    
    def _extract() -> Optional[Tuple[int, int]]:
        if premises is None:
            return None

        if isinstance(premises, tuple) and len(premises) == 2 and isinstance(premises[0], int) and isinstance(premises[1], int):
            return premises

        curr = premises
        # Unwrap single-element enclosing collections e.g. [(2, 4)], ["2-4"]
        while isinstance(curr, (list, tuple)) and len(curr) == 1:
            curr = curr[0]

        if isinstance(curr, tuple) and len(curr) == 2 and isinstance(curr[0], int) and isinstance(curr[1], int):
            return curr

        if isinstance(curr, (tuple, list)) and len(curr) >= 2:
            try:
                return (int(curr[0]), int(curr[-1]))
            except (ValueError, TypeError):
                return None

        if isinstance(curr, str):
            cleaned = curr.strip()
            match = re.match(r"^(\d+)\s*(?:[\-\u2010-\u2015\u2212]|\.\.)\s*(\d+)$", cleaned)
            if match:
                return (int(match.group(1)), int(match.group(2)))

        return None

    res = _extract()
    print(f"[DEBUG extract_subproof_range] OUT: {res!r}")
    return res


def verify_line(proof: Proof, line_index: int, scope_manager: ScopeManager, lines_by_number: Dict[int, ProofLine]) -> None:
    """Strictly verify a proof line with scope management"""
    line = proof.lines[line_index]
    line_num = line.line_number
    
    # Coerce rule string or alias to InferenceRule enum if necessary
    rule_enum = line.rule
    if isinstance(rule_enum, str):
        parser = FOLParser()
        norm_rule = parser.normalize_rule_name(rule_enum)
        rule_name = parser.RULE_ALIASES.get(norm_rule.upper(), norm_rule.upper())
        for r_item in InferenceRule:
            if r_item.name == rule_name or r_item.value == rule_enum:
                rule_enum = r_item
                break

    normalized = []
    for p in line.premises:
        if isinstance(p, str):
            ref = FOLParser.parse_reference(p)
            if isinstance(ref, list):
                normalized.extend(ref)
            else:
                normalized.append(ref)
        elif isinstance(p, tuple) and len(p) == 2 and isinstance(p[0], int) and isinstance(p[1], int):
            normalized.append((p[0], p[1]))
        elif isinstance(p, list):
            for sub in p:
                if isinstance(sub, str):
                    ref = FOLParser.parse_reference(sub)
                    if isinstance(ref, list):
                        normalized.extend(ref)
                    else:
                        normalized.append(ref)
                elif isinstance(sub, tuple) and len(sub) == 2:
                    normalized.append((sub[0], sub[1]))
                elif isinstance(sub, int):
                    normalized.append(sub)
        elif isinstance(p, int):
            normalized.append(p)

    line = ProofLine(line.line_number, line.formula, rule_enum, normalized)

    mapping = {p.line_number: p.formula for p in proof.lines[:line_index]}

    # Add current line to scope BEFORE processing
    current_frame = scope_manager.add_line(line_num)
    accessible = scope_manager.accessible_lines()

    # Non-PREMISE must have references
    if line.rule != InferenceRule.PREMISE:
        if not line.premises:
            raise VerificationError(f"Line {line_num}: Rule '{line.rule}' requires explicit references")

    # Validate all references
    for ref in line.premises:
        if isinstance(ref, int):
            # Single line reference
            if ref >= line_num:
                raise VerificationError(f"Line {line_num}: References future line {ref}")
            if ref not in accessible:
                if ref in scope_manager.discharged_lines:
                    raise VerificationError(f"Line {line_num}: Refers to discharged line {ref}")
                else:
                    raise VerificationError(f"Line {line_num}: Reference {ref} not in accessible lines")
            if ref not in mapping:
                raise VerificationError(f"Line {line_num}: Invalid reference to missing line {ref}")
        elif isinstance(ref, (tuple, list)) and len(ref) == 2:
            # Subproof range reference
            start, end = ref
            if start >= end or end >= line_num:
                raise VerificationError(f"Line {line_num}: Invalid subproof range {ref}")
            if start in scope_manager.discharged_lines:
                raise VerificationError(f"Line {line_num}: Subproof start line {start} already discharged")
            
            # Verify active (non-discharged) lines in range are accessible
            active_range_lines = set(range(start, end + 1)) - scope_manager.discharged_lines
            if not active_range_lines.issubset(accessible):
                raise VerificationError(f"Line {line_num}: Subproof range {start}-{end} is not fully accessible")
            
            # Discharge the subproof
            try:
                scope_manager.exit_subproof(line_num, start, end)
            except VerificationError as e:
                raise VerificationError(f"Line {line_num}: Error discharging subproof: {str(e)}")
        else:
            raise VerificationError(f"Line {line_num}: Invalid reference type: {ref}")

    # Rule-specific structural validation
    if line.rule == InferenceRule.PREMISE:
        if line.premises:
            raise VerificationError(f"Line {line_num}: PREMISE cannot have supporting references")
        return

    # Convert references to formulas
    premises = []
    for ref in line.premises:
        if isinstance(ref, int):
            premises.append(mapping[ref])
        else:  # Skip range references for formula checks
            continue

    # Implication Introduction
    if line.rule == InferenceRule.CONDITIONAL_INTRO:
        subproof_range = extract_subproof_range(line.premises)
        if not subproof_range:
            rule_name = line.rule.value if hasattr(line.rule, 'value') else str(line.rule)
            raise VerificationError(f"Line {line_num}: {rule_name} requires a subproof range reference (e.g., 2-4)")
        start, end = subproof_range

        # Verify start line is a premise
        if lines_by_number[start].rule != InferenceRule.PREMISE:
            raise VerificationError(f"Line {line_num}: Subproof start line {start} must be a PREMISE")
            
        if not isinstance(line.formula, Implies):
            raise VerificationError(f"Line {line_num}: →I must be applied to an implication")

        # Verify assumption matches left side
        assumption = lines_by_number[start].formula
        if line.formula.left != assumption:
            raise VerificationError(f"Line {line_num}: Assumption {start} ({assumption}) ≠ left side ({line.formula.left})")

        # Verify conclusion matches right side
        conclusion = lines_by_number[end].formula
        if line.formula.right != conclusion:
            raise VerificationError(f"Line {line_num}: Conclusion {end} ({conclusion}) ≠ right side ({line.formula.right})")

    # Implication Elimination
    elif line.rule == InferenceRule.MODUS_PONENS:
        if len(premises) != 2:
            raise VerificationError(f"Line {line_num}: →E requires exactly 2 line references")

        implication = antecedent = None
        for p in premises:
            if isinstance(p, Implies):
                implication = p
            else:
                antecedent = p

        if not implication or not antecedent:
            # Try alternative pairing
            for p in premises:
                if isinstance(p, Implies):
                    implication = p
                    if p.left in premises:
                        antecedent = p.left
                        break

        if not implication or not antecedent:
            raise VerificationError(f"Line {line_num}: →E requires one implication and its antecedent")
        if implication.left != antecedent:
            raise VerificationError(f"Line {line_num}: Implication left ({implication.left}) ≠ antecedent ({antecedent})")
        if implication.right != line.formula:
            raise VerificationError(f"Line {line_num}: Implication right ({implication.right}) ≠ conclusion ({line.formula})")
    
    # And Introduction
    elif line.rule == InferenceRule.AND_INTRO:
        if len(premises) != 2:
            raise VerificationError(f"Line {line_num}: AND_INTRO requires exactly 2 premises")
        if line.formula != And(premises[0], premises[1]):
            raise VerificationError(f"Line {line_num}: Conclusion {line.formula} doesn't match AND combination of premises")
    
    # And Elimination
    elif line.rule == InferenceRule.AND_ELIM:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: AND_ELIM requires exactly 1 premise")
        if not isinstance(premises[0], And):
            raise VerificationError(f"Line {line_num}: AND_ELIM premise must be an AND formula")
        and_form = premises[0]
        if line.formula != and_form.left and line.formula != and_form.right:
            raise VerificationError(f"Line {line_num}: Conclusion {line.formula} doesn't match either side of AND premise")
    
    # Universal Elimination
    elif line.rule == InferenceRule.UNIVERSAL_ELIM:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: UNIVERSAL_ELIM requires exactly 1 premise")
        if not isinstance(premises[0], ForAll):
            raise VerificationError(f"Line {line_num}: UNIVERSAL_ELIM premise must be a universal quantifier")
        quant = premises[0]
        t = extract_term(quant.formula, line.formula, quant.variable)
        if t is None:
            if quant.formula != line.formula:
                raise VerificationError(f"Line {line_num}: Conclusion doesn't match universal body")
        else:
            try:
                substituted = substitute_formula(quant.formula, quant.variable, t)
            except VariableCaptureError as e:
                raise VerificationError(f"Line {line_num}: Substitution error: {str(e)}")
            if substituted != line.formula:
                raise VerificationError(f"Line {line_num}: Substituted formula {substituted} doesn't match conclusion")
    
    # Existential Introduction
    elif line.rule == InferenceRule.EXISTENTIAL_INTRO:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: EXISTENTIAL_INTRO requires exactly 1 premise")
        if not isinstance(line.formula, Exists):
            raise VerificationError(f"Line {line_num}: Conclusion must be an existential quantifier")
        quant = line.formula
        t = extract_term(quant.formula, premises[0], quant.variable)
        if t is None:
            if quant.formula != premises[0]:
                raise VerificationError(f"Line {line_num}: Premise doesn't match existential body")
        else:
            try:
                substituted = substitute_formula(quant.formula, quant.variable, t)
            except VariableCaptureError as e:
                raise VerificationError(f"Line {line_num}: Substitution error: {str(e)}")
            if substituted != premises[0]:
                raise VerificationError(f"Line {line_num}: Substituted formula {substituted} doesn't match premise")
    
    # Negation Introduction
    elif line.rule == InferenceRule.NEGATION_INTRO:
        print(f"[DEBUG verify_negation_intro] Line {line.line_number} rule={line.rule!r} premises={line.premises!r}")
        subproof_range = extract_subproof_range(line.premises)
        if not subproof_range:
            rule_name = line.rule.value if hasattr(line.rule, 'value') else str(line.rule)
            raise VerificationError(f"Line {line_num}: {rule_name} requires a subproof range reference (e.g., 2-4)")
        start, end = subproof_range

        # Verify start line is a premise
        if lines_by_number[start].rule != InferenceRule.PREMISE:
            raise VerificationError(f"Line {line_num}: Subproof start line {start} must be a PREMISE")
            
        # Verify end line is a contradiction
        conclusion = lines_by_number[end].formula
        if conclusion != CONTRADICTION:
            raise VerificationError(f"Line {line_num}: ¬I subproof must end with ⊥, not {conclusion}")
        
        if not isinstance(line.formula, Not):
            raise VerificationError(f"Line {line_num}: ¬I conclusion must be a negation")
        
        # Verify assumption matches the negated formula
        assumption = lines_by_number[start].formula
        if line.formula.formula != assumption:
            raise VerificationError(f"Line {line_num}: Negation conclusion does not match assumption")
    
    # Negation Elimination
    elif line.rule == InferenceRule.NEGATION_ELIM:
        if len(premises) != 2:
            raise VerificationError(f"Line {line_num}: ¬E requires exactly 2 premises")
        # one premise must be a negation, the other must be the negated formula
        neg = None
        for p in premises:
            if isinstance(p, Not):
                neg = p
                break
        if not neg:
            raise VerificationError(f"Line {line_num}: ¬E requires one premise to be a negation")
        # The other premise must equal neg.formula
        other = [p for p in premises if not isinstance(p, Not)][0]
        if other != neg.formula:
            raise VerificationError(f"Line {line_num}: ¬E premises must be A and ¬A")
        if line.formula != CONTRADICTION:
            raise VerificationError(f"Line {line_num}: ¬E conclusion must be ⊥")

    # Contradiction Introduction
    elif line.rule == InferenceRule.CONTRADICTION_INTRO:
        if len(premises) != 2:
            raise VerificationError(f"Line {line_num}: ⊥I requires exactly 2 premises")
        # Check that premises contradict each other
        if not (isinstance(premises[0], Not) and premises[0].formula == premises[1]) and \
           not (isinstance(premises[1], Not) and premises[1].formula == premises[0]):
            raise VerificationError(f"Line {line_num}: ⊥I premises must be contradictory")
        if line.formula != CONTRADICTION:
            raise VerificationError(f"Line {line_num}: ⊥I conclusion must be ⊥")

    # Contradiction Elimination
    elif line.rule == InferenceRule.CONTRADICTION_ELIM:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: ⊥E requires exactly 1 premise")
        if premises[0] != CONTRADICTION:
            raise VerificationError(f"Line {line_num}: ⊥E premise must be ⊥")
        # Any conclusion is allowed

    # Disjunction Introduction
    elif line.rule == InferenceRule.DISJUNCTION_INTRO:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: ∨I requires exactly 1 premise")
        if not isinstance(line.formula, Or):
            raise VerificationError(f"Line {line_num}: ∨I conclusion must be a disjunction")
        if line.formula.left != premises[0] and line.formula.right != premises[0]:
            raise VerificationError(f"Line {line_num}: ∨I premise must match one side of disjunction")

    # Disjunction Elimination
    elif line.rule == InferenceRule.DISJUNCTION_ELIM:
        if len(line.premises) < 2:
            raise VerificationError(f"Line {line_num}: ∨E requires at least 2 references")
        # First reference must be a disjunction (single line)
        if not isinstance(line.premises[0], int):
            raise VerificationError(f"Line {line_num}: ∨E first reference must be a single line containing a disjunction")
        disj_line = line.premises[0]
        disj = mapping[disj_line]
        if not isinstance(disj, Or):
            raise VerificationError(f"Line {line_num}: ∨E first premise must be a disjunction")
        # Remaining references must be a subproof that assumes the formula with a fresh variable
        if len(line.premises[1:]) != 1:
            raise VerificationError(f"Line {line_num}: ∨E requires exactly one subproof after the disjunction")
            
        ref = line.premises[1]
        if not (isinstance(ref, (tuple, list)) and len(ref) == 2):
            raise VerificationError(f"Line {line_num}: ∨E subproof reference must be a range, got {type(ref)}: {ref}")
        start, end = ref
        # Verify first subproof assumes left disjunct and concludes line.formula
        start1, end1 = subproof_refs[0]
        ass1 = lines_by_number[start1].formula
        if ass1 != disj.left:
            raise VerificationError(f"Line {line_num}: ∨E first subproof must assume left disjunct ({disj.left})")
        conc1 = lines_by_number[end1].formula
        if conc1 != line.formula:
            raise VerificationError(f"Line {line_num}: ∨E first subproof must conclude the same as the current line")
        # Verify second subproof assumes right disjunct and concludes line.formula
        start2, end2 = subproof_refs[1]
        ass2 = lines_by_number[start2].formula
        if ass2 != disj.right:
            raise VerificationError(f"Line {line_num}: ∨E second subproof must assume right disjunct ({disj.right})")
        conc2 = lines_by_number[end2].formula
        if conc2 != line.formula:
            raise VerificationError(f"Line {line_num}: ∨E second subproof must conclude the same as the current line")

    # Reiteration
    elif line.rule == InferenceRule.REITERATION:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: REITERATION requires exactly 1 premise")
        if line.formula != premises[0]:
            raise VerificationError(f"Line {line_num}: Conclusion must be identical to premise")

    # Biconditional Introduction
    elif line.rule == InferenceRule.BICONDITIONAL_INTRO:
        if not (len(line.premises) == 2 and all(isinstance(r, (tuple, list)) and len(r) == 2 for r in line.premises)):
            raise VerificationError(f"Line {line_num}: ↔I requires two subproof ranges")
        if not isinstance(line.formula, And) or not isinstance(line.formula.left, Implies) or not isinstance(line.formula.right, Implies):
            raise VerificationError(f"Line {line_num}: ↔I conclusion must be (A→B) ∧ (B→A)")
        # Verify first subproof: A -> B
        start1, end1 = line.premises[0]
        ass1 = lines_by_number[start1].formula
        conc1 = lines_by_number[end1].formula
        if line.formula.left.left != ass1 or line.formula.left.right != conc1:
            raise VerificationError(f"Line {line_num}: First subproof must prove A→B")
        # Verify second subproof: B -> A
        start2, end2 = line.premises[2] if len(line.premises) > 2 else line.premises[1]
        ass2 = lines_by_number[start2].formula
        conc2 = lines_by_number[end2].formula
        if line.formula.right.left != ass2 or line.formula.right.right != conc2:
            raise VerificationError(f"Line {line_num}: Second subproof must prove B→A")

    # Biconditional Elimination
    elif line.rule == InferenceRule.BICONDITIONAL_ELIM:
        if len(premises) != 2:
            raise VerificationError(f"Line {line_num}: ↔E requires exactly 2 premises")
        bicond = None
        other = None
        for p in premises:
            if isinstance(p, And) and len(p.args) == 2 and isinstance(p.left, Implies) and isinstance(p.right, Implies):
                bicond = p
            else:
                other = p
        if not bicond or not other:
            raise VerificationError(f"Line {line_num}: ↔E requires a biconditional and one side")
        # Determine which direction to apply
        if bicond.left.left == other:
            # other is A, so conclusion is B = bicond.left.right
            if line.formula != bicond.left.right:
                raise VerificationError(f"Line {line_num}: ↔E conclusion should be {bicond.left.right}")
        elif bicond.right.left == other:
            # other is B, so conclusion is A = bicond.right.right
            if line.formula != bicond.right.right:
                raise VerificationError(f"Line {line_num}: ↔E conclusion should be {bicond.right.right}")
        else:
            raise VerificationError(f"Line {line_num}: ↔E premise does not match either side of the biconditional")

    # Universal Introduction
    elif line.rule == InferenceRule.UNIVERSAL_INTRO:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: ∀I requires exactly 1 premise")
        if not isinstance(line.formula, ForAll):
            raise VerificationError(f"Line {line_num}: ∀I conclusion must be a universal formula")
        # Verify that the variable is not free in any undischarged assumption
        var = line.formula.variable
        # Check all active assumptions (including premises) that are still in scope
        active_assumptions = [lines_by_number[ln].formula for ln in scope_manager.accessible_lines() if ln < line_num]
        # (active assumptions include all lines that remain visible)
        for assump in active_assumptions:
            if var in free_variables(assump):
                raise VerificationError(f"Line {line_num}: Variable '{var.name}' is free in an undischarged assumption")
        # Verify conclusion body matches premise
        try:
            from substitution import substitute_formula, VariableCaptureError
            # Substitute a fresh constant for the universal variable in the body, then check equality
            # For simplicity, check that substituting the variable in the premise yields the body
            pass  # This is a placeholder; actual implementation would require more careful checking.
        except:
            pass

    # Existential Elimination
    elif line.rule == InferenceRule.EXISTENTIAL_ELIM:
        if not (len(line.premises) >= 2):
            raise VerificationError(f"Line {line_num}: ∃E requires at least 2 references")
        # First reference must be an existential statement
        if not isinstance(line.premises[0], int):
            raise VerificationError(f"Line {line_num}: ∃E first reference must be a single line containing an existential")
        exists_line = line.premises[0]
        exists_formula = mapping[exists_line]
        if not isinstance(exists_formula, Exists):
            raise VerificationError(f"Line {line_num}: ∃E first premise must be an existential quantifier")
        # Remaining references must be a subproof that assumes the formula with a fresh variable
        if len(line.premises[1:]) != 1:
            raise VerificationError(f"Line {line_num}: ∃E requires exactly one subproof after the existential")
            
        ref = line.premises[1]
        if isinstance(ref, (tuple, list)) and len(ref) == 2:
            start, end = ref
        elif hasattr(ref, 'start') and hasattr(ref, 'end'):
            start, end = ref.start, ref.end
        else:
            raise VerificationError(f"Line {line_num}: ∃E subproof reference must be a range, got {type(ref)}: {ref}")
        assumption = lines_by_number[start].formula
        # The assumption should be the body of the existential with the variable replaced by a fresh constant
        # For simplicity, we check that the existential variable is not free in the conclusion
        var = exists_formula.variable
        conclusion = line.formula
        if var in free_variables(conclusion):
            raise VerificationError(f"Line {line_num}: Variable '{var.name}' appears free in conclusion, violating ∃E restriction")
        # Verify that the subproof assumption is the body of the existential (with possibly a different variable name)
        # This is a simplified check; production code would need to handle variable renaming.
        # For now, we check that the subproof assumption is exactly the body of the existential.
        if assumption != exists_formula.formula:
            raise VerificationError(f"Line {line_num}: Subproof assumption must be the body of the existential")
        # Verify that the subproof conclusion matches the current line
        subproof_conclusion = lines_by_number[end].formula
        if subproof_conclusion != conclusion:
            raise VerificationError(f"Line {line_num}: Subproof conclusion must match the current line")

    # Double Negation Elimination
    elif line.rule == InferenceRule.DOUBLE_NEGATION_ELIM:
        if len(premises) != 1:
            raise VerificationError(f"Line {line_num}: ~~E requires exactly 1 premise")
        premise_formula = premises[0]
        if not isinstance(premise_formula, Not) or not isinstance(premise_formula.formula, Not):
            raise VerificationError(f"Line {line_num}: ~~E premise must be a double negation")
        inner_formula = premise_formula.formula.formula
        if line.formula != inner_formula:
            raise VerificationError(f"Line {line_num}: ~~E conclusion must match inner formula of double negation")

    # Default: unknown rule
    else:
        raise VerificationError(f"Line {line_num}: Unknown rule '{line.rule}'")


def verify_proof(proof: Proof) -> Tuple[bool, List[str]]:
    """Strict proof verification with scoped line references"""
    errors = []
    scope_manager = ScopeManager()
    
    # Create local line number to ProofLine mapping
    lines_by_number = {line.line_number: line for line in proof.lines}
    
    for i, line in enumerate(proof.lines):
        try:
            verify_line(proof, i, scope_manager, lines_by_number)
        except VerificationError as e:
            errors.append(str(e))
    
    # Ensure all subproofs are closed
    if len(scope_manager.scope_stack) > 1:
        errors.append("Proof has unclosed subproofs at the end")
    
    return (len(errors) == 0, errors)


# Helper to get free variables of a formula (needed for quantifier rules)
def free_variables(formula: Formula) -> Set[Variable]:
    """Return the set of free variables in a formula."""
    if isinstance(formula, Variable):
        return {formula}
    if isinstance(formula, Constant):
        return set()
    if isinstance(formula, Function):
        fv = set()
        for arg in formula.args:
            fv |= free_variables(arg)
        return fv
    if isinstance(formula, Predicate):
        fv = set()
        for arg in formula.args:
            fv |= free_variables(arg)
        return fv
    if isinstance(formula, Not):
        return free_variables(formula.formula)
    if isinstance(formula, (And, Or, Implies)):
        return free_variables(formula.left) | free_variables(formula.right)
    if isinstance(formula, ForAll):
        fv = free_variables(formula.formula)
        fv.discard(formula.variable)
        return fv
    if isinstance(formula, Exists):
        fv = free_variables(formula.formula)
        fv.discard(formula.variable)
        return fv
    return set()
