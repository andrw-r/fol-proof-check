from ast_nodes import *
from checker import verify_proof
from substitution import substitute_formula  # Added import for substitution
from fol_parser import FOLParser

# Helper functions for creating AST nodes
def var(name: str) -> Variable:
    return Variable(name)

def const(name: str) -> Constant:
    return Constant(name)

def pred(name: str, *args: Term) -> Predicate:
    return Predicate(name, list(args))

def impl(left: Formula, right: Formula) -> Implies:
    return Implies(left, right)

def land(left: Formula, right: Formula) -> And:
    return And(left, right)

def forall(v: Variable, f: Formula) -> ForAll:
    return ForAll(v, f)

def exists(v: Variable, f: Formula) -> Exists:
    return Exists(v, f)

# Valid proof tests
def test_valid_modus_ponens():
    """P → Q, P ⊢ Q"""
    P = pred("P")
    Q = pred("Q")
    lines = [
        ProofLine(1, impl(P, Q), InferenceRule.PREMISE, []),
        ProofLine(2, P, InferenceRule.PREMISE, []),
        ProofLine(3, Q, InferenceRule.MODUS_PONENS, [1, 2])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert valid
    assert not errors

def test_valid_conjunction_rules():
    """P, Q ⊢ P ∧ Q ⊢ P"""
    P = pred("P")
    Q = pred("Q")
    lines = [
        ProofLine(1, P, InferenceRule.PREMISE, []),
        ProofLine(2, Q, InferenceRule.PREMISE, []),
        ProofLine(3, land(P, Q), InferenceRule.AND_INTRO, [1, 2]),
        ProofLine(4, P, InferenceRule.AND_ELIM, [3])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert valid
    assert not errors

def test_valid_universal_elimination():
    """∀x.P(x) ⊢ P(c)"""
    x = var("x")
    c = const("c")
    Px = pred("P", x)
    Pc = pred("P", c)
    lines = [
        ProofLine(1, forall(x, Px), InferenceRule.PREMISE, []),
        ProofLine(2, Pc, InferenceRule.UNIVERSAL_ELIM, [1])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert valid
    assert not errors

def test_valid_existential_introduction():
    """P(c) ⊢ ∃x.P(x)"""
    c = const("c")
    x = var("x")
    Pc = pred("P", c)
    Px = pred("P", x)
    lines = [
        ProofLine(1, Pc, InferenceRule.PREMISE, []),
        ProofLine(2, exists(x, Px), InferenceRule.EXISTENTIAL_INTRO, [1])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert valid
    assert not errors

# Invalid proof tests
def test_invalid_forward_reference():
    """Forward reference should fail"""
    P = pred("P")
    Q = pred("Q")
    lines = [
        ProofLine(1, Q, InferenceRule.MODUS_PONENS, [2]),  # References future line
        ProofLine(2, impl(P, Q), InferenceRule.PREMISE, []),
        ProofLine(3, P, InferenceRule.PREMISE, [])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert not valid
    assert len(errors) > 0
    assert "Premise line 2 referenced before line 1 doesn't exist" in errors[0]

def test_invalid_modus_ponens_mismatch():
    """Invalid MP application should fail"""
    P = pred("P")
    Q = pred("Q")
    R = pred("R")
    lines = [
        ProofLine(1, impl(P, Q), InferenceRule.PREMISE, []),
        ProofLine(2, R, InferenceRule.PREMISE, []),  # Not the antecedent
        ProofLine(3, Q, InferenceRule.MODUS_PONENS, [1, 2])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert not valid
    assert len(errors) > 0
    assert "must include Implies and its antecedent" in errors[0]

def test_invalid_universal_elimination():
    """Invalid substitution should fail"""
    x = var("x")
    y = var("y")
    Px = pred("P", x)
    Qy = pred("Q", y)
    lines = [
        ProofLine(1, forall(x, Px), InferenceRule.PREMISE, []),
        ProofLine(2, Qy, InferenceRule.UNIVERSAL_ELIM, [1])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert not valid
    assert len(errors) > 0
    # Fixed assertion string
    assert "Conclusion doesn't match" in errors[0]

def test_invalid_existential_introduction():
    """Invalid existential intro should fail"""
    c = const("c")
    d = const("d")
    x = var("x")
    Pc = pred("P", c)
    Pd = pred("P", d)
    lines = [
        ProofLine(1, Pc, InferenceRule.PREMISE, []),
        ProofLine(2, exists(x, Pd), InferenceRule.EXISTENTIAL_INTRO, [1])  # Wrong predicate
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert not valid
    assert len(errors) > 0
    assert "Premise doesn't match" in errors[0]  # Changed to match checker.py error

def test_variable_capture_error():
    """Variable capture should be detected"""
    x = var("x")
    y = var("y")
    
    # Manually construct the formula that would result from bad substitution
    # Original: ∀x.∀y.P(x,y)
    # Bad substitution: ∀y.P(y,y)
    bad_formula = forall(y, pred("P", y, y))
    
    lines = [
        ProofLine(1, forall(x, forall(y, pred("P", x, y))), InferenceRule.PREMISE, []),
        ProofLine(2, bad_formula, InferenceRule.UNIVERSAL_ELIM, [1])
    ]
    proof = Proof(lines)
    valid, errors = verify_proof(proof)
    assert not valid
    assert len(errors) > 0
    assert "captured" in errors[0]

def test_negation_intro_subproof_range():
    """Test 9-line law of excluded middle proof with subproof range references (2-4, 1-7)"""
    proof_text = """1. ¬(P ∨ ¬P) | Premise
2. P | Premise
3. P ∨ ¬P | ∨I 2
4. ⊥ | ¬E 1, 3
5. ¬P | ¬I 2-4
6. P ∨ ¬P | ∨I 5
7. ⊥ | ¬E 1, 6
8. ¬¬(P ∨ ¬P) | ¬I 1-7
9. P ∨ ¬P | ~~E 8"""
    parser = FOLParser()
    proof = parser.parse_proof(proof_text)
    
    # Assert parsed range tuples on lines 5 and 8
    assert proof.lines[4].premises == [(2, 4)]
    assert proof.lines[7].premises == [(1, 7)]
    
    valid, errors = verify_proof(proof)
    assert valid, f"Expected valid proof, got errors: {errors}"
    assert not errors
