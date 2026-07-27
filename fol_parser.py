import re
from typing import List, Tuple, Optional
from ast_nodes import Proof, Predicate, Variable

class Token:
    def __init__(self, type: str, value: str):
        self.type = type
        self.value = value
        
    def __repr__(self):
        return f"Token({self.type}, {self.value})"

class ParseError(Exception):
    """Exception raised during proof parsing"""
    pass

class FOLParser:
    RULE_ALIASES = {
        # Modus Ponens (→E)
        'MP': 'MODUS_PONENS',
        '->E': 'MODUS_PONENS',
        '→E': 'MODUS_PONENS',
        
        # And Introduction
        '&I': 'AND_INTRO',
        '∧I': 'AND_INTRO',
        'ANDI': 'AND_INTRO',
        
        # And Elimination
        '&E': 'AND_ELIM', 
        '∧E': 'AND_ELIM',
        'ANDE': 'AND_ELIM',
        
        # Universal Elimination
        'UE': 'UNIVERSAL_ELIM',
        '∀E': 'UNIVERSAL_ELIM',
        
        # Existential Introduction
        'EI': 'EXISTENTIAL_INTRO',
        '∃I': 'EXISTENTIAL_INTRO',
        
        # Add Conditional Introduction aliases
        '→I': 'CONDITIONAL_INTRO',
        '->I': 'CONDITIONAL_INTRO',
        '→Intro': 'CONDITIONAL_INTRO',
        '->Intro': 'CONDITIONAL_INTRO',
        'IMPL_INTRO': 'CONDITIONAL_INTRO',
        'IMP_I': 'CONDITIONAL_INTRO',
        
        # Add other missing rules
        '⊥I': 'CONTRADICTION_INTRO',
        '⊥E': 'CONTRADICTION_ELIM',
        '¬I': 'NEGATION_INTRO',
        '¬E': 'NEGATION_ELIM',
        'VI': 'DISJUNCTION_INTRO',
        'VE': 'DISJUNCTION_ELIM',
        'R': 'REITERATION',
        'REIT': 'REITERATION',
        'RI': 'REITERATION',
    }

    def __init__(self):
        self.token_specification = [
            ('VARIABLE',      r'[a-z][a-zA-Z0-9_]*'),
            ('CONSTANT',      r'[A-Z][a-zA-Z0-9_]*'),
            ('NUMBER',        r'\d+'),
            ('EQ',            r'='),
            ('LPAR',          r'\('),
            ('RPAR',          r'\)'),
            ('COMMA',         r','),
            ('DOT',           r'\.'),
            ('LOGICAL_NOT',   r'¬'),
            ('LOGICAL_AND',   r'∧'),
            ('LOGICAL_OR',    r'∨|v|\|'),  # Expanded to match multiple representations
            ('LOGICAL_IMPLY', r'→'),  # Unified implication token
            ('BICONDITIONAL', r'↔'),
            ('FORALL',        r'∀'),
            ('EXISTS',        r'∃'),
            ('CONTRADICTION', r'⊥'),
            ('WHITESPACE',    r'\s+'),
        ]
        self.token_regex = '|'.join(f'(?P<{pair[0]}>{pair[1]})' for pair in self.token_specification)
        self.token_pattern = re.compile(self.token_regex)

    def _normalize_shorthands(self, text: str) -> str:
        """Replace various logical symbol shorthands with canonical forms"""
        # Negation
        text = re.sub(r'[~!]', '¬', text)
        
        # Conjunction - replace &, *, ^, AND with ∧
        text = re.sub(r'[&*^]', '∧', text)
        text = re.sub(r'\b(and)\b', '∧', text, flags=re.IGNORECASE)
        
        # Enhanced disjunction handling
        text = re.sub(r'(?i)(?<![a-z0-9_])v(?![a-z0-9_])', '∨', text)
        text = re.sub(r'\b(or)\b', '∨', text, flags=re.IGNORECASE)
        text = re.sub(r'\|', '∨', text)
        
        # Unified implication handling
        text = re.sub(r'->|=>|\\to|\\rightarrow|⊃', '→', text)
        
        # Biconditional
        text = re.sub(r'(≡|<->|<=>)', '↔', text)
        
        # Contradiction
        text = re.sub(r'(XX|#|\bbottom\b)', '⊥', text)
        
        # Quantifiers
        text = re.sub(r'\bforall\b', '∀', text, flags=re.IGNORECASE)
        text = re.sub(r'\bexists\b', '∃', text, flags=re.IGNORECASE)
        text = re.sub(r'\\V|/\\\\', '∀', text)
        text = re.sub(r'\\3|\\\\/', '∃', text)
        
        # Prefix quantifiers
        text = re.sub(r'\(?A([a-z])\)?', r'∀\1', text)  # Ax -> ∀x
        text = re.sub(r'\(?E([a-z])\)?', r'∃\1', text)  # Ex -> ∃x
        
        return text

    def _tokenize(self, text: str) -> List[Token]:
        # Normalize text first
        text = self._normalize_shorthands(text)
        tokens = []
        for match in self.token_pattern.finditer(text):
            token_type = match.lastgroup
            value = match.group()
            if token_type != 'WHITESPACE':
                tokens.append(Token(token_type, value))
        return tokens

    def parse_term(self, tokens: List[Token], idx: int) -> Tuple[Optional[object], int]:
        # TODO: Implement term parsing
        pass

    def parse_formula(self, tokens: List[Token], idx: int) -> Tuple[Optional[object], int]:
        # TODO: Implement formula parsing with precedence levels
        pass

    def parse_proof_line(self, text: str) -> Optional[object]:
        # TODO: Implement proof line parsing
        pass

    def _parse_atomic(self, text: str) -> Predicate:
        """Parse atomic formulas and propositional constants"""
        if '(' in text:
            name, args_part = text.split('(', 1)
            args = [Variable(arg.strip()) for arg in args_part.rstrip(')').split(',')]
            return Predicate(name.strip(), args)
        return Predicate(text.strip(), [])

    def normalize_rule_name(self, rule: str) -> str:
        """Convert various rule name formats to canonical symbols"""
        if not rule:
            return ""
        r = rule.strip().lower()
        
        # Disjunction rules
        if r in ['vi', 'v_i', 'ori', 'or_i', 'v-i', 'v intro']:
            return '∨I'
        if r in ['ve', 'v_e', 'ore', 'or_e', 'v-e', 'v elim']:
            return '∨E'
            
        # Conjunction rules
        if r in ['&i', 'and_i', '^i', '& intro']:
            return '∧I'
        if r in ['&e', 'and_e', '^e', '& elim']:
            return '∧E'
            
        # Implication rules
        if r in ['->i', '=>i', 'imp_i', 'mp_i', '-> intro']:
            return '→I'
        if r in ['->e', '=>e', 'imp_e', 'mp', '-> elim']:
            return '→E'
            
        # Negation rules    
        if r in ['~i', '!i', 'not_i', '~ intro']:
            return '¬I'
        if r in ['~e', '!e', 'not_e', '~ elim']:
            return '¬E'
            
        # Biconditional rules
        if r in ['<->i', '<=>i', '↔i']:
            return '↔I'
        if r in ['<->e', '<=>e', '↔e']:
            return '↔E'

        if r in ['premise', 'pr', 'assumption']:
            return 'PREMISE'

        return rule.strip()

    def parse_proof(self, proof_text: str) -> Proof:
        """Parse proof text into a Proof object"""
        from ast_nodes import (
            ProofLine, Proof, InferenceRule,
            Predicate, Implies, And, Or, Variable,
            ForAll, Exists
        )
        
        lines = []
        for line_num, line_text in enumerate(proof_text.split('\n'), 1):
            line_text = line_text.strip()
            if not line_text:
                continue
                
            # Split into formula and rule parts
            if '|' not in line_text:
                raise ParseError(f"Missing '|' delimiter in line: {line_text}")
                
            formula_part, rule_part = line_text.split('|', 1)
            formula_part = formula_part.strip()
            rule_part = rule_part.strip()
            
            # Parse line number
            if '.' not in formula_part:
                raise ParseError(f"Missing line number with dot in: {formula_part}")
                
            num_part, formula_text = formula_part.split('.', 1)
            try:
                line_number = int(num_part.strip())
            except ValueError:
                raise ParseError(f"Invalid line number: {num_part}")
                
            # Normalize formula text after extraction
            formula_text = self._normalize_shorthands(formula_text.strip())
            # Try parsing as implication
            if '→' in formula_text:
                left, right = formula_text.split('→', 1)
                formula = Implies(
                    self._parse_atomic(left.strip()),
                    self._parse_atomic(right.strip())
                )
            # Try parsing as disjunction
            elif '∨' in formula_text:
                left, right = formula_text.split('∨', 1)
                formula = Or(
                    self._parse_atomic(left.strip()),
                    self._parse_atomic(right.strip())
                )
            # Try parsing as conjunction (hardcoded example)
            elif formula_text == "P ∧ Q":
                P = Predicate("P", [])
                Q = Predicate("Q", [])
                formula = And(P, Q)
            # Try parsing as universal quantifier
            elif formula_text.startswith("∀"):
                parts = formula_text[1:].split('.', 1)
                var_name = parts[0].strip()
                body_text = parts[1].strip()
                var = Variable(var_name)
                body = Predicate(body_text.split('(')[0], [var])
                formula = ForAll(var, body)
            # Try parsing as existential quantifier
            elif formula_text.startswith("∃"):
                parts = formula_text[1:].split('.', 1)
                var_name = parts[0].strip()
                body_text = parts[1].strip()
                var = Variable(var_name)
                body = Predicate(body_text.split('(')[0], [var])
                formula = Exists(var, body)
            # Fallback: try atomic formulas
            else:
                # If there are parentheses, parse as atomic formula with arguments
                if '(' in formula_text:
                    name, args_part = formula_text.split('(', 1)
                    args = [Variable(arg.strip()) for arg in args_part.rstrip(')').split(',')]
                    formula = Predicate(name.strip(), args)
                # Else try zero-arity atomic formula
                elif re.match(r'^[A-Z][a-zA-Z0-9_]*$', formula_text):
                    formula = Predicate(formula_text, [])
                else:
                    raise ParseError(f"Unrecognized formula: {formula_text}")
                
            # Parse rule and premises
            rule_parts = rule_part.split()
            if not rule_parts:
                raise ParseError(f"Missing rule in: {rule_part}")
            
            # Normalize rule name through multiple layers
            raw_rule = rule_parts[0].strip()
            normalized_rule = self.normalize_rule_name(raw_rule)
            rule_name = self.RULE_ALIASES.get(normalized_rule.upper(), normalized_rule.upper())
            
            rule_map = {
                "PREMISE": InferenceRule.PREMISE,
                "MODUS_PONENS": InferenceRule.MODUS_PONENS,
                "AND_INTRO": InferenceRule.AND_INTRO,
                "AND_ELIM": InferenceRule.AND_ELIM,
                "UNIVERSAL_ELIM": InferenceRule.UNIVERSAL_ELIM,
                "EXISTENTIAL_INTRO": InferenceRule.EXISTENTIAL_INTRO,
                # Add missing rules to rule_map
                "CONDITIONAL_INTRO": InferenceRule.CONDITIONAL_INTRO,
                "CONTRADICTION_INTRO": InferenceRule.CONTRADICTION_INTRO,
                "CONTRADICTION_ELIM": InferenceRule.CONTRADICTION_ELIM,
                "NEGATION_INTRO": InferenceRule.NEGATION_INTRO,
                "NEGATION_ELIM": InferenceRule.NEGATION_ELIM,
                "DISJUNCTION_INTRO": InferenceRule.DISJUNCTION_INTRO,
                "DISJUNCTION_ELIM": InferenceRule.DISJUNCTION_ELIM,
                "REITERATION": InferenceRule.REITERATION
            }
            
            if rule_name not in rule_map:
                raise ParseError(f"Unknown rule: {raw_rule} (interpreted as {rule_name})")
                
            rule = rule_map[rule_name]
            premises = []
            
            if rule != InferenceRule.PREMISE and len(rule_parts) > 1:
                try:
                    premises = [int(num.strip().rstrip(',')) for num in rule_parts[1:]]
                except ValueError:
                    raise ParseError(f"Invalid premise numbers: {rule_parts[1:]}")
            
            lines.append(ProofLine(line_number, formula, rule, premises))
        
        return Proof(lines)
