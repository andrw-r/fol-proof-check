import re
from typing import List, Tuple, Optional, Union, Any
from ast_nodes import (
    Proof, Predicate, Variable, 
    Formula, ForAll, Exists, 
    Implies, Or, And, Not,
    InferenceRule
)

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
        '=>E': 'MODUS_PONENS',
        '>E': 'MODUS_PONENS',
        '⊃E': 'MODUS_PONENS',
        
        # And Introduction
        '&I': 'AND_INTRO',
        '∧I': 'AND_INTRO',
        'ANDI': 'AND_INTRO',
        r'/\I': 'AND_INTRO',
        '^I': 'AND_INTRO',
        '.I': 'AND_INTRO',
        '*I': 'AND_INTRO',
        
        # And Elimination
        r'/\E': 'AND_ELIM',
        '&E': 'AND_ELIM',
        '∧E': 'AND_ELIM',
        'ANDE': 'AND_ELIM',
        '^E': 'AND_ELIM',
        '.E': 'AND_ELIM',
        '*E': 'AND_ELIM',
        
        # Or Introduction
        r'\/I': 'DISJUNCTION_INTRO',
        'vI': 'DISJUNCTION_INTRO',
        '∨I': 'DISJUNCTION_INTRO',
        
        # Or Elimination
        r'\/E': 'DISJUNCTION_ELIM',
        'vE': 'DISJUNCTION_ELIM',
        '∨E': 'DISJUNCTION_ELIM',
        
        # Implication Introduction
        '→I': 'CONDITIONAL_INTRO',
        '->I': 'CONDITIONAL_INTRO',
        '→Intro': 'CONDITIONAL_INTRO',
        '->Intro': 'CONDITIONAL_INTRO',
        'IMPL_INTRO': 'CONDITIONAL_INTRO',
        'IMP_I': 'CONDITIONAL_INTRO',
        '=>I': 'CONDITIONAL_INTRO',
        '>I': 'CONDITIONAL_INTRO',
        '⊃I': 'CONDITIONAL_INTRO',
        
        # Negation Rules
        '¬I': 'NEGATION_INTRO',
        '~I': 'NEGATION_INTRO',
        '-I': 'NEGATION_INTRO',
        '−I': 'NEGATION_INTRO',
        '¬E': 'NEGATION_ELIM',
        '~E': 'NEGATION_ELIM',
        '-E': 'NEGATION_ELIM',
        '−E': 'NEGATION_ELIM',

        # Double Negation Rules
        '~~': 'DOUBLE_NEGATION_ELIM',
        '~~E': 'DOUBLE_NEGATION_ELIM',
        '¬¬E': 'DOUBLE_NEGATION_ELIM',
        '¬¬': 'DOUBLE_NEGATION_ELIM',
        'DNE': 'DOUBLE_NEGATION_ELIM',
        '~E2': 'DOUBLE_NEGATION_ELIM',
        '¬E2': 'DOUBLE_NEGATION_ELIM',
        
        # Contradiction Rules
        '⊥I': 'CONTRADICTION_INTRO',
        'XXI': 'CONTRADICTION_INTRO',
        '#I': 'CONTRADICTION_INTRO',
        '⊥E': 'CONTRADICTION_ELIM',
        'XXE': 'CONTRADICTION_ELIM',
        '#E': 'CONTRADICTION_ELIM',
        
        # Quantifier Rules
        '∀I': 'UNIVERSAL_INTRO',
        'AI': 'UNIVERSAL_INTRO',
        '∀E': 'UNIVERSAL_ELIM',
        'AE': 'UNIVERSAL_ELIM',
        '∃I': 'EXISTENTIAL_INTRO',
        'EI': 'EXISTENTIAL_INTRO',
        '∃E': 'EXISTENTIAL_ELIM',
        'EE': 'EXISTENTIAL_ELIM',
        
        # Biconditional Rules
        '<->I': 'BICONDITIONAL_INTRO',
        '↔I': 'BICONDITIONAL_INTRO',
        '≡I': 'BICONDITIONAL_INTRO',
        '=I': 'BICONDITIONAL_INTRO',
        '<>I': 'BICONDITIONAL_INTRO',
        '<->E': 'BICONDITIONAL_ELIM',
        '↔E': 'BICONDITIONAL_ELIM',
        '≡E': 'BICONDITIONAL_ELIM',
        '=E': 'BICONDITIONAL_ELIM',
        '<>E': 'BICONDITIONAL_ELIM',
        
        # Reiteration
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
            ('LOGICAL_OR',    r'∨'),
            ('LOGICAL_IMPLY', r'→'),
            ('BICONDITIONAL', r'↔'),
            ('FORALL',        r'∀'),
            ('EXISTS',        r'∃'),
            ('CONTRADICTION', r'⊥'),
            ('WHITESPACE',    r'\s+'),
        ]
        self.token_regex = '|'.join(f'(?P<{pair[0]}>{pair[1]})' for pair in self.token_specification)
        self.token_pattern = re.compile(self.token_regex)
        self._validate_rule_mappings()

    def _validate_rule_mappings(self):
        """Ensure all RULE_ALIASES values exist in InferenceRule"""
        for alias, target in self.RULE_ALIASES.items():
            if not hasattr(InferenceRule, target):
                raise ValueError(f"Missing InferenceRule member: {target}")

    def _normalize_shorthands(self, text: str) -> str:
        """Replace various logical symbol shorthands with canonical forms"""
        # Negation
        text = re.sub(r'[~\-−]', '¬', text)
        
        # Conjunction
        text = re.sub(r'[\^&\.\*]', '∧', text)
        
        # Disjunction (standalone 'v' only)
        text = re.sub(r'(?<![a-zA-Z0-9_])v(?![a-zA-Z0-9_])', '∨', text)
        
        # Conditional
        text = re.sub(r'[⇒⊃>]|->', '→', text)
        
        # Biconditional
        text = re.sub(r'[≡]|<>|=', '↔', text)
        text = re.sub(r'<->', '↔', text)  # Special case for multi-char
        
        # Contradiction
        text = re.sub(r'XX|#', '⊥', text)
        
        # Quantifiers
        text = re.sub(r'\(?A([a-w])\)?', r'∀\1.', text)  # Ax -> ∀x.
        text = re.sub(r'\(?E([a-w])\)?', r'∃\1.', text)  # Ex -> ∃x.
        text = re.sub(r'/\\\s*([a-w])', r'∀\1.', text)   # /\x -> ∀x.
        text = re.sub(r'\\/\s*([a-w])', r'∃\1.', text)   # \/x -> ∃x.
        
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

    def _parse_formula(self, text: str) -> Formula:
        """Parse a formula recursively with parentheses handling"""
        # Remove outer parentheses
        while text.startswith('(') and text.endswith(')'):
            text = text[1:-1].strip()
        
        # Parse quantifiers
        if text.startswith("∀"):
            parts = text[1:].split('.', 1)
            if len(parts) < 2:
                raise ParseError(f"Missing dot in universal quantifier: {text}")
            var_name = parts[0].strip()
            body_text = parts[1].strip()
            var = Variable(var_name)
            body = self._parse_formula(body_text)
            return ForAll(var, body)
            
        if text.startswith("∃"):
            parts = text[1:].split('.', 1)
            if len(parts) < 2:
                raise ParseError(f"Missing dot in existential quantifier: {text}")
            var_name = parts[0].strip()
            body_text = parts[1].strip()
            var = Variable(var_name)
            body = self._parse_formula(body_text)
            return Exists(var, body)
            
        # Parse implications (lowest precedence)
        if '→' in text:
            bracket_count = 0
            split_points = []
            for i, char in enumerate(text):
                if char == '(': bracket_count += 1
                elif char == ')': bracket_count -= 1
                elif char == '→' and bracket_count == 0:
                    split_points.append(i)
            
            if split_points:
                # Take last split point for right-associativity
                split_index = split_points[-1]
                left_part = text[:split_index].strip()
                right_part = text[split_index+1:].strip()
                left_formula = self._parse_formula(left_part)
                right_formula = self._parse_formula(right_part)
                return Implies(left_formula, right_formula)
                
        # Parse disjunctions
        if '∨' in text:
            bracket_count = 0
            split_points = []
            for i, char in enumerate(text):
                if char == '(': bracket_count += 1
                elif char == ')': bracket_count -= 1
                elif char == '∨' and bracket_count == 0:
                    split_points.append(i)
            
            if split_points:
                # Take first split point for left-associativity
                split_index = split_points[0]
                left_part = text[:split_index].strip()
                right_part = text[split_index+1:].strip()
                left_formula = self._parse_formula(left_part)
                right_formula = self._parse_formula(right_part)
                return Or(left_formula, right_formula)
                
        # Parse conjunctions
        if '∧' in text:
            bracket_count = 0
            split_points = []
            for i, char in enumerate(text):
                if char == '(': bracket_count += 1
                elif char == ')': bracket_count -= 1
                elif char == '∧' and bracket_count == 0:
                    split_points.append(i)
            
            if split_points:
                # Take first split point for left-associativity
                split_index = split_points[0]
                left_part = text[:split_index].strip()
                right_part = text[split_index+1:].strip()
                left_formula = self._parse_formula(left_part)
                right_formula = self._parse_formula(right_part)
                return And(left_formula, right_formula)
                
        # Parse negations
        if text.startswith('¬'):
            inner = text[1:].strip()
            inner_formula = self._parse_formula(inner)
            return Not(inner_formula)
            
        # Fallback to atomic formula
        if '(' in text:
            name, args_part = text.split('(', 1)
            args = [Variable(arg.strip()) for arg in args_part.rstrip(')').split(',')]
            return Predicate(name.strip(), args)
        else:
            return Predicate(text.strip(), [])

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
        
        # Premise aliases
        if r in ['premise', 'pr', 'assumption', 'assume', 'asm']:
            return 'PREMISE'
            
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

    @staticmethod
    def parse_reference(ref_str: str) -> Union[int, Tuple[int, int]]:
        """Parse references into integers or range tuples"""
        if not isinstance(ref_str, str):
            return ref_str
        clean_str = ref_str.strip().rstrip(',')
        range_match = re.match(r"^(\d+)\s*[\-\u2010-\u2015\u2212\.\.]+\s*(\d+)$", clean_str)
        if range_match:
            return (int(range_match.group(1)), int(range_match.group(2)))
        try:
            return int(clean_str)
        except ValueError:
            raise ParseError(f"Invalid reference: {ref_str}")

    def parse_reference_field(self, ref_input: Any) -> List[Union[int, Tuple[int, int]]]:
        """Parse a reference string or list into discrete line numbers or range tuples"""
        if not ref_input:
            return []
        
        if isinstance(ref_input, list):
            if len(ref_input) == 1 and isinstance(ref_input[0], str):
                ref_input = ref_input[0]
            elif all(isinstance(x, int) for x in ref_input):
                return ref_input

        if isinstance(ref_input, str):
            clean = ref_input.strip()
            range_match = re.match(r"^(\d+)\s*[\-\u2010-\u2015\u2212\.\.]+\s*(\d+)$", clean)
            if range_match:
                return [(int(range_match.group(1)), int(range_match.group(2)))]
            
            tokens = [t.strip() for t in clean.split(',') if t.strip()]
            res = []
            for token in tokens:
                rm = re.match(r"^(\d+)\s*[\-\u2010-\u2015\u2212\.\.]+\s*(\d+)$", token)
                if rm:
                    res.append((int(rm.group(1)), int(rm.group(2))))
                else:
                    digits = [int(d) for d in re.findall(r"\d+", token)]
                    res.extend(digits)
            return res

        if isinstance(ref_input, tuple) and len(ref_input) == 2:
            return [ref_input]

        if isinstance(ref_input, int):
            return [ref_input]

        return []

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
            # Remove outer parentheses
            while formula_text.startswith('(') and formula_text.endswith(')'):
                formula_text = formula_text[1:-1].strip()
        
            # Parse recursively
            formula = self._parse_formula(formula_text)
                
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
                "UNIVERSAL_INTRO": InferenceRule.UNIVERSAL_INTRO,
                "UNIVERSAL_ELIM": InferenceRule.UNIVERSAL_ELIM,
                "EXISTENTIAL_INTRO": InferenceRule.EXISTENTIAL_INTRO,
                "EXISTENTIAL_ELIM": InferenceRule.EXISTENTIAL_ELIM,
                "CONDITIONAL_INTRO": InferenceRule.CONDITIONAL_INTRO,
                "CONTRADICTION_INTRO": InferenceRule.CONTRADICTION_INTRO,
                "CONTRADICTION_ELIM": InferenceRule.CONTRADICTION_ELIM,
                "NEGATION_INTRO": InferenceRule.NEGATION_INTRO,
                "NEGATION_ELIM": InferenceRule.NEGATION_ELIM,
                "DISJUNCTION_INTRO": InferenceRule.DISJUNCTION_INTRO,
                "DISJUNCTION_ELIM": InferenceRule.DISJUNCTION_ELIM,
                "REITERATION": InferenceRule.REITERATION,
                "DOUBLE_NEGATION_ELIM": InferenceRule.DOUBLE_NEGATION_ELIM,
                "BICONDITIONAL_INTRO": InferenceRule.BICONDITIONAL_INTRO,
                "BICONDITIONAL_ELIM": InferenceRule.BICONDITIONAL_ELIM
            }
            
            if rule_name not in rule_map:
                raise ParseError(f"Unknown rule: {raw_rule} (interpreted as {rule_name})")
                
            rule = rule_map[rule_name]
            premises = []
            
            if rule != InferenceRule.PREMISE and len(rule_parts) > 1:
                try:
                    ref_str = ' '.join(rule_parts[1:])
                    premises = self.parse_reference_field(ref_str)
                except ParseError as e:
                    raise ParseError(f"Invalid premise reference: {str(e)}")
            
            lines.append(ProofLine(line_number, formula, rule, premises))
        
        return Proof(lines)
