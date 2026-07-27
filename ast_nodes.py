from __future__ import annotations
from dataclasses import dataclass
from enum import Enum
from typing import List, Union, Tuple

@dataclass(frozen=True)
class Variable:
    name: str

    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class Constant:
    name: str

    def __str__(self) -> str:
        return self.name

@dataclass(frozen=True)
class Function:
    name: str
    args: List[Term]

    def __str__(self) -> str:
        args_str = ", ".join(str(arg) for arg in self.args)
        return f"{self.name}({args_str})"

Term = Union[Variable, Constant, Function]

@dataclass(frozen=True)
class Predicate:
    name: str
    args: List[Term]

    def __eq__(self, other) -> bool:
        return (isinstance(other, Predicate) and 
                self.name == other.name and 
                self.args == other.args)

    def __str__(self) -> str:
        args_str = ", ".join(str(arg) for arg in self.args)
        return f"{self.name}({args_str})"

@dataclass(frozen=True)
class Not:
    formula: Formula

    @property
    def operand(self) -> Formula:
        return self.formula

    def __eq__(self, other) -> bool:
        return isinstance(other, Not) and self.formula == other.formula

    def __str__(self) -> str:
        return f"¬{self.formula}"

@dataclass(frozen=True)
class And:
    left: Formula
    right: Formula

    def __eq__(self, other) -> bool:
        return (isinstance(other, And) and 
                self.left == other.left and 
                self.right == other.right)

    def __str__(self) -> str:
        return f"({self.left} ∧ {self.right})"

@dataclass(frozen=True)
class Or:
    left: Formula
    right: Formula

    def __eq__(self, other) -> bool:
        return (isinstance(other, Or) and 
                self.left == other.left and 
                self.right == other.right)

    def __str__(self) -> str:
        return f"({self.left} ∨ {self.right})"

@dataclass(frozen=True)
class Implies:
    left: Formula
    right: Formula

    def __eq__(self, other) -> bool:
        return (isinstance(other, Implies) and 
                self.left == other.left and 
                self.right == other.right)

    def __str__(self) -> str:
        return f"({self.left} → {self.right})"

@dataclass(frozen=True)
class ForAll:
    variable: Variable
    formula: Formula

    def __eq__(self, other) -> bool:
        return (isinstance(other, ForAll) and 
                self.variable == other.variable and 
                self.formula == other.formula)

    def __str__(self) -> str:
        return f"∀{self.variable}. {self.formula}"

@dataclass(frozen=True)
class Exists:
    variable: Variable
    formula: Formula

    def __eq__(self, other) -> bool:
        return (isinstance(other, Exists) and 
                self.variable == other.variable and 
                self.formula == other.formula)

    def __str__(self) -> str:
        return f"∃{self.variable}. {self.formula}"

Formula = Union[Predicate, Not, And, Or, Implies, ForAll, Exists]

class InferenceRule(Enum):
    PREMISE = "Premise"
    MODUS_PONENS = "Modus Ponens"
    AND_INTRO = "And Introduction"
    AND_ELIM = "And Elimination"
    UNIVERSAL_INTRO = "Universal Introduction"
    UNIVERSAL_ELIM = "Universal Elimination"
    EXISTENTIAL_INTRO = "Existential Introduction"
    EXISTENTIAL_ELIM = "Existential Elimination"
    CONDITIONAL_INTRO = "Conditional Introduction"
    CONTRADICTION_INTRO = "Contradiction Introduction"
    CONTRADICTION_ELIM = "Contradiction Elimination"
    NEGATION_INTRO = "Negation Introduction"
    NEGATION_ELIM = "Negation Elimination"
    DISJUNCTION_INTRO = "Disjunction Introduction"
    DISJUNCTION_ELIM = "Disjunction Elimination"
    REITERATION = "Reiteration"
    DOUBLE_NEGATION_ELIM = "Double Negation Elimination"
    BICONDITIONAL_INTRO = "Biconditional Introduction"
    BICONDITIONAL_ELIM = "Biconditional Elimination"

@dataclass(frozen=True)
class ProofLine:
    line_number: int
    formula: Formula
    rule: InferenceRule
    premises: List[Union[int, Tuple[int, int]]]

    def __str__(self) -> str:
        premises_str = ", ".join(
            f"{ref[0]}-{ref[1]}" if isinstance(ref, tuple) else str(ref) 
            for ref in self.premises
        ) if self.premises else ""
        return f"{self.line_number}: {self.formula}   [{self.rule.value}{f' from {premises_str}' if premises_str else ''}]"

@dataclass(frozen=True)
class Proof:
    lines: List[ProofLine]

    def __str__(self) -> str:
        return "\n".join(str(line) for line in self.lines)

CONTRADICTION = Predicate("⊥", [])
