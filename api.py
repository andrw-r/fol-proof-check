from fastapi import FastAPI
from fastapi.responses import FileResponse, JSONResponse
from pydantic import BaseModel
from typing import Optional, List, Any
from fol_parser import FOLParser, ParseError
from ast_nodes import Proof, ProofLine, InferenceRule
from checker import verify_proof

app = FastAPI()

class LineRequest(BaseModel):
    number: Optional[int] = None
    line_number: Optional[int] = None
    formula: Any = ""
    rule: Any = ""
    premises: Any = None
    refs: Any = None

class ProofRequest(BaseModel):
    proof_text: Optional[str] = None
    lines: Optional[List[LineRequest]] = None

@app.get("/")
async def root():
    return FileResponse("index.html")

@app.post("/api/verify")
async def verify_proof_endpoint(request: ProofRequest):
    try:
        parser = FOLParser()
        
        if request.proof_text:
            proof = parser.parse_proof(request.proof_text)
        elif request.lines:
            proof_lines = []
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
            
            for idx, line_req in enumerate(request.lines, 1):
                line_num = line_req.line_number if line_req.line_number is not None else line_req.number
                if line_num is None:
                    line_num = idx

                raw_formula = str(line_req.formula or "").strip()
                try:
                    formula_text = parser._normalize_shorthands(raw_formula)
                    formula = parser._parse_formula(formula_text)
                except Exception as e:
                    return JSONResponse(
                        status_code=200,
                        content={"valid": False, "errors": [f"Line {line_num}: Formula error: {str(e)}"]}
                    )
                
                raw_rule = str(line_req.rule or "").strip()
                norm_rule = parser.normalize_rule_name(raw_rule)
                rule_name = parser.RULE_ALIASES.get(norm_rule.upper(), norm_rule.upper())
                
                if rule_name in rule_map:
                    rule = rule_map[rule_name]
                else:
                    rule = raw_rule
                
                raw_refs = line_req.premises if line_req.premises is not None else line_req.refs
                parsed_premises = []
                if raw_refs is not None:
                    try:
                        if isinstance(raw_refs, str):
                            parsed_premises = parser.parse_reference_field(raw_refs)
                        elif isinstance(raw_refs, (list, tuple)):
                            for ref_item in raw_refs:
                                if isinstance(ref_item, str):
                                    parsed_premises.extend(parser.parse_reference_field(ref_item))
                                elif isinstance(ref_item, tuple) and len(ref_item) == 2:
                                    parsed_premises.append(ref_item)
                                else:
                                    parsed_premises.append(ref_item)
                        else:
                            parsed_premises = [raw_refs]
                    except Exception:
                        parsed_premises = [raw_refs] if not isinstance(raw_refs, list) else list(raw_refs)
                        
                proof_lines.append(ProofLine(line_num, formula, rule, parsed_premises))
            
            proof = Proof(proof_lines)
        else:
            return JSONResponse(
                status_code=200,
                content={"valid": False, "errors": ["Request must contain either 'proof_text' or 'lines'"]}
            )
            
        valid, errors = verify_proof(proof)
        return {"valid": valid, "errors": errors}
    except Exception as e:
        return JSONResponse(
            status_code=200,
            content={"valid": False, "errors": [f"Evaluation error: {str(e)}"]}
        )
