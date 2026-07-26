from fastapi import FastAPI, HTTPException
from fastapi.responses import FileResponse
from pydantic import BaseModel
from fol_parser import FOLParser
from ast_nodes import Proof
from checker import verify_proof

app = FastAPI()

class ProofRequest(BaseModel):
    proof_text: str

@app.get("/")
async def root():
    return FileResponse("index.html")

from fastapi.responses import JSONResponse

@app.post("/api/verify")
async def verify_proof_endpoint(request: ProofRequest):
    try:
        parser = FOLParser()
        proof = parser.parse_proof(request.proof_text)
        valid, errors = verify_proof(proof)
        return {"valid": valid, "errors": errors}
    except Exception as e:
        return JSONResponse(
            status_code=400,
            content={"success": False, "error": str(e)}
        )
