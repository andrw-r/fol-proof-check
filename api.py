from fastapi import FastAPI, HTTPException
from fastapi.responses import FileResponse
from pydantic import BaseModel
from fol_parser import FOLParser
from ast_nodes import Proof
from checker import verify_proof
import os

app = FastAPI()

class ProofRequest(BaseModel):
    proof_text: str

@app.get("/")
async def root():
    return FileResponse("index.html")

@app.post("/api/verify")
async def verify_proof_endpoint(request: ProofRequest):
    try:
        # Create parser instance
        parser = FOLParser()
        
        # Parse proof text into Proof object
        proof = parser.parse_proof(request.proof_text)
        
        # Verify proof
        valid, errors = verify_proof(proof)
        
        return {"valid": valid, "errors": errors}
    except Exception as e:
        raise HTTPException(status_code=400, detail=str(e))
