"""Experimental hybrid solver; external results are never AIM-E certificates."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from aime_smt import prove_smt, verify_smt

def route(source, external="z3", timeout=5):
    cert=prove_smt(source)
    if cert is not None:
        if not verify_smt(source,cert):
            raise RuntimeError("internal certificate invalid")
        return {"verdict":"unsat","origin":"aime-certified","certificate":cert}
    # Fallback only for trusted local benchmark inputs. No shell invocation.
    try:
        p=subprocess.run([external,"-in","-smt2"],input=source,text=True,
                         capture_output=True,timeout=timeout)
    except (OSError,subprocess.TimeoutExpired):
        return {"verdict":"unknown","origin":"external-unavailable"}
    answers=[line.strip() for line in p.stdout.splitlines() if line.strip()]
    if p.returncode or p.stderr.strip() or len(answers)!=1 or answers[0] not in ("sat","unsat","unknown"):
        return {"verdict":"unknown","origin":"external-error"}
    return {"verdict":answers[0],"origin":"external-unchecked"}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("--external",default="z3")
    p.add_argument("--timeout",type=int,default=5)
    a=p.parse_args()
    if not 1<=a.timeout<=60:p.error("timeout range")
    if a.input.stat().st_size>1000000:p.error("input limit")
    print(json.dumps(route(a.input.read_text(),a.external,a.timeout)))
if __name__=="__main__":main()
