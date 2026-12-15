"""Experimental restricted QF_LIA solver. Not a general SMT-LIB implementation."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
from aime_smt import prove_smt, verify_smt

def digest(source):
    return hashlib.sha256(source.encode("utf-8")).hexdigest()

def validate(source, envelope):
    return (type(envelope) is dict
            and set(envelope)=={"format","sha256","certificate"}
            and envelope["format"]=="aime-affine-v1"
            and envelope["sha256"]==digest(source)
            and verify_smt(source,envelope["certificate"]))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",help="SMT-LIB file or - for stdin")
    p.add_argument("--certificate",type=Path,help="write proof certificate")
    p.add_argument("--verify",type=Path,help="validate existing certificate without proof search")
    args=p.parse_args()
    if args.certificate and args.verify:p.error("choose generation or validation")
    try:
        raw=(sys.stdin.buffer.read(1000001) if args.input=="-" else Path(args.input).read_bytes())
        if len(raw)>1000000:raise ValueError("input limit")
        source=raw.decode("utf-8")
        if args.verify:
            if args.verify.stat().st_size>1000000:raise ValueError("certificate limit")
            envelope=json.loads(args.verify.read_text())
            ok=validate(source,envelope)
            print("valid" if ok else "invalid")
            return 0 if ok else 1
        cert=prove_smt(source)
        if cert is None:
            print("unknown")
            return 0
        envelope={"format":"aime-affine-v1","sha256":digest(source),"certificate":cert}
        if not validate(source,envelope):raise ValueError("certificate validation failed")
        if args.certificate:args.certificate.write_text(json.dumps(envelope,indent=2)+"\n")
        print("unsat")
        return 0
    except (OSError,ValueError,TypeError,RecursionError) as exc:
        print("error: "+str(exc),file=sys.stderr)
        return 2
if __name__=="__main__":sys.exit(main())
