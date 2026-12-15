#!/usr/bin/env python3
"""Replay captured, self-contained Z3 inputs without changing formulas.
Diagnostic only: does not replace the Frama-C proof gate.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time
from collections import Counter
import re

# Lex SMT-LIB comments, strings and quoted symbols before counting commands.
TOKEN = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s();"]+')
ALLOWED = {"set-logic","set-option","set-info","declare-sort","define-sort","declare-fun","declare-const","define-fun","define-fun-rec","define-funs-rec","declare-datatype","declare-datatypes","assert","check-sat","check-sat-assuming","get-info","get-model","get-value","get-unsat-core","exit","push","pop","echo"}
def commands(data):
    depth=0; head=False; out=[]
    for token in TOKEN.findall(data.decode("utf-8")):
        if token.startswith(";"): continue
        if token=="(":
            if depth==0: head=True
            depth+=1
        elif token==")":
            depth-=1
            if depth<0: raise ValueError("unbalanced input")
        elif head:
            out.append(token); head=False
    if depth: raise ValueError("unbalanced input")
    return out

def solve(executable, path, timeout):
    try:
        p=subprocess.run([executable,"-smt2",str(path.resolve())],
                         capture_output=True,text=True,timeout=timeout,
                         cwd=path.parent)
    except subprocess.TimeoutExpired:
        return "timeout"
    lines=p.stdout.splitlines()
    answers=[x.strip() for x in lines if x.strip() in ("sat","unsat","unknown")]
    if p.returncode or len(answers)!=1 or "(error" in p.stdout or p.stderr.strip():
        return "unsupported_or_error"
    return answers[0]

def run(files, executable, timeout, reuse):
    start=time.perf_counter(); cache={}; results={}; calls=hits=0
    for p,b in files:
        # Exact bytes, rather than a digest or a textual similarity score.
        # Exclude obvious external dependencies and multi-query inputs.
        try:
            cmd=commands(b)
            eligible=set(cmd)<=ALLOWED and sum(c in ("check-sat","check-sat-assuming") for c in cmd)==1
        except (UnicodeError,ValueError):
            eligible=False
        if not eligible:
            results[p.name]="unsupported_input";continue
        if reuse and b in cache:
            verdict=cache[b];hits+=1
        else:
            verdict=solve(executable,p,timeout);calls+=1
            # Do not reuse a timeout or an inconclusive result.
            if reuse and verdict in ("sat","unsat"):cache[b]=verdict
        results[p.name]=verdict
    return {"seconds":time.perf_counter()-start,"calls":calls,"hits":hits,"verdicts":results}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("directory",type=Path)
    ap.add_argument("--z3",default="z3")
    ap.add_argument("--timeout",type=int,default=15)
    ap.add_argument("--output",type=Path,default=Path("corpus-replay.json"))
    args=ap.parse_args()
    paths=sorted(args.directory.glob("task-*.smt2"))
    if not paths:raise SystemExit("No captured tasks")
    files=[(p,p.read_bytes()) for p in paths]
    report={"scope":"actual solver input replay; not a native proof certificate",
      "solver":subprocess.check_output([args.z3,"--version"],text=True).strip(),
      "tasks":len(files),"distinct_exact_inputs":len(set(b for p,b in files)),
      "manifest":{p.name:hashlib.sha256(b).hexdigest() for p,b in files},
      "timeout_seconds":args.timeout,"rounds":[]}
    conflict=False
    for rep in range(2):
        runs={}
        for mode in (("baseline","reuse") if rep==0 else ("reuse","baseline")):
            runs[mode]=run(files,args.z3,args.timeout,mode=="reuse")
        a,b=(runs[m]["verdicts"] for m in ("baseline","reuse"))
        conflicts=[k for k in a if {a[k],b[k]}=={"sat","unsat"}]
        mismatch=[k for k in a if a[k]!=b[k]]
        conflict|=bool(conflicts)
        report["rounds"].append({"runs":runs,"verdict_mismatches":mismatch,
                                  "contradictory_verdicts":conflicts,
                                  "speedup":runs["baseline"]["seconds"]/runs["reuse"]["seconds"]})
        print(json.dumps({"round":rep,"tasks":len(files),
              "baseline_seconds":runs["baseline"]["seconds"],"reuse_seconds":runs["reuse"]["seconds"],
              "calls":{m:r["calls"] for m,r in runs.items()},"hits":runs["reuse"]["hits"],
              "outcomes":{m:dict(Counter(r["verdicts"].values())) for m,r in runs.items()},
              "mismatches":len(mismatch),"conflicts":len(conflicts)}),flush=True)
    args.output.write_text(json.dumps(report,indent=2))
    if conflict:raise SystemExit("Contradictory solver verdicts")
if __name__=="__main__":main()
