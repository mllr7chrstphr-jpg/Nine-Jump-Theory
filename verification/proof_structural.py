"""Diagnostic experiment: not a Frama-C proof gate or independent certificate.
Use Z3's own equivalence oracle for each transformed assertion. Reject any
input not in the single-query assertion-only fragment supported by the parser.
"""
import argparse
import json
import pathlib
import time
from collections import Counter
import z3
from proof_corpus_replay import commands

ALLOWED={"set-logic","set-info","declare-sort","declare-datatype","declare-datatypes","declare-fun","declare-const","define-fun","assert","check-sat","exit"}

def check(assertions,timeout):
    s=z3.Solver();s.set(timeout=timeout)
    s.add(*assertions)
    start=time.perf_counter()
    verdict=str(s.check())
    return verdict,time.perf_counter()-start

def inspect(path,timeout):
    data=path.read_bytes()
    cmd=commands(data)
    if not set(cmd)<=ALLOWED or cmd.count("check-sat")!=1 or cmd[-1] not in ("check-sat","exit"):
        return {"status":"unsupported_commands","commands":dict(Counter(cmd))}
    try:
        original=list(z3.parse_smt2_string(data.decode("utf-8")))
    except z3.Z3Exception as e:
        return {"status":"parse_error","error":str(e)[:500]}
    start=time.perf_counter()
    simplified=[z3.simplify(a,arith_lhs=True) for a in original]
    transform_seconds=time.perf_counter()-start
    changed=sum(not a.eq(b) for a,b in zip(original,simplified))
    start=time.perf_counter()
    for a,b in zip(original,simplified):
        if a.eq(b):continue
        if time.perf_counter()-start > 5:
            return {"status":"equivalence_budget_exceeded","changed":changed}
        # Check equivalence without assuming any other assertions.
        s=z3.Solver();s.set(timeout=timeout);s.add(z3.Xor(a,b))
        if s.check()!=z3.unsat:
            return {"status":"equivalence_unconfirmed","changed":changed}
    certificate_seconds=time.perf_counter()-start
    rounds=[]
    for rep in range(2):
        times={}
        for name,items in ([("baseline",original),("reduced",simplified)] if rep==0 else [("reduced",simplified),("baseline",original)]):
            verdict,seconds=check(items,timeout)
            times[name]={"verdict":verdict,"seconds":seconds}
        rounds.append(times)
    return {"status":"tested","assertions":len(original),"changed":changed,
            "transform_seconds":transform_seconds,"equivalence_seconds":certificate_seconds,
            "rounds":rounds}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("directory",type=pathlib.Path)
    p.add_argument("--timeout-ms",type=int,default=500)
    p.add_argument("--output",type=pathlib.Path,default=pathlib.Path("structural.json"))
    args=p.parse_args()
    report={}
    conflicts=0
    paths=sorted(args.directory.glob("task-*.smt2"))
    assert len(paths)==88
    for path in paths:
        row=inspect(path,args.timeout_ms)
        report[path.name]=row
        for r in row.get("rounds",[]):
            if {r["baseline"]["verdict"],r["reduced"]["verdict"]}=={"sat","unsat"}:conflicts+=1
        print(json.dumps({"file":path.name,**row}),flush=True)
    tested=[v for v in report.values() if v["status"]=="tested"]
    a=sum(r["baseline"]["seconds"] for v in tested for r in v["rounds"])
    b=sum(r["reduced"]["seconds"] for v in tested for r in v["rounds"])
    prep=sum(v["transform_seconds"]+v["equivalence_seconds"] for v in tested)
    summary={"solver":z3.get_version_string(),"statuses":dict(Counter(v["status"] for v in report.values())),
        "changed_assertions":sum(v["changed"] for v in tested),"baseline_seconds":a,
        "reduced_seconds":b,"preparation_seconds_once":prep,"conflicts":conflicts}
    print(json.dumps(summary),flush=True)
    args.output.write_text(json.dumps({"summary":summary,"tasks":report},indent=2))
    if conflicts:raise SystemExit("contradictory verdicts")
if __name__=="__main__":main()
