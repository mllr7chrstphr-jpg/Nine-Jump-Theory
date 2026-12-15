"""Diagnostic assertion replay, not the native Frama-C proof gate."""
import argparse
import collections
import json
import pathlib
import time
import z3
from aime_smt_rewrite import transform,nodes

def solve(assertions,timeout):
    start=time.perf_counter()
    s=z3.Solver();s.set(timeout=timeout);s.add(*assertions)
    return {"verdict":str(s.check()),"seconds":time.perf_counter()-start}

def run(p,timeout):
    start=time.perf_counter()
    original=list(z3.parse_smt2_file(str(p)))
    parse_seconds=time.perf_counter()-start
    stats=collections.Counter()
    start=time.perf_counter()
    reduced=[transform(a,stats) for a in original]
    preparation=time.perf_counter()-start
    changed=[(a,b) for a,b in zip(original,reduced) if not a.eq(b)]
    result={"parse_seconds":parse_seconds,"preparation_seconds":preparation,
      "changed_assertions":len(changed),"stats":dict(stats)}
    if not changed:return {**result,"status":"unchanged"}
    # Conservative oracle: no transformed obligation is timed unless each
    # changed assertion is independently established equivalent by Z3.
    start=time.perf_counter()
    for a,b in changed:
        s=z3.Solver();s.set(timeout=timeout);s.add(z3.Xor(a,b))
        if s.check()!=z3.unsat:
            return {**result,"status":"equivalence_unconfirmed","oracle_seconds":time.perf_counter()-start}
    result["oracle_seconds"]=time.perf_counter()-start
    result["nodes_before"]=sum(nodes(a) for a,b in changed)
    result["nodes_after"]=sum(nodes(b) for a,b in changed)
    rounds=[]
    for order in (("baseline","reduced"),("reduced","baseline")):
        rounds.append({mode:solve(original if mode=="baseline" else reduced,timeout) for mode in order})
    return {**result,"status":"tested","rounds":rounds}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("directory",type=pathlib.Path)
    ap.add_argument("--timeout-ms",type=int,default=500)
    ap.add_argument("--output",type=pathlib.Path,default=pathlib.Path("smt-rewrite.json"))
    args=ap.parse_args()
    paths=sorted(args.directory.glob("task-*.smt2"));assert len(paths)==88
    results={}
    for p in paths:
        try:r=run(p,args.timeout_ms)
        except (ValueError,RecursionError,z3.Z3Exception) as e:r={"status":"unsupported","error":str(e)[:300]}
        results[p.name]=r
        print(json.dumps({"file":p.name,**r}),flush=True)
    tested=[r for r in results.values() if r["status"]=="tested"]
    rounds=[x for r in tested for x in r["rounds"]]
    conflicts=sum({x["baseline"]["verdict"],x["reduced"]["verdict"]}=={"sat","unsat"} for x in rounds)
    summary={"tasks":len(paths),"solver":z3.get_version_string(),
      "statuses":dict(collections.Counter(r["status"] for r in results.values())),
      "baseline_seconds":sum(x["baseline"]["seconds"] for x in rounds),
      "reduced_seconds":sum(x["reduced"]["seconds"] for x in rounds),
      "preparation_seconds_all":sum(r.get("preparation_seconds",0) for r in results.values()),
      "oracle_seconds_all":sum(r.get("oracle_seconds",0) for r in results.values()),
      "verdict_pairs":dict(collections.Counter(x["baseline"]["verdict"]+"/"+x["reduced"]["verdict"] for x in rounds)),
      "conflicts":conflicts}
    print(json.dumps(summary),flush=True)
    args.output.write_text(json.dumps({"summary":summary,"tasks":results},indent=2))
    if conflicts:raise SystemExit("contradictory verdicts")
if __name__=="__main__":main()
