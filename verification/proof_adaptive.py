#!/usr/bin/env python3
"""Phase 3: exact structural reuse with a workload-dependent bypass.
No solver result is inferred from a hash alone; cache is scoped to identical premises.
Synthetic workloads, not Frama-C verification conditions.
"""
import json
import statistics
import time
import z3
from proof_reduction import groups, certify

def workload(data, repeats):
    return [(name, premises, [original for original,_ in pairs]*repeats)
            for name,premises,pairs in data]

def evaluate(data, mode):
    start=time.perf_counter()
    results=[]; calls=0; hits=0; bypasses=0
    for name,premises,goals in data:
        s=z3.Solver(); s.set(timeout=10000); s.add(*premises)
        # A repeated AST ID identifies exactly the same AST in this Z3 context.
        # Hold all goal objects alive; reuse only within this premise group.
        keys=[g.get_id() for g in goals] if mode=="adaptive" else []
        enabled=bool(keys) and len(set(keys))<len(keys)
        if mode=="adaptive" and not enabled: bypasses+=1
        cache={}
        for j,g in enumerate(goals):
            key=keys[j] if enabled else None
            if enabled and key in cache:
                verdict=cache[key]; hits+=1
            else:
                s.push(); s.add(z3.Not(g)); verdict=str(s.check()); s.pop()
                calls+=1
                if enabled and verdict in ("sat","unsat"): cache[key]=verdict
            results.append((name,j,verdict))
    return results,calls,hits,bypasses,time.perf_counter()-start

def main():
    data=groups()
    equivalences,cost=certify(data)
    reports={}
    for repeats in (1,2,8,32):
        work=workload(data,repeats)
        samples={m:[] for m in ("incremental","adaptive")}
        stats={}
        expected=[(name,j,"unsat" if j%8<6 else "sat")
                  for name,_,goals in work for j in range(len(goals))]
        for rep in range(30):
            order=("incremental","adaptive") if rep%2==0 else ("adaptive","incremental")
            for mode in order:
                verdict,calls,hits,bypass,elapsed=evaluate(work,mode)
                if verdict!=expected: raise RuntimeError("incorrect verdict "+mode)
                samples[mode].append(elapsed)
                stats[mode]={"solver_calls":calls,"cache_hits":hits,"bypassed_groups":bypass}
        med={m:statistics.median(v) for m,v in samples.items()}
        reports[str(repeats)]={"goals":len(expected),"median_seconds":med,
            "speedup":med["incremental"]/med["adaptive"],"stats":stats,
            "samples_seconds":samples}
    print(json.dumps({"scope":"synthetic exact-repeat arithmetic workloads; no Frama-C speedup claim",
       "z3":z3.get_version_string(),"repetitions":30,"phase2_equivalences":equivalences,
       "phase2_certification_seconds":cost,"workloads":reports},indent=2))
if __name__=="__main__":
    main()
