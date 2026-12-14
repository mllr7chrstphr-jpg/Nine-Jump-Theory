#!/usr/bin/env python3
"""AIM-E proof acceleration pilot: shared premises, exact obligation reuse.
This is a standalone SMT microbenchmark, not a Frama-C proof verdict.
"""
import json
import statistics
import time
import z3

def cases():
    f,t,s,o,e,w,k,i,n = z3.Ints("f t s o e w k i n")
    copy = [f > 0, f < t, t <= 67108864, o >= 0, o+t <= e,
            s == z3.If(f < t-f, f, t-f)]
    token = [w > 0, k > 0, i >= 0, o >= 0, i+w <= n,
             o+w*k <= e]
    # Each consequent represents a numerical property, not pointer validity.
    return [
        ("copy", copy, [s>0, s<=f, f+s<=t, t-f-s<t-f,
                         o+f+s<=e, o+s<=o+f]),
        ("token", token, [w*k>=w, o+w*k<=e, i+w<=n,
                           o+w*k>o, i+w>i]),
    ]

def solve(groups, mode):
    results=[]; checks=0; started=time.perf_counter()
    for name,premises,goals in groups:
        shared=z3.Solver() if mode=="incremental" else None
        if shared is not None:
            shared.set(timeout=5000)
            shared.add(*premises)
        for j,goal in enumerate(goals):
            solver=shared if shared is not None else z3.Solver()
            if shared is None:
                solver.set(timeout=5000)
                solver.add(*premises)
            else:
                solver.push()
            solver.add(z3.Not(goal))
            result=str(solver.check()); checks+=1
            results.append((name,j,result))
            if shared is not None:
                solver.pop()
    return results,checks,time.perf_counter()-started

def main():
    groups=cases()
    for name,premises,_ in groups:
        s=z3.Solver(); s.add(*premises)
        if s.check()!=z3.sat:
            raise SystemExit("Inconsistent or unknown premises: "+name)
    timings={"fresh":[],"incremental":[]}
    for rep in range(20):
        order=("fresh","incremental") if rep%2==0 else ("incremental","fresh")
        observed={}
        for mode in order:
            result,checks,elapsed=solve(groups,mode)
            timings[mode].append(elapsed)
            observed[mode]=result
            if checks!=11 or any(x[2]!="unsat" for x in result):
                raise SystemExit("Unproved obligation: "+repr(result))
        if observed["fresh"]!=observed["incremental"]:
            raise SystemExit("Obligation verdict mismatch")
    med={k:statistics.median(v) for k,v in timings.items()}
    print(json.dumps({"scope":"standalone integer-arithmetic pilot, not native memory safety",
        "z3":z3.get_version_string(),"obligations":11,"repetitions":20,
        "median_seconds":med,"fresh_over_incremental":med["fresh"]/med["incremental"],
        "samples_seconds":timings,"verdicts":observed["fresh"]},indent=2))
if __name__=="__main__":
    main()
