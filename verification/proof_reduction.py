#!/usr/bin/env python3
"""Controlled arithmetic reduction pilot; not a Frama-C verdict.
Every rewrite is checked under identical premises, with positive and negative controls.
"""
import json
import statistics
import time
import z3

def groups():
    f,t,s,o,e,w,k,i,n,r = z3.Ints("f t s o e w k i n r")
    m=z3.If(f<t-f,f,t-f)
    return [
      ("copy", [0<f,f<t,t<=67108864,o>=0,o+t<=e,s==m],
       [(s>0,m>0),(s<=f,m<=f),(f+s<=t,m<=t-f),
        (t-f-s<t-f,s>0),(o+f+s<=e,f+s<=e-o),
        (o+s<=o+f,s<=f),(s>f,s>f),(s==0,m==0)]),
      ("token",[w>0,k>0,r>=0,i>=0,o>=0,i+w<=n,w*k<=r,r<=e-o],
       [(w*k<=r,w<=r/k),(w*k>=w,k>=1),(o+w*k<=e,w*k<=e-o),
        (i+w<=n,w<=n-i),(o+w*k>o,w*k>0),(i+w>i,w>0),
        (w*k>r,w>r/k),(w*k==0,w==0)])
    ]

def solver():
    s=z3.Solver()
    s.set(timeout=10000)
    return s

def certify(data):
    start=time.perf_counter()
    count=0
    for name,premises,pairs in data:
        s=solver(); s.add(*premises)
        if s.check()!=z3.sat:
            raise RuntimeError("inconsistent premises "+name)
        for j,(original,reduced) in enumerate(pairs):
            s.push(); s.add(z3.Xor(original,reduced))
            verdict=s.check(); s.pop()
            if verdict!=z3.unsat:
                raise RuntimeError(f"uncertified rewrite {name}:{j}: {verdict}")
            count+=1
    return count,time.perf_counter()-start

def run(data,mode):
    start=time.perf_counter()
    results=[]; checks=0; reused=0
    for name,premises,pairs in data:
        s=solver(); s.add(*premises)
        cache={}
        for j,(original,reduced) in enumerate(pairs):
            goal=original if mode=="incremental" else reduced
            if mode=="reduced_cached":
                goal=z3.simplify(goal)
                key=goal.sexpr()
            else:
                key=None
            if key is not None and key in cache:
                verdict=cache[key]; reused+=1
            else:
                s.push(); s.add(z3.Not(goal))
                verdict=str(s.check()); s.pop(); checks+=1
                if key is not None: cache[key]=verdict
            results.append((name,j,verdict))
    return results,checks,reused,time.perf_counter()-start

def main():
    data=groups()
    count,cost=certify(data)
    modes=["incremental","reduced","reduced_cached"]
    samples={m:[] for m in modes}
    calls={}; reuse={}
    expected=[("copy",j,"unsat" if j<6 else "sat") for j in range(8)]
    expected += [("token",j,"unsat" if j<6 else "sat") for j in range(8)]
    for rep in range(30):
        order=modes[rep%3:]+modes[:rep%3]
        for mode in order:
            results,checks,reused,elapsed=run(data,mode)
            if results!=expected:
                raise RuntimeError(f"unexpected verdict {mode}: {results}")
            samples[mode].append(elapsed); calls[mode]=checks; reuse[mode]=reused
    med={m:statistics.median(samples[m]) for m in modes}
    print(json.dumps({"scope":"standalone integer arithmetic; no native memory claims",
      "z3":z3.get_version_string(),"equivalence_checks":count,
      "one_time_certification_seconds":cost,"valid_goals":12,"negative_controls":4,
      "repetitions":30,"median_seconds":med,"solver_calls_per_round":calls,
      "cache_hits_per_round":reuse,
      "speedup_vs_incremental":{m:med["incremental"]/med[m] for m in modes},
      "break_even_rounds":{m:(cost/(med["incremental"]-med[m]) if med[m]<med["incremental"] else None) for m in modes[1:]},
      "samples_seconds":samples,"verdicts":expected},indent=2))

if __name__=="__main__":
    main()
