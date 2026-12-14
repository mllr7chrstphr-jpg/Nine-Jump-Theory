#!/usr/bin/env python3
"""Independent ring-buffer and fixed-width bit arithmetic examples.
Compare standard SMT solver to syntax-directed tactics with exact verdict gates.
No claims about third-party software or Frama-C integration.
"""
import json,statistics,time,z3
def workloads():
    cap,head,tail,count=z3.Ints("cap head tail count")
    a,b,c,d=z3.BitVecs("a b c d",8)
    word=z3.Concat(d,c,b,a)
    sumword=z3.ZeroExt(24,a)+(z3.ZeroExt(24,b)<<8)+(z3.ZeroExt(24,c)<<16)+(z3.ZeroExt(24,d)<<24)
    return [
      ("ring_bounds", "QF_LIA", [cap>0,head>=0,head<cap,tail>=0,tail<cap,count>=0,count<cap],
       [z3.If(head+1==cap,0,head+1)>=0,z3.If(head+1==cap,0,head+1)<cap,count+1<=cap,head+1<cap],
       ["unsat","unsat","unsat","sat"]),
      ("header_bits","QF_BV",[],[word==sumword,z3.Extract(7,0,word)==a,z3.Extract(31,24,word)==d,word==0],
       ["unsat","unsat","unsat","sat"])
    ]
def solve(data,mode):
    start=time.perf_counter(); out=[]
    for name,logic,premises,goals,expected in data:
        s=z3.SolverFor(logic) if mode=="routed" else z3.Solver()
        s.set(timeout=10000);s.add(*premises)
        for goal,want in zip(goals,expected):
            s.push();s.add(z3.Not(goal));v=str(s.check());s.pop()
            if v!=want:raise RuntimeError((name,mode,v,want))
            out.append(v)
    return time.perf_counter()-start,out
def main():
    data=workloads()
    samples={k:[] for k in ("generic","routed")}
    for rep in range(40):
        for mode in (("generic","routed") if rep%2==0 else ("routed","generic")):
            elapsed,verdicts=solve(data,mode);samples[mode].append(elapsed)
    med={k:statistics.median(v) for k,v in samples.items()}
    print(json.dumps({"scope":"hand-classified independent ring-buffer and bit-vector models; not an external project",
      "z3":z3.get_version_string(),"goals":8,"negative_controls":2,"repetitions":40,
      "median_seconds":med,"speedup":med["generic"]/med["routed"],"samples_seconds":samples,
      "verdicts":verdicts},indent=2))
if __name__=="__main__": main()
