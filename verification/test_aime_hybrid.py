import random
import shutil
import subprocess
import time
import statistics
import unittest
from aime_hybrid import route
from aime_smt import verify_smt

def sample(a,b,negative=False):
    return f"""(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (not (>= (+ (* {'(- '+str(a)+')' if negative else a} x) (* {b} y)) 0)))
(check-sat)"""

class HybridTests(unittest.TestCase):
    def test_routes(self):
        s=sample(3,7)
        r=route(s,external="/nonexistent")
        self.assertEqual(r["origin"],"aime-certified")
        self.assertTrue(verify_smt(s,r["certificate"]))
        self.assertEqual(route(sample(3,7,True),external="/nonexistent")["verdict"],"unknown")
        r=route(sample(3,7,True))
        self.assertEqual(r,{"verdict":"sat","origin":"external-unchecked"})
    def test_benchmark(self):
        self.assertIsNotNone(shutil.which("z3"))
        rng=random.Random(195)
        cases=[sample(rng.randint(1,8),rng.randint(1,8),i%4==0) for i in range(120)]
        times={"baseline":[],"hybrid":[]}
        for rep in range(3):
            results={}
            for mode in (("baseline","hybrid") if rep%2==0 else ("hybrid","baseline")):
                start=time.perf_counter()
                if mode=="baseline":
                    out=[]
                    for s in cases:
                        p=subprocess.run(["z3","-in","-smt2"],input=s,text=True,capture_output=True,timeout=5)
                        self.assertEqual(p.returncode,0)
                        out.append(p.stdout.strip())
                else:
                    records=[route(s) for s in cases]
                    out=[r["verdict"] for r in records]
                    self.assertEqual(sum(r["origin"]=="aime-certified" for r in records),90)
                    self.assertEqual(sum(r["origin"]=="external-unchecked" for r in records),30)
                times[mode].append(time.perf_counter()-start)
                results[mode]=out
            self.assertEqual(results["baseline"],results["hybrid"])
            self.assertEqual(results["baseline"],["sat" if i%4==0 else "unsat" for i in range(120)])
        a,b=statistics.median(times["baseline"]),statistics.median(times["hybrid"])
        print(f"hybrid_cases=120 certified=90 external=30 baseline_seconds={a:.6f} hybrid_seconds={b:.6f} speedup={a/b:.3f}")
if __name__=="__main__":unittest.main()
