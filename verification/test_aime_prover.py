import random
import statistics
import time
import unittest
from aime_check import check
from aime_prover import prove

class ProverTests(unittest.TestCase):
    def test_rank_cases(self):
        cases=[
            ([[0,1,0],[0,0,1]],[0,3,7],True),
            ([[0,2],[0,3]],[0,7],True),
            ([[0,-1,0],[0,0,-1]],[0,-4,-5],True),
            ([[0,2,0],[0,0,2]],[0,1,1],False),
            ([[0,1]],[0,-1],False),
            ([[-1,0]],[0,0],True),
            ([],[9,0],True)
        ]
        for p,g,want in cases:
            for direct in (False,True):
                c=prove(p,g,direct=direct)
                self.assertEqual(c is not None,want,(p,g,direct))
                if c is not None:self.assertTrue(check(p,g,**c))
    def test_differential_and_timing(self):
        rng=random.Random(2026);cases=[]
        for _ in range(250):
            p=[[rng.randint(-4,4) for _ in range(4)] for _ in range(5)]
            i,j=rng.sample(range(5),2);a,b=rng.randint(1,8),rng.randint(1,8)
            g=[a*x+b*y for x,y in zip(p[i],p[j])];g[0]+=rng.randrange(4)
            cases.append((p,g))
            cases.append((p,[x+rng.randint(-2,2) for x in g]))
        times={False:[],True:[]}
        for rep in range(5):
            results={}
            for mode in ((False,True) if rep%2==0 else (True,False)):
                start=time.perf_counter()
                certs=[prove(p,g,direct=mode) for p,g in cases]
                times[mode].append(time.perf_counter()-start)
                results[mode]=[c is not None for c in certs]
                for (p,g),c in zip(cases,certs):
                    if c is not None:self.assertTrue(check(p,g,**c))
            self.assertEqual(results[False],results[True])
        a,b=statistics.median(times[False]),statistics.median(times[True])
        print(f"cases={len(cases)} baseline_seconds={a:.6f} direct_seconds={b:.6f} speedup={a/b:.3f}")
if __name__=="__main__":unittest.main()
