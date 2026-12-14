import random
import unittest
from aime_check import check
class KernelTests(unittest.TestCase):
    def test_copy_bounds(self):
        # Variables: f, step, total. Premises f-step>=0, total-f-step>=0, step-1>=0.
        p=[[0,1,-1,0],[0,-1,-1,1],[-1,0,1,0]]
        self.assertTrue(check(p,[0,0,-2,1],[1,1,0],0))
        self.assertTrue(check(p,[0,-1,0,1],[0,1,1],1))
        self.assertFalse(check(p,[0,0,-2,1],[1,0,0],0))
    def test_no_assumptions(self):
        self.assertTrue(check([], [3,0], [],3))
        self.assertFalse(check([], [-1,0], [],0))
        self.assertFalse(check([], [0,1], [],0))
    def test_reject_malformed(self):
        for w in [-1,True,1.0,2**4096]:
            self.assertFalse(check([[0,1]],[0,1],[w],0))
        self.assertFalse(check([[0,1]],[0,1,0],[1],0))
        self.assertFalse(check([[0,1]],[0,1],[],0))
        self.assertFalse(check([[0,1]],[0,1],[1],-1))
    def test_generated_and_corrupt(self):
        rng=random.Random(194)
        for _ in range(5000):
            n=rng.randrange(1,12); m=rng.randrange(1,10)
            p=[[rng.randrange(-100,101) for _ in range(n)] for _ in range(m)]
            w=[rng.randrange(0,20) for _ in range(m)]; slack=rng.randrange(20)
            g=[sum(row[j]*v for row,v in zip(p,w)) for j in range(n)]
            g[0]+=slack
            self.assertTrue(check(p,g,w,slack))
            g[rng.randrange(n)]+=1
            self.assertFalse(check(p,g,w,slack))
if __name__=="__main__": unittest.main()
