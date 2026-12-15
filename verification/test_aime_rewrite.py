import random
import time
import unittest
import z3
from aime_rewrite import rewrite,verify_rewrite
from aime_ir import compile_problem
from aime_vc import generate,prove_program,verify_program
from aime_smt import prove_smt

V=["x","y","z"]
def make(r,d):
    if not d or r.random()<.25:return r.choice(V+[r.randint(-20,20)])
    op=r.choice(["+","-","*"])
    return [op,r.randint(-5,5) if op=="*" else make(r,d-1),make(r,d-1)]
def evaluate(e,env):
    if type(e) is int:return e
    if type(e) is str:return env[e]
    op,a,b=e
    x,y=evaluate(a,env),evaluate(b,env)
    return x+y if op=="+" else x-y if op=="-" else x*y

class RewriteTests(unittest.TestCase):
    def test_randomized(self):
        r=random.Random(9182)
        for _ in range(5000):
            e=make(r,5); result=rewrite(e,V)
            self.assertIsNotNone(result)
            v=result["expression"];c=result["certificate"]
            self.assertTrue(verify_rewrite(e,v,V,c))
            self.assertEqual(rewrite(v,V)["expression"],v)
            env={k:r.randint(-100,100) for k in V}
            self.assertEqual(evaluate(e,env),evaluate(v,env))
            bad=c.copy();bad[r.randrange(len(bad))]+=1
            self.assertFalse(verify_rewrite(e,v,V,bad))
            self.assertFalse(verify_rewrite(e,["+",v,1],V,c))
        print("rewrite_random_cases=5000 corrupt_certificates=5000 altered_expressions=5000")

    def test_unsupported(self):
        for e in [["*","x","y"],["/","x",2],["+",1,True],"unknown",True,["+",1],2**4096]:
            self.assertIsNone(rewrite(e,V))
        self.assertIsNone(rewrite("x",["x","x"]))
        self.assertFalse(verify_rewrite(0,0,V,[False,0,0,0]))
        for token in ["1x","01","1+2","check-satfoo","1>=2"]:
            source=f"(set-logic QF_LIA)(declare-const x Int)(assert (not (>= {token} 0)))(check-sat)"
            self.assertIsNone(prove_smt(source))

    def test_vc_integration(self):
        pre=[[">=","x",0]]
        body=[["assign","y",["+",["* ",2,"x"],0]]]
        body=[["assign","y",["+",["*",2,"x"],0]],["assign","y",["-",["+", "y","x"],"x"]]]
        post=[[">=","y",0]]
        raw=generate(V,pre,body,post)
        reduced=generate(V,pre,body,post,normalize_assignments=True)
        self.assertEqual([compile_problem(V,p,g) for p,g in raw],[compile_problem(V,p,g) for p,g in reduced])
        certs=prove_program(V,pre,body,post,normalize_assignments=True)
        self.assertTrue(verify_program(V,pre,body,post,certs))
        self.assertNotEqual(raw,reduced)

    def test_benchmark(self):
        r=random.Random(99);expressions=[make(r,5) for _ in range(200)]
        env={v:z3.Int(v) for v in V}
        reduced=[rewrite(e,V) for e in expressions]
        pairs=[(evaluate(e,env),evaluate(t["expression"],env)) for e,t in zip(expressions,reduced)]
        records=[]
        for rep in range(3):
            times={}
            for mode in (("exact","solver") if rep%2==0 else ("solver","exact")):
                start=time.perf_counter()
                if mode=="exact":
                    for e,t in zip(expressions,reduced):
                        self.assertTrue(verify_rewrite(e,t["expression"],V,t["certificate"]))
                else:
                    for a,b in pairs:
                        s=z3.Solver();s.add(a!=b);self.assertEqual(s.check(),z3.unsat)
                times[mode]=time.perf_counter()-start
            records.append(times)
        print("rewrite_benchmark_cases=200 rounds=3 checking_only="+str(records))
