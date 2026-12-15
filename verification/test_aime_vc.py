import random
import statistics
import time
import unittest
import z3
from aime_vc import prove_program,verify_program,generate
from aime_hybrid import route
from test_aime_hybrid import sample

class ProgramTests(unittest.TestCase):
    def test_copy_step(self):
        v=["f","s","T"]
        p=[[">=","f","s"],[">=",["-","T","f"],"s"]]
        body=[["assign","f",["+","f","s"]],["assert",[">=","T","f"]]]
        post=[[">=","f",["*",2,"s"]]]
        cert=prove_program(v,p,body,post)
        self.assertTrue(verify_program(v,p,body,post,cert))
        self.assertFalse(verify_program(v,p,body,[[">","f",["*",2,"s"]]],cert))
        self.assertFalse(verify_program(v,p,body,post,cert[:1]))
    def test_sequential(self):
        v=["x","y"]
        p=[[">=","x",0]]
        b=[["assign","y","x"],["assign","x",["+","x",1]],["assign","y",["+","y","x"]]]
        g=[[">=","y",1]]
        c=prove_program(v,p,b,g)
        self.assertTrue(verify_program(v,p,b,g,c))
        self.assertIsNone(prove_program(v,p,b,[[">","y",1]])[0])
    def test_branch_absolute_value(self):
        v=["x","y"]
        body=[["if",[">=","x",0],[["assign","y","x"]],[["assign","y",["-",0,"x"]]]]]
        post=[[">=","y",0]]
        cert=prove_program(v,[],body,post)
        self.assertEqual(len(cert),2)
        self.assertTrue(verify_program(v,[],body,post,cert))
        self.assertFalse(verify_program(v,[],body,post,cert[:1]))
        self.assertIsNone(prove_program(v,[],body,[[">","y",0]])[0])
        self.assertTrue(verify_program(v,[],body,[[">=","y",0]],cert))
    def test_branch_strict_guard_and_join(self):
        v=["x","y"]
        body=[["if",[">","x",0],[["assign","y",["-","x",1]]],[["assign","y",["-",0,"x"]]]],
              ["assign","y",["+","y",1]],
              ["assert",[">","y",0]]]
        post=[[">=","y",1]]
        cert=prove_program(v,[],body,post)
        self.assertEqual(len(cert),4)
        self.assertTrue(verify_program(v,[],body,post,cert))
        changed=[["if",[">=","x",0],body[0][2],body[0][3]],*body[1:]]
        self.assertFalse(verify_program(v,[],changed,post,cert))
    def test_loop_countdown(self):
        v=["x"]
        pre=[[">=","x",0]]
        loop=["while",[">","x",0],[[">=","x",0]],"x",[["assign","x",["-","x",1]]]]
        post=[[">=",0,"x"],[">=","x",0]]
        c=prove_program(v,pre,[loop],post)
        self.assertEqual(len(c),6)
        self.assertTrue(verify_program(v,pre,[loop],post,c))
        self.assertFalse(verify_program(v,pre,[loop],post,c[:-1]))
        bad=loop[:4]+[[["assign","x","x"]]]
        self.assertFalse(verify_program(v,pre,[bad],post,prove_program(v,pre,[bad],post)))
        bad=loop[:4]+[[["assign","x",["-","x",2]]]]
        self.assertFalse(verify_program(v,pre,[bad],post,prove_program(v,pre,[bad],post)))
    def test_loop_havoc(self):
        v=["x","y"]
        pre=[[">=","x",0],[">=","y",0]]
        loop=["while",[">","x",0],[[">=","x",0]],"x",[["assign","x",["-","x",1]],["assign","y",-1]]]
        post=[[">=","y",0]]
        c=prove_program(v,pre,[loop],post)
        self.assertIsNone(c[-1])
        self.assertFalse(verify_program(v,pre,[loop],post,c))
    def test_unsupported(self):
        with self.assertRaises(ValueError):generate(["x"],[],[["while",True]],[[">=","x",0]])
        with self.assertRaises(ValueError):generate(["x"],[],[["assign","x",["*","x","x"]]],[[">=","x",0]])
    def test_persistent_solver(self):
        rng=random.Random(195)
        cases=[sample(rng.randint(1,8),rng.randint(1,8),i%4==0) for i in range(120)]
        from aime_smt import prove_smt,verify_smt
        times={False:[],True:[]}
        for rep in range(5):
            results={}
            for hybrid in ((False,True) if rep%2==0 else (True,False)):
                solver=z3.SolverFor("QF_LIA")
                start=time.perf_counter();out=[];calls=0
                for s in cases:
                    c=prove_smt(s) if hybrid else None
                    if c is not None:
                        self.assertTrue(verify_smt(s,c));out.append("unsat")
                    else:
                        solver.push()
                        solver.add(z3.parse_smt2_string(s.replace("(set-logic QF_LIA)","").replace("(check-sat)","")))
                        out.append(str(solver.check()));calls+=1
                        solver.pop()
                times[hybrid].append(time.perf_counter()-start)
                self.assertEqual(calls,30 if hybrid else 120)
                results[hybrid]=out
            self.assertEqual(results[False],results[True])
            self.assertEqual(results[False],["sat" if i%4==0 else "unsat" for i in range(120)])
        a,b=statistics.median(times[False]),statistics.median(times[True])
        print(f"persistent_cases=120 baseline_seconds={a:.6f} hybrid_seconds={b:.6f} speedup={a/b:.3f} z3={z3.get_version_string()}")
if __name__=="__main__":unittest.main()
