import random
import unittest
from aime_ir import compile_problem, certify, verify, lower

def evaluate(expr,env):
    if type(expr) is int:return expr
    if type(expr) is str:return env[expr]
    op,a,b=expr
    x,y=evaluate(a,env),evaluate(b,env)
    if op=="+":return x+y
    if op=="-":return x-y
    if op=="*":return x*y
    raise ValueError(op)

class IRTests(unittest.TestCase):
    def test_copy(self):
        v=["f","s","T"]
        p=[[">=","f","s"],[">=",["-","T","f"],"s"],[">","s",0]]
        g=[">=","T",["*",2,"s"]]
        c=certify(v,p,g)
        self.assertIsNotNone(c)
        self.assertTrue(verify(v,p,g,c))
        self.assertFalse(verify(v,p,[">","T",["*",2,"s"]],c))
        self.assertFalse(verify(v,p,g,{"weights":[1,0,0],"slack":0}))
    def test_strict_integer(self):
        self.assertEqual(compile_problem(["x"],[[">","x",0]],[">=","x",1]),([[-1,1]],[-1,1]))
    def test_reject(self):
        for bad in [["*","x","y"],["div","x",2],["cast","x",32],True,["+", "x", "z"]]:
            self.assertIsNone(certify(["x","y"],[],[">=",bad,0]))
        self.assertIsNone(certify(["x","x"],[],[">=","x",0]))
        self.assertFalse(verify(["x"],[],[">=",0,0],{"weights":[],"slack":0,"extra":1}))
    def test_lowering_semantics(self):
        rng=random.Random(2026);v=["x","y","z"]
        def gen(depth):
            if depth==0:return rng.choice(v+[rng.randint(-10,10)])
            op=rng.choice(["+","-","*"])
            return [op,rng.randint(-8,8) if op=="*" else gen(depth-1),gen(depth-1)]
        for _ in range(5000):
            expr=gen(rng.randrange(5))
            env={x:rng.randint(-100,100) for x in v}
            row=lower(expr,v)
            self.assertEqual(evaluate(expr,env),sum(a*b for a,b in zip(row,[1]+[env[x] for x in v])))
if __name__=="__main__":unittest.main()
