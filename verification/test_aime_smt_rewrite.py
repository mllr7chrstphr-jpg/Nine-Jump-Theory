import collections
import unittest
import z3
from aime_smt_rewrite import transform,nodes

class SmtRewriteTests(unittest.TestCase):
    def equivalent(self,a,b):
        s=z3.Solver();s.set(timeout=3000);s.add(a!=b)
        self.assertEqual(s.check(),z3.unsat)
    def test_opaque(self):
        x=z3.Int("x");f=z3.Function("f",z3.IntSort(),z3.IntSort())
        a=3*f(x)+5*f(x)-2*f(x)>=0
        stats=collections.Counter();b=transform(a,stats)
        self.assertGreater(stats["certified_reductions"],0)
        self.assertLess(nodes(b),nodes(a));self.equivalent(a,b)
    def test_nested_binders(self):
        x,y=z3.Ints("x y");f=z3.Function("f",z3.IntSort(),z3.IntSort())
        a=z3.ForAll([x],z3.Exists([y],3*f(x)+5*f(x)-2*f(x)+y-y>=0))
        stats=collections.Counter();b=transform(a,stats)
        self.assertGreaterEqual(stats["visited_quantifiers"],2)
        self.assertGreater(stats["certified_reductions"],0)
        self.assertLess(nodes(b),nodes(a));self.equivalent(a,b)
    def test_trigger(self):
        x=z3.Int("x");f=z3.Function("f",z3.IntSort(),z3.IntSort())
        a=z3.ForAll([x],f(x)+f(x)>=0,patterns=[f(x)])
        stats=collections.Counter();b=transform(a,stats)
        self.assertTrue(a.eq(b));self.assertEqual(stats["skipped_quantifiers"],1)
    def test_nonlinear_and_distinct_atoms(self):
        x,y=z3.Ints("x y")
        a=x*y+y*x-x*y>=0
        b=transform(a,collections.Counter());self.equivalent(a,b)
        f=z3.Function("f",z3.IntSort(),z3.IntSort())
        a=f(x)-f(y)>=0
        self.equivalent(a,transform(a,collections.Counter()))
