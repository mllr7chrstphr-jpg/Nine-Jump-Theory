import unittest
from aime_smt import prove_smt, verify_smt

BASE="""(set-logic QF_LIA)
(declare-const f Int)
(declare-const s Int)
(declare-const T Int)
(assert (>= f s))
(assert (>= (- T f) s))
(assert (not (>= T (* 2 s))))
(check-sat)"""

class SMTTests(unittest.TestCase):
    def test_certificate(self):
        c=prove_smt(BASE)
        self.assertIsNotNone(c)
        self.assertTrue(verify_smt(BASE,c))
        self.assertFalse(verify_smt(BASE,{"weights":[1,0],"slack":0}))
        self.assertFalse(verify_smt(BASE.replace("(* 2 s)","(* 3 s)"),c))
    def test_strict(self):
        s="(set-logic QF_LIA)(declare-const x Int)(assert (> x 0))(assert (not (>= x 1)))(check-sat)"
        self.assertIsNotNone(prove_smt(s))
    def test_reject(self):
        for s in [BASE.replace("QF_LIA","QF_BV"),BASE.replace("(* 2 s)","(* f s)"),
                  BASE.replace("(check-sat)","(push 1)(check-sat)"),
                  BASE.replace("(not (>= T (* 2 s)))","(>= T (* 2 s))"),
                  BASE.replace("T Int","T Real"),BASE+"(check-sat)",BASE+"@",
                  BASE.replace("(declare-const s Int)","(declare-const f Int)"),
                  BASE.replace("(* 2 s)","(* 02 s)")]:
            self.assertIsNone(prove_smt(s),s)
if __name__=="__main__":unittest.main()
