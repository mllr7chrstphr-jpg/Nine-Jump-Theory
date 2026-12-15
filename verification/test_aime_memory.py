import unittest
from aime_memory import prove_copy,verify_copy
V=["off","filled","step","total","capacity"]
P=[[">=","off",0],[">","step",0],[">=","filled","step"],
   [">=",["-","total","filled"],"step"],
   [">=","capacity",["+","off","total"]]]
SRC="off"
DST=["+","off","filled"]
class MemoryTests(unittest.TestCase):
    def test_decoder_copy(self):
        c=prove_copy(V,P,SRC,DST,"step","capacity")
        self.assertIsNotNone(c)
        self.assertEqual(len(c),7)
        self.assertTrue(verify_copy(V,P,SRC,DST,"step","capacity",c))
        self.assertFalse(verify_copy(V,P,SRC,DST,"step","capacity",c[:-1]))
        self.assertFalse(verify_copy(V,P,SRC,SRC,"step","capacity",c))
    def test_overlap_and_overrun(self):
        self.assertIsNone(prove_copy(V,P,SRC,SRC,"step","capacity"))
        self.assertIsNone(prove_copy(V,P,SRC,DST,["+","total",1],"capacity"))
        self.assertIsNone(prove_copy(V,P[1:],SRC,DST,"step","capacity"))
    def test_concrete_region(self):
        c=prove_copy([],[],0,4,4,8)
        self.assertTrue(verify_copy([],[],0,4,4,8,c))
        self.assertIsNone(prove_copy([],[],0,3,4,8))
        self.assertIsNone(prove_copy([],[],0,4,5,8))
if __name__=="__main__":unittest.main()
