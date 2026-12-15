"""Integer abstraction of core63.c/copy62.h, not a C or memory proof."""
import unittest
from aime_vc import generate,prove_program,verify_program

V=["filled","total","step"]
INV=[[">","filled",0],[">=","total","filled"]]
GUARD=[">","total","filled"]
REMAIN=["-","total","filled"]
BODY=[
    ["if",[">",REMAIN,"filled"],
      [["assign","step","filled"]],
      [["assign","step",REMAIN]]],
    ["assert",[">","step",0]],
    ["assert",[">=","filled","step"]],
    ["assert",[">=",REMAIN,"step"]],
    ["assign","filled",["+","filled","step"]]
]
LOOP=["while",GUARD,INV,REMAIN,BODY]
POST=[[">=","filled","total"],[">=","total","filled"]]

class DecoderModelTests(unittest.TestCase):
    def test_copy_arithmetic(self):
        certs=prove_program(V,INV,[LOOP],POST)
        self.assertEqual(len(certs),17)
        self.assertTrue(all(c is not None for c in certs))
        self.assertTrue(verify_program(V,INV,[LOOP],POST,certs))
        print(f"decoder_copy_model_obligations={len(certs)} certified={sum(c is not None for c in certs)}")
    def test_wrong_copy_step(self):
        bad=LOOP[:4]+[[["assign","step",["+","filled",1]],*BODY[1:]]]
        certs=prove_program(V,INV,[bad],POST)
        self.assertFalse(verify_program(V,INV,[bad],POST,certs))
    def test_no_progress(self):
        bad=LOOP[:4]+[[["assign","step",0],*BODY[1:]]]
        certs=prove_program(V,INV,[bad],POST)
        self.assertFalse(verify_program(V,INV,[bad],POST,certs))
if __name__=="__main__":unittest.main()
