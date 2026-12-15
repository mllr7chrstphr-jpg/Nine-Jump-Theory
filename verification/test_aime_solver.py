import json
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from aime_solver import validate
from aime_smt import prove_smt

CLI=Path(__file__).with_name("aime_solver.py")
BASE="""(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (not (>= (+ (* 3 x) (* 7 y)) 0)))
(check-sat)
"""

class SolverTests(unittest.TestCase):
    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/"p.smt2"; c=Path(d)/"proof.json"
            f.write_text(BASE)
            def run(*args):
                return subprocess.run([sys.executable,str(CLI),str(f),*map(str,args)],capture_output=True,text=True,timeout=10)
            p=run("--certificate",c)
            self.assertEqual((p.returncode,p.stdout.strip()),(0,"unsat"),p.stderr)
            self.assertEqual(run("--verify",c).stdout.strip(),"valid")
            envelope=json.loads(c.read_text())
            envelope["certificate"]["weights"][0]+=1
            c.write_text(json.dumps(envelope))
            self.assertEqual(run("--verify",c).returncode,1)
            f.write_text(BASE.replace("(* 3 x)","(* (- 3) x)"))
            self.assertEqual(run().stdout.strip(),"unknown")
            f.write_text(BASE.replace("QF_LIA","QF_BV"))
            self.assertEqual(run().stdout.strip(),"unknown")
    def test_z3_differential(self):
        z3=shutil.which("z3")
        self.assertIsNotNone(z3,"Z3 required in differential CI")
        rng=random.Random(194)
        counts={}
        for i in range(240):
            a,b=rng.randint(1,8),rng.randint(1,8)
            template=BASE.replace("(* 3 x)",f"(* {a} x)").replace("(* 7 y)",f"(* {b} y)")
            if i%3==1:template=template.replace(f"(* {a} x)",f"(* (- {a}) x)")
            if i%3==2:template=template.replace("(* "+str(a)+" x)","(* x y)")
            cert=prove_smt(template)
            result=subprocess.run([z3,"-in","-smt2"],input=template,text=True,capture_output=True,timeout=10)
            verdict=result.stdout.strip()
            # Nonlinear cases deliberately violate QF_LIA: record separately.
            if i%3==2:
                self.assertIsNone(cert)
                counts["unsupported"]=counts.get("unsupported",0)+1
                continue
            self.assertEqual(result.returncode,0,result.stderr+result.stdout)
            expected="sat" if i%3==1 else "unsat"
            self.assertEqual(verdict,expected)
            self.assertEqual(cert is not None,verdict=="unsat")
            counts[expected]=counts.get(expected,0)+1
        print("differential_counts="+json.dumps(counts,sort_keys=True))
if __name__=="__main__":unittest.main()
