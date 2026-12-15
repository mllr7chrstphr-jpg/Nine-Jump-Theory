"""Experimental variant only. Original core63 and original WP files remain intact."""
from pathlib import Path
import hashlib
import shutil

base=Path(__file__).resolve().parent
original=base/"core63.c"
assert hashlib.sha256(original.read_bytes()).hexdigest()=="badd51a21259fe53f692fab9f28351440f0c1f1670c5b0f29d41280468e1a072"
old="return (uint32_t)p[0] | ((uint32_t)p[1]<<8) | ((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24);"
new="return (uint32_t)p[0] + 256u*(uint32_t)p[1] + 65536u*(uint32_t)p[2] + 16777216u*(uint32_t)p[3];"
out=base/"wp74-arithmetic"
out.mkdir(exist_ok=True)
for name in ("core63.h","copy62.h","token62.h"):
    shutil.copyfile(base/"wp74"/name,out/name)
source=(base/"wp74"/"core63.c").read_text()
assert source.count(old)==1
# Retain all existing ACSL contracts and assertions, including the original
# bitwise identities. They are useful comparison goals, not assumptions.
(out/"core63.c").write_text(source.replace(old,new))
assert original.read_text().count(old)==1
a=original.read_text()
(out/"core63-unannotated.c").write_text(a.replace(old,new))
assert (out/"core63-unannotated.c").read_text().replace(new,old)==a

words=[f"((_ zero_extend 24) b{i})" for i in range(4)]
shift=[words[0]]+[f"(bvshl {words[i]} (_ bv{8*i} 32))" for i in range(1,4)]
mul=[words[0]]+[f"(bvmul {words[i]} (_ bv{256**i} 32))" for i in range(1,4)]
def fold(op,terms):
    x=terms[0]
    for t in terms[1:]:x=f"({op} {x} {t})"
    return x
s="(set-logic QF_BV)\n"+"".join(f"(declare-const b{i} (_ BitVec 8))\n" for i in range(4))
s+=f"(assert (not (= {fold('bvor',shift)} {fold('bvadd',mul)})))\n(check-sat)\n"
(out/"header-equivalence.smt2").write_text(s)
print("Generated isolated one-expression variant; retained all original ACSL annotations.")
