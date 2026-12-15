"""Mathematical same-allocation byte-region model, not a C pointer model.
All expressions denote exact integers. Caller must establish allocation,
lifetime, initialization, permission, and machine representability separately.
Only source-before-destination nonoverlap is supported in this prototype.
"""
from aime_ir import certify,verify,compile_problem

def goals(src,dst,length,capacity):
    se=["+",src,length]
    de=["+",dst,length]
    return [[">=",length,0],[">=",src,0],[">=",dst,se],
            [">=",capacity,de],[">=",dst,src],[">=",dst,0],[">=",capacity,se]]

def prove_copy(variables,premises,src,dst,length,capacity):
    gs=goals(src,dst,length,capacity)
    known=list(premises)
    out=[]
    for g in gs:
        c=certify(variables,known,g)
        if c is None:return None
        if not verify(variables,known,g,c):raise RuntimeError("invalid certificate")
        out.append(c)
        known.append(g)
    return out

def verify_copy(variables,premises,src,dst,length,capacity,certificates):
    try:
        gs=goals(src,dst,length,capacity)
        if type(certificates) is not list or len(certificates)!=len(gs):return False
        known=list(premises)
        for g,c in zip(gs,certificates):
            if not verify(variables,known,g,c):return False
            known.append(g)
        return True
    except (ValueError,TypeError,RecursionError):return False
