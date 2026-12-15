"""Experimental Z3 AST adapter; exact affine certificates, not a proof of Z3.
Quantifier bodies are traversed with de Bruijn indices intact. Quantifiers
with triggers or other explicit metadata are conservatively left unchanged.
No substitution crosses a binder, and no new free symbol is emitted.
"""
import z3
from aime_rewrite import rewrite,verify_rewrite

OPS={z3.Z3_OP_ADD,z3.Z3_OP_SUB,z3.Z3_OP_MUL,z3.Z3_OP_UMINUS}
def shell(e,atoms,depth=0):
    if depth>32 or not z3.is_int(e):raise ValueError("sort/depth")
    if z3.is_int_value(e):return e.as_long()
    def atom():
        for i,a in enumerate(atoms):
            if e.eq(a):return "v"+str(i)
        if len(atoms)>=64:raise ValueError("atom limit")
        atoms.append(e);return "v"+str(len(atoms)-1)
    if not z3.is_app(e) or e.decl().kind() not in OPS:return atom()
    k=e.decl().kind()
    args=[shell(a,atoms,depth+1) for a in e.children()]
    if k==z3.Z3_OP_UMINUS and len(args)==1:return ["*", -1,args[0]]
    if k==z3.Z3_OP_MUL:
        c=1;other=[]
        for a in args:
            if type(a) is int:c*=a
            else:other.append(a)
        if len(other)>1:return atom()
        return ["*",c,other[0]] if other else c
    if k==z3.Z3_OP_ADD and args:
        while len(args)>1:
            args=[["+",args[i],args[i+1]] if i+1<len(args) else args[i] for i in range(0,len(args),2)]
        return args[0]
    if k==z3.Z3_OP_SUB and len(args)==2:return ["-",*args]
    return atom()

def restore(e,atoms,ctx):
    if type(e) is int:return z3.IntVal(e,ctx)
    if type(e) is str:return atoms[int(e[1:])]
    op,a,b=e;a,b=restore(a,atoms,ctx),restore(b,atoms,ctx)
    return a+b if op=="+" else a-b if op=="-" else a*b

def nodes(e,limit=100000):
    stack=[e];n=0
    while stack:
        x=stack.pop();n+=1
        if n>limit:return n
        if z3.is_quantifier(x):stack.append(x.body())
        elif z3.is_app(x):stack.extend(x.children())
    return n

def reduce_term(e):
    if not z3.is_app(e) or not z3.is_int(e) or e.decl().kind() not in OPS:return e
    atoms=[]
    try:
        a=shell(e,atoms);v=["v"+str(i) for i in range(len(atoms))]
        r=rewrite(a,v)
        if r is None or not verify_rewrite(a,r["expression"],v,r["certificate"]):return e
        b=restore(r["expression"],atoms,e.ctx)
        return b if nodes(b)<nodes(e) else e
    except (ValueError,TypeError,RecursionError,z3.Z3Exception):return e

def transform(expr,stats,depth=0):
    if depth>64:return expr
    if z3.is_quantifier(expr):
        # Rebuild only ordinary forall/exists without patterns, using
        # fresh constants to open and close the existing binder safely.
        if expr.is_lambda() or expr.num_patterns() or expr.num_no_patterns() or expr.weight()!=1 or str(expr.qid()) not in ("","<null>") or str(expr.skolem_id()) not in ("","<null>"):
            stats["skipped_quantifiers"]+=1;return expr
        fresh=[z3.FreshConst(expr.var_sort(i)) for i in range(expr.num_vars())]
        body=z3.substitute_vars(expr.body(),*reversed(fresh))
        new=transform(body,stats,depth+1)
        stats["visited_quantifiers"]+=1
        if new.eq(body):return expr
        return z3.ForAll(fresh,new) if expr.is_forall() else z3.Exists(fresh,new)
    if not z3.is_app(expr) or not expr.num_args():return expr
    args=[transform(x,stats,depth+1) for x in expr.children()]
    try:
        rebuilt=expr if all(a.eq(b) for a,b in zip(args,expr.children())) else expr.decl()(*args)
    except z3.Z3Exception:return expr
    reduced=reduce_term(rebuilt)
    if not reduced.eq(rebuilt):stats["certified_reductions"]+=1
    return reduced
