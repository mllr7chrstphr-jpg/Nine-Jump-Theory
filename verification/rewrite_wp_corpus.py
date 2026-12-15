"""Diagnostic real-corpus compatibility audit, not a whole-formula proof.
Extract only integer affine subexpressions from Z3's parsed assertions;
do not change the actual solver input or claim native obligations discharged.
"""
import argparse
import collections
import json
import pathlib
import time
import z3
from aime_rewrite import rewrite,verify_rewrite

def convert(e,names,depth=0,opaque=False):
    if depth>32 or not z3.is_int(e):raise ValueError("unsupported")
    if z3.is_int_value(e):return e.as_long()
    if z3.is_const(e) and e.decl().kind()==z3.Z3_OP_UNINTERPRETED:
        key=e.get_id()
        if key not in names:
            if len(names)>=64:raise ValueError("variable limit")
            names[key]="v"+str(len(names))
        return names[key]
    if not z3.is_app(e):raise ValueError("unsupported")
    kind=e.decl().kind()
    if kind not in (z3.Z3_OP_ADD,z3.Z3_OP_SUB,z3.Z3_OP_MUL,z3.Z3_OP_UMINUS):
        if not opaque:raise ValueError("unsupported")
        key=e.get_id()
        if key not in names:
            if len(names)>=64:raise ValueError("variable limit")
            names[key]="v"+str(len(names))
        return names[key]
    args=e.children()
    if kind==z3.Z3_OP_UMINUS and len(args)==1:return ["*", -1,convert(args[0],names,depth+1,opaque)]
    if len(args)>2 and kind in (z3.Z3_OP_ADD,z3.Z3_OP_MUL):
        terms=[convert(x,names,depth+1,opaque) for x in args]
        op="+" if kind==z3.Z3_OP_ADD else "*"
        if op=="*" and sum(type(t) is not int for t in terms)>1:raise ValueError("nonlinear")
        if op=="*":
            import math
            c=math.prod(t for t in terms if type(t) is int)
            other=[t for t in terms if type(t) is not int]
            return ["*",c,other[0]] if other else c
        while len(terms)>1:
            terms=[["+",terms[i],terms[i+1]] if i+1<len(terms) else terms[i] for i in range(0,len(terms),2)]
        return terms[0]
    if len(args)!=2:raise ValueError("arity")
    a,b=(convert(x,names,depth+1,opaque) for x in args)
    if kind==z3.Z3_OP_MUL and type(a) is not int and type(b) is not int:raise ValueError("nonlinear")
    return [{z3.Z3_OP_ADD:"+",z3.Z3_OP_SUB:"-",z3.Z3_OP_MUL:"*"}[kind],a,b]

def size(e):
    return 1+size(e[1])+size(e[2]) if type(e) is list else 1

def audit(p,opaque=False):
    assertions=z3.parse_smt2_file(str(p))
    stack=list(assertions);seen=set();stats=collections.Counter()
    start=time.perf_counter()
    while stack:
        e=stack.pop()
        if e.get_id() in seen:continue
        seen.add(e.get_id())
        if z3.is_app(e):stack.extend(e.children())
        # Do not enter quantifiers: bound-variable scopes are not modeled.
        if not z3.is_app(e) or e.num_args()==0 or not z3.is_int(e):continue
        stats["integer_candidates"]+=1
        names={}
        try:ast=convert(e,names,opaque=opaque)
        except (ValueError,RecursionError) as exc:
            stats["unsupported"]+=1;stats["reject_"+str(exc)]+=1;continue
        if type(ast) is not list:
            stats["opaque_or_atomic"]+=1;continue
        v=list(names.values());r=rewrite(ast,v)
        if r is None:
            stats["unsupported"]+=1;continue
        assert verify_rewrite(ast,r["expression"],v,r["certificate"])
        stats["certified"]+=1
        before,after=size(ast),size(r["expression"])
        stats["nodes_before"]+=before;stats["nodes_after"]+=after
        if after<before:stats["smaller"]+=1
    return {**stats,"seconds":time.perf_counter()-start}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("directory",type=pathlib.Path)
    ap.add_argument("--output",type=pathlib.Path,default=pathlib.Path("rewrite-corpus.json"))
    args=ap.parse_args()
    paths=sorted(args.directory.glob("task-*.smt2"));assert len(paths)==88
    report={}
    for mode in ("strict","opaque"):
        results={};total=collections.Counter()
        for p in paths:
            try:r=audit(p,opaque=mode=="opaque")
            except z3.Z3Exception as e:r={"parse_error":str(e)[:300]}
            results[p.name]=r
            total.update({k:v for k,v in r.items() if type(v) is int})
        summary={"mode":mode,"tasks":len(paths),"parsed":sum("parse_error" not in r for r in results.values()),**total}
        print(json.dumps(summary),flush=True)
        report[mode]={"summary":summary,"tasks":results}
    args.output.write_text(json.dumps(report,indent=2))
if __name__=="__main__":main()
