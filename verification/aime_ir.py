"""Restricted integer expression IR; unsupported syntax fails closed.
Expressions: integer literals, variable names, ["+",a,b], ["-",a,b],
["*",constant,expression]. Relations: [">=",a,b] or [">",a,b].
No overflow, casts, arrays, or machine arithmetic semantics are implied.
"""
from aime_prover import prove
from aime_check import check

def lower(expr, variables, depth=0):
    if depth>64: raise ValueError("expression depth")
    n=len(variables)+1
    if type(expr) is int and expr.bit_length()<=4096:
        return [expr]+[0]*(n-1)
    if type(expr) is str and expr in variables:
        row=[0]*n;row[variables.index(expr)+1]=1;return row
    if not isinstance(expr,list) or len(expr)!=3:
        raise ValueError("unsupported expression")
    op,a,b=expr
    if op in ("+","-"):
        x,y=lower(a,variables,depth+1),lower(b,variables,depth+1)
        return [u+v if op=="+" else u-v for u,v in zip(x,y)]
    if op=="*":
        if type(a) is not int and type(b) is int:a,b=b,a
        if type(a) is not int or a.bit_length()>4096:
            raise ValueError("nonlinear product")
        return [a*v for v in lower(b,variables,depth+1)]
    raise ValueError("unsupported operator")

def relation(expr,variables):
    if not isinstance(expr,list) or len(expr)!=3 or expr[0] not in (">=",">"):
        raise ValueError("unsupported relation")
    a,b=lower(expr[1],variables),lower(expr[2],variables)
    row=[x-y for x,y in zip(a,b)]
    if expr[0]==">":row[0]-=1
    return row

def compile_problem(variables,premises,goal):
    if not isinstance(variables,list) or len(variables)>64 or any(type(v) is not str or not v for v in variables) or len(set(variables))!=len(variables):
        raise ValueError("invalid variables")
    if not isinstance(premises,list) or len(premises)>64:
        raise ValueError("invalid premises")
    p=[relation(x,variables) for x in premises];g=relation(goal,variables)
    if any(v.bit_length()>4096 for row in p+[g] for v in row):
        raise ValueError("coefficient limit")
    return p,g

def certify(variables,premises,goal):
    try:p,g=compile_problem(variables,premises,goal)
    except (ValueError,TypeError):return None
    c=prove(p,g)
    if c is None:return None
    if not check(p,g,**c):raise RuntimeError("invalid generated certificate")
    return c

def verify(variables,premises,goal,certificate):
    try:p,g=compile_problem(variables,premises,goal)
    except (ValueError,TypeError):return False
    if type(certificate) is not dict or set(certificate)!={"weights","slack"}:return False
    return check(p,g,**certificate)
