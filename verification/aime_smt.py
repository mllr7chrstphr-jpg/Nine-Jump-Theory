"""Restricted SMT-LIB adapter. Returns a certificate, never a solver verdict
for unsupported input. Only plain integer declarations, affine expressions,
conjunctive asserted premises and one final negated goal are accepted.
"""
import re
from aime_ir import certify, verify

RESERVED={"assert","not","and","Int","Bool","true","false","let","forall","exists","check-sat","declare-const","set-logic","QF_LIA","mod","div","ite","as","par","match","_","!","NUMERAL","DECIMAL","STRING","BINARY","HEXADECIMAL","lambda","Real","Array","String","BitVec","to_int","to_real","is_int"}

def parse(source):
    if type(source) is not str or len(source)>1000000:raise ValueError("input limit")
    tokens=[];pos=0
    # Consume whole lexical atoms; never split invalid adjacent tokens.
    pat=re.compile(r";[^\n]*|[()]|[^\s();]+")
    atom=re.compile(r"(?:check-sat|declare-const|set-logic|[A-Za-z_][A-Za-z_0-9]*|0|[1-9][0-9]*|>=|<=|[+*<>-])")
    while pos<len(source):
        if source[pos].isspace():pos+=1;continue
        m=pat.match(source,pos)
        if not m:raise ValueError("unsupported token")
        t=m.group();pos=m.end()
        if not t.startswith(";"):
            if t not in ("(",")") and not atom.fullmatch(t):raise ValueError("invalid lexical atom")
            tokens.append(t)
    stack=[];forms=[]
    for t in tokens:
        if t=="(":
            if len(stack)>=64:raise ValueError("depth")
            stack.append([])
        elif t==")":
            if not stack:raise ValueError("unbalanced")
            v=stack.pop()
            (stack[-1] if stack else forms).append(v)
        else:
            if not stack:raise ValueError("top-level atom")
            stack[-1].append(t)
    if stack:raise ValueError("unbalanced")
    return forms

def expression(x,variables):
    if isinstance(x,str):
        if x in variables:return x
        if x.isascii() and x.isdecimal() and (x=="0" or not x.startswith("0")) and len(x)<=1200:return int(x)
        raise ValueError("unknown atom")
    if not isinstance(x,list) or not x:raise ValueError("expression")
    op=x[0]
    if op=="-" and len(x)==2:
        return ["-",0,expression(x[1],variables)]
    if op in ("+","-","*") and len(x)==3:
        a,b=expression(x[1],variables),expression(x[2],variables)
        if op=="*":
            # Recognize negative integer literals without changing symbolic semantics.
            if isinstance(a,list) and len(a)==3 and a[:2]==["-",0] and type(a[2]) is int:a=-a[2]
            if isinstance(b,list) and len(b)==3 and b[:2]==["-",0] and type(b[2]) is int:b=-b[2]
        return [op,a,b]
    raise ValueError("unsupported expression")

def relation(x,variables):
    if not isinstance(x,list) or len(x)!=3 or x[0] not in (">=",">","<=","<"):
        raise ValueError("unsupported relation")
    op,a,b=x
    if op in ("<=","<"):a,b=b,a;op=">=" if op=="<=" else ">"
    return [op,expression(a,variables),expression(b,variables)]

def problem(source):
    forms=parse(source)
    if len(forms)<3 or forms[0]!=["set-logic","QF_LIA"] or forms[-1]!=["check-sat"]:
        raise ValueError("unsupported command sequence")
    variables=[];assertions=[]
    for f in forms[1:-1]:
        if len(f)==3 and f[0]=="declare-const" and f[2]=="Int" and not assertions:
            v=f[1]
            if type(v) is not str or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*",v) or v in RESERVED or v in variables:raise ValueError("invalid variable")
            variables.append(v)
        elif len(f)==2 and f[0]=="assert":assertions.append(f[1])
        else:raise ValueError("unsupported command")
    if not assertions:raise ValueError("missing goal")
    last=assertions.pop()
    if not isinstance(last,list) or len(last)!=2 or last[0]!="not":raise ValueError("missing negated goal")
    premises=[]
    for a in assertions:
        if isinstance(a,list) and a and a[0]=="and":
            if len(a)<3:raise ValueError("invalid and")
            premises.extend(relation(p,variables) for p in a[1:])
        else:premises.append(relation(a,variables))
    return variables,premises,relation(last[1],variables)

def prove_smt(source):
    try:v,p,g=problem(source)
    except (ValueError,TypeError,RecursionError):return None
    return certify(v,p,g)

def verify_smt(source,certificate):
    try:v,p,g=problem(source)
    except (ValueError,TypeError,RecursionError):return False
    return verify(v,p,g,certificate)
