"""Exact affine rewrite certificates over mathematical integers.
No machine overflow, nonlinear arithmetic, or general SMT equivalence claim.
"""
from aime_ir import lower

def coefficients(expr,variables):
    if type(variables) is not list or len(variables)>64 or any(type(v) is not str or not v for v in variables) or len(set(variables))!=len(variables):
        raise ValueError("invalid variables")
    row=lower(expr,variables)
    if any(v.bit_length()>4096 for v in row):raise ValueError("coefficient limit")
    return row

def normalize(expr,variables):
    row=coefficients(expr,variables)
    terms=[row[0]] if row[0] else []
    for v,c in zip(variables,row[1:]):
        if c:terms.append(v if c==1 else ["*",c,v])
    if not terms:return 0
    # Balanced tree keeps depth logarithmic.
    while len(terms)>1:
        terms=[["+",terms[i],terms[i+1]] if i+1<len(terms) else terms[i] for i in range(0,len(terms),2)]
    return terms[0]

def verify_rewrite(original,reduced,variables,certificate):
    try:
        if type(certificate) is not list or any(type(c) is not int for c in certificate):return False
        return coefficients(original,variables)==certificate==coefficients(reduced,variables)
    except (ValueError,TypeError,RecursionError):return False

def rewrite(expr,variables):
    try:
        row=coefficients(expr,variables)
        reduced=normalize(expr,variables)
    except (ValueError,TypeError,RecursionError):return None
    if not verify_rewrite(expr,reduced,variables,row):raise RuntimeError("rewrite certificate failed")
    return {"expression":reduced,"certificate":row}
