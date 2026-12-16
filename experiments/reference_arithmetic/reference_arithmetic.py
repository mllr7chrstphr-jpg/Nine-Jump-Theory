"""Exact experimental reference-point arithmetic; not an a27 replacement."""

def reference(x):
    if x <= 0:
        return 0, x
    k = x.bit_length()-1
    lo = 1 << k
    hi = lo << 1
    b = lo if x-lo <= hi-x else hi
    return b.bit_length()-1, x-b

def multiply(a,b):
    if a < 0 or b < 0:
        raise ValueError('nonnegative operands required')
    if not a or not b:
        return 0
    k,u = reference(a)
    j,v = reference(b)
    if max(abs(u).bit_length(),abs(v).bit_length()) > min(k,j)//4:
        return a*b
    return (1 << (k+j)) + (v << k) + (u << j) + u*v
