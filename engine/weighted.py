"""Experimental weighted folding for arbitrary positive divisors."""
def validate(N,B,D):
    if any(type(x) is not int for x in (N,B,D)) or N<0 or not 1<=D<B:
        raise ValueError('Require N >= 0 and 1 <= D < B')

def fold(N,B,D):
    validate(N,B,D)
    q,r=divmod(N,B)
    return (B-D)*q+r

def divide(N,B,D):
    validate(N,B,D)
    total=0
    while N>=B:
        q,r=divmod(N,B); total+=q; N=(B-D)*q+r
    q,r=divmod(N,D)
    return total+q,r

def quotient_step(n,r,B,D):
    validate(n,B,D)
    if type(r) is not int or not 0<=r<D: raise ValueError('Invalid remainder')
    return ((B-D)*n-r+B-1)//B

def depth_bound(N,B,D):
    """Integer-only upper bound, not necessarily exact. O(bound) calculation."""
    validate(N,B,D)
    x=max(0,N-B+1); numerator=x; denominator=1; k=0
    while numerator>=denominator:
        numerator*=B-D; denominator*=B; k+=1
    return k

def actual_depth(N,B,D):
    validate(N,B,D); k=0
    while N>=B:
        N=fold(N,B,D); k+=1
    return k
