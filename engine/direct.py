"""Research prototype: arbitrary-base direct fold prediction and digit-prefix division."""
def check(N,B):
    if type(N) is not int or type(B) is not int or N<0 or B<2: raise ValueError('N >= 0, B >= 2 required')

def fold(N,B):
    q,d=divmod(N,B); return q+d

def iterative(N,B):
    check(N,B); total=0
    while N>=B:
        q,d=divmod(N,B); total+=q; N=q+d
    q,r=divmod(N,B-1); return total+q,r

def prefix_division(N,B):
    """Accumulate the prefixes of ORIGINAL N, not of its successive folds."""
    check(N,B); total=0; digit_sum=0
    while N:
        N,d=divmod(N,B); total+=N; digit_sum+=d
    q,r=divmod(digit_sum,B-1); return total+q,r

def direct_fold_from_qr(n,r,B,k):
    check(n,B)
    if type(r) is not int or not 0<=r<B-1 or type(k) is not int or k<0: raise ValueError('Require 0 <= r < B-1 and k >= 0')
    p=B**k; shift=r*((p-1)//(B-1))
    return (B-1)*((n-shift+p-1)//p)+r

def direct_fold(N,B,k):
    check(N,B); n,r=divmod(N,B-1); return direct_fold_from_qr(n,r,B,k)
