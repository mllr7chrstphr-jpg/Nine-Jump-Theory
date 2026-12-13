"""Adaptive positional folding research prototype; exact nonnegative integers."""
def divide(N,D,mode='adaptive'):
    if type(N) is not int or type(D) is not int or N<0 or D<1: raise ValueError('Require N>=0 and D>=1')
    if mode not in ('adaptive','near','binary'): raise ValueError('Unknown mode')
    near=D+1; binary=1<<D.bit_length(); total=0; steps=0
    while N>=near:
        B=binary if mode=='binary' or (mode=='adaptive' and binary<=N and 4*(binary-D)<=binary) else near
        if N<B: break
        if B&(B-1)==0:
            q=N>>(B.bit_length()-1); r=N&(B-1)
        else: q,r=divmod(N,B)
        total+=q; N=(B-D)*q+r; steps+=1
    q,r=divmod(N,D)
    return total+q,r,steps

def trace(N,D,bases):
    if type(N) is not int or type(D) is not int or N<0 or D<1: raise ValueError('Require N>=0 and D>=1')
    total=0
    for B in bases:
        if type(B) is not int or B<=D: raise ValueError('Require B>D')
        q,r=divmod(N,B); total+=q; N=(B-D)*q+r
    return total,N
