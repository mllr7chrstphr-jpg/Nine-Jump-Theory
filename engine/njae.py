"""Experimental near-base arithmetic, nonnegative integers only."""
def validate(n, b):
    if type(n) is not int or type(b) is not int or n < 0 or b < 2:
        raise ValueError('Require integer n >= 0 and base >= 2')

def fold(n,b):
    validate(n,b)
    q,r=divmod(n,b)
    return q+r

def ceildiv(n,b):
    return (n+b-1)//b

def nested(n,b,k):
    validate(n,b)
    if type(k) is not int or k<0: raise ValueError('Require k >= 0')
    return (b-1)*ceildiv(n,b**k)

def depth(n,b):
    validate(n,b)
    if n==0: raise ValueError('Zero never reaches positive b-1')
    k=0
    while n>1:
        n=ceildiv(n,b); k+=1
    return k

def divide(n,b):
    validate(n,b)
    total=0
    while n>=b:
        q,r=divmod(n,b)
        total+=q; n=q+r
    q,r=divmod(n,b-1)
    return total+q,r

def divide_binary(n,k):
    if type(k) is not int or k<1: raise ValueError('Require k >= 1')
    b=1<<k; validate(n,b)
    mask=b-1; total=0
    while n>=b:
        q=n>>k; n=q+(n&mask); total+=q
    q,r=divmod(n,mask)
    return total+q,r
