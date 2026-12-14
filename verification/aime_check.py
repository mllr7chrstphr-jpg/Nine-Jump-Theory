"""Minimal integer affine certificate checker. No SMT or prover imports.
A vector [c,a1,...,an] means c + sum(ai*xi) >= 0.
A certificate is a nonnegative integer combination of premises plus a
nonnegative constant. Acceptance establishes the requested inequality
for every integer assignment satisfying the premises.
"""
MAX_DIM=64
MAX_PREMISES=256
MAX_BITS=4096

def integer(x):
    return type(x) is int and x.bit_length()<=MAX_BITS

def check(premises,goal,weights,slack):
    if not isinstance(goal,list) or not 1<=len(goal)<=MAX_DIM+1:
        return False
    if not all(integer(x) for x in goal):
        return False
    if not isinstance(premises,list) or len(premises)>MAX_PREMISES:
        return False
    if not isinstance(weights,list) or len(weights)!=len(premises):
        return False
    if not integer(slack) or slack<0:
        return False
    acc=[slack]+[0]*(len(goal)-1)
    for row,w in zip(premises,weights):
        if not isinstance(row,list) or len(row)!=len(goal):
            return False
        if not all(integer(x) for x in row) or not integer(w) or w<0:
            return False
        for j,x in enumerate(row):
            acc[j]+=w*x
    return acc==goal
