"""Incomplete affine certificate generator.
Search only individual rows and pairs, with exact integer weights.
Failure means unsupported, not that the goal is false.
"""
from aime_check import check

def prove(premises,goal,max_weight=8,direct=True):
    if type(max_weight) is not int or not 1<=max_weight<=32:
        return None
    if not isinstance(premises,list) or len(premises)>64 or not isinstance(goal,list) or not 1<=len(goal)<=65:
        return None
    if any(type(v) is not int or v.bit_length()>4096 for v in goal):
        return None
    if any(not isinstance(p,list) or len(p)!=len(goal) or any(type(v) is not int or v.bit_length()>4096 for v in p) for p in premises):
        return None
    def candidate(terms):
        w=[0]*len(premises)
        for i,k in terms: w[i]=k
        for j in range(1,len(goal)):
            if sum(premises[i][j]*k for i,k in terms)!=goal[j]:
                return None
        slack=goal[0]-sum(premises[i][0]*k for i,k in terms)
        if slack>=0 and check(premises,goal,w,slack):
            return {"weights":w,"slack":slack}
        return None
    c=candidate([])
    if c is not None:return c
    for i in range(len(premises)):
        pivot=next((j for j in range(1,len(goal)) if premises[i][j]),None)
        if direct and pivot is not None:
            a,rem=divmod(goal[pivot],premises[i][pivot])
            choices=[a] if rem==0 and 1<=a<=max_weight else []
        else:
            choices=range(1,max_weight+1)
        for a in choices:
            c=candidate([(i,a)])
            if c is not None:return c
    for i in range(len(premises)):
        for j in range(i+1,len(premises)):
            # Independent rows: solve two coordinates by exact Cramer's rule.
            pair=None
            if direct:
                u,v=premises[i],premises[j]
                pivot=next((k for k in range(1,len(goal)) if u[k] or v[k]),None)
                if pivot is not None:
                    pair=next(((pivot,k,u[pivot]*v[k]-u[k]*v[pivot])
                        for k in range(1,len(goal)) if u[pivot]*v[k]!=u[k]*v[pivot]),None)
            if pair is not None:
                h,k,det=pair
                a,ra=divmod(goal[h]*v[k]-goal[k]*v[h],det)
                b,rb=divmod(u[h]*goal[k]-u[k]*goal[h],det)
                if ra==0 and rb==0 and 1<=a<=max_weight and 1<=b<=max_weight:
                    c=candidate([(i,a),(j,b)])
                    if c is not None:return c
                continue
            # Dependent rows retain the original complete bounded search.
            for a in range(1,max_weight+1):
                for b in range(1,max_weight+1):
                    c=candidate([(i,a),(j,b)])
                    if c is not None:return c
    return None
