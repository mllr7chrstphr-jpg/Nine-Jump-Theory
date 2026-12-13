# Weighted positional folding — research extension

Christopher Miller-Gonzalez; AI-assisted derivation, prototype and Lean draft. No claim of historical priority.

For N>=0 and 1<=D<B, define c=B-D, q=floor(N/B), s=N mod B, F(N)=cq+s. Then N=Dq+F(N). Consequently Q_D(N)=q+Q_D(F(N)) and R_D(N)=R_D(F(N)). For N>=B, q>=1 and F(N)=N-Dq<N, so stopping at N<B yields an exact quotient and remainder after adding the terminal quotient.

If N=Dn+r, 0<=r<D, then q=n-ceil((cn-r)/B), since N=Bn-(cn-r). Thus F(N)=D ceil((cn-r)/B)+r. The exact quotient update is T(n)=ceil((cn-r)/B). Iteration preserves r, but for c>1 repeated ceilings cannot generally be collapsed: B=3,D=1,c=2,n=2,r=0 gives T(T(2))=2 versus ceil(8/9)=1. A terminal value can be >=D; the terminal quotient must still be added.

Depth bound: put alpha=c/B. Since F(N)=alpha*N+(1-alpha)*s and s<=B-1, F^k(N)<=B-1+alpha^k*(N-(B-1)) by induction. For N>=B, any k with alpha^k*(N-B+1)<1 guarantees F^k(N)<B. This is an upper bound, not an exact depth. The Python implementation computes a sufficient bound with integer arithmetic.

Choosing B=D+1 recovers weight one for every positive D. Choosing B as a power of two permits bit extraction, but a large c/B can make the algorithm slow. These are established quotient-remainder and radix-arithmetic principles; the organized framework is motivated by the original classroom discovery.

Run python engine/test_weighted.py. Local CPython 3.13.5 x86_64 results: 55,020 input/base/divisor combinations, 440,160 quotient-map comparisons, no failures. Median milliseconds per 1,000 random 64-bit inputs over three runs:
B,D,builtin,weighted
10,7,0.094,4.362
10,9,0.073,2.505
16,15,0.068,2.423
256,251,0.070,1.681
256,7,0.073,157.953

Weighted.lean contains proof drafts for decomposition, quotient, remainder, termination, recursive quotient correctness and iterated remainder preservation. Compiler status must be checked separately. The quotient-map and depth-bound formulas have algebraic derivations and numerical tests but are not yet formalized here.
