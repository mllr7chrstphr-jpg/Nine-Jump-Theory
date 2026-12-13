# Remainder-aware folds and direct prefix reconstruction

Research extension by Christopher Miller-Gonzalez with AI assistance; no priority claim.

Let B>=2, D=B-1, N=D*n+r with 0<=r<D. The Euclidean prefix of N in base B is q=floor(N/B)=n-ceil((n-r)/B). From N=D*q+F_B(N), the next fold is D*ceil((n-r)/B)+r. The new quotient is nonnegative because n-r> -B. The remainder remains r.

For any integer x and positive integers a,b, ceil((ceil(x/a)-r)/b)=ceil((x-a*r)/(a*b)): comparison of either side with integer m is equivalent to x<=a*(b*m+r). Induction therefore gives F_B^k(N)=D*ceil((n-r*G_k)/B^k)+r, with G_0=0 and G_{k+1}=G_k+B^k. This predicts folds when quotient and remainder are already known, not an independent division algorithm.

Direct division: write N=sum_i d_i B^i and s=sum_i d_i. Since (B^i-1)/(B-1)=1+B+...+B^(i-1), N=s+D*sum_{j>=1} floor(N/B^j). Thus Q_D(N)=sum_{j>=1} floor(N/B^j)+floor(s/D), R_D(N)=s mod D. The sums are finite. The Python implementation uses one digit extraction pass, accumulating original prefixes and digit sum. It does not call division by D on the full input.

Tests and benchmark: python engine/test_direct.py. See direct-results.txt for actual local results. Builtin division remains faster; these are exploratory timings, not hardware performance claims. The new remainder-aware and direct prefix identities have mathematical derivations and numerical tests, but are not yet Lean-verified. Related to classical digit-sum arithmetic, Mersenne modular reduction and radix arithmetic.
