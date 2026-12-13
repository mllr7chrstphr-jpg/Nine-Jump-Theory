# Nine-Jump Arithmetic Engine — experimental research branch

Classroom investigation by Christopher Miller-Gonzalez, inspired by an anonymous sixth-grade student. AI-assisted prototype and proof development. Not a novelty or speed claim.

For integers B >= 2 and N >= 0, write N = Bq + r, 0 <= r < B. With F_B(N) = q+r and D=B-1, we have N=Dq+F_B(N). Quotient reconstruction and remainder preservation follow by Euclidean division. For N=Dn, q=n-ceil(n/B), so F_B(Dn)=D ceil(n/B). Iterating gives F_B^k(Dn)=D ceil(n/B^k), by the nested ceiling identity. For positive n, the least k reaching D is the least k with n <= B^k. For arbitrary N >= B, q >= 1 and D >= 1, hence F_B(N)<N, ensuring termination.

The original decimal formalization was verified at commit d5ee21511799668fb32fb97b35316f6b596f846b. Generalized.lean is a separate proof draft, with compiler verification pending at initial publication. Python tests are not formal proof.

Run: python engine/test_bench.py

Initial local results: 114,400 base/input pairs passed (104 bases, 1,100 inputs each), including eight nested levels per pair. On CPython 3.13.5 x86_64, built-in divmod outperformed iterative folding in all nine benchmark combinations (32, 256, 4096 bits and bases 10, 256, 65536). This does not establish performance on embedded hardware. Binary folding is related to established Mersenne reduction; no priority claim. Reliability percentages 1-1/B share the near-base structure but are not a new reliability theorem.
