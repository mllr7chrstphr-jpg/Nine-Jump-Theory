# Generalized Positional Folding — research summary

Christopher Miller-Gonzalez; substantial AI assistance in derivation, coding, testing and proof development. Motivated by an anonymous sixth-grade student's classroom observation. No historical priority claim.

## Results

- Decimal Nine-Jump: 17 named Lean theorems, verified at d5ee21511799668fb32fb97b35316f6b596f846b.
- General-base folds and nested ceilings: successful CI run 49137955964.
- Weighted arbitrary-divisor decomposition, quotient, remainder, termination and recursive quotient correctness: successful CI run 49138787246.
- Remainder-aware nested formula and direct prefix division: algebraic derivations and numerical tests, not yet formalized in Lean.
- Adaptive variable-base trace: proof draft in Adaptive.lean, compilation pending at initial publication.

## Adaptive invariant

For fixed D>0 and a sequence of B_i>D, each step writes N_i = D*q_i+N_(i+1). Summing gives N=D*sum(q_i)+N_k. Thus the quotient equals sum(q_i)+floor(N_k/D), and the remainder equals N_k mod D. Each step with N_i>=B_i reduces N_i by at least D. The implementation stops when a chosen base exceeds the remaining number and divides the terminal value directly.

The adaptive heuristic chooses the smallest power of two greater than D when its contraction ratio is at most 1/4 and the current number is at least that base; otherwise it uses D+1. This is a heuristic, not a proven optimal strategy.

## Reproduce

From repository root, run python engine/test_bench.py, python engine/test_direct.py, python engine/test_weighted.py, and python engine/test_adaptive.py. The recorded benchmarks are exploratory CPython timings and are not cross-platform performance guarantees. Built-in division won every tested configuration. No production acceleration or novel reliability formula has been demonstrated.

## Conclusion

The research supports a unified, explainable arithmetic framework and educational software prototype. It does not establish novelty, hardware superiority, educational superiority, or suitability for Mathlib. The original v1 release remains separate; do not describe uncompiled proof drafts as formally verified. Further work: human mathematical review, comparison with classical radix and modular arithmetic, formalization of remaining identities, and educational evaluation.
