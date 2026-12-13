# Nine-Jump Theory

## The Nine-Jump Staircase: Decimal Prefixes, Nested Ceilings, and Recursive Division

**Christopher Miller-Gonzalez** — classroom investigation inspired by an anonymous sixth-grade student's observations. Lean formalization, proof scripts, documentation and CI debugging developed with substantial AI assistance. Student identity is withheld pending appropriate permissions.

**Release candidate v1.0 — verified source:** [commit d5ee215](https://github.com/mllr7chrstphr-jpg/Nine-Jump-Theory/commit/d5ee21511799668fb32fb97b35316f6b596f846b), [successful Lean verification run #3](https://github.com/mllr7chrstphr-jpg/Nine-Jump-Theory/actions/runs/49124265554).

### Mathematics

For natural numbers define the decimal fold S(N) = N / 10 + N % 10, using integer division. Define J_k(n) = ceil(n / 10^k). The main identity is S^k(9n) = 9 J_k(n) for all natural n and k. For positive n, the first folding level reaching 9 is the least k with n ≤ 10^k.

The verified source contains 17 named theorems and five computational examples: staircase and block constancy, nested ceilings and folds, decimal prefixes, first-hit characterization, reconstruction, quotient and remainder identities, terminating recursive division by nine and its correctness, and general-base decomposition.

### Verification

Lean and Mathlib v4.19.0. From the repository root run:

```sh
lake update
lake exe cache get
lake build
```

The referenced successful build checks the complete source. No admitted proofs or custom axiom declarations occur in NineJump.lean. The real-logarithm reformulation and full arbitrary-base nested theorem are not part of this release candidate.

### Scope and contribution

These identities follow from established place-value and quotient-remainder arithmetic; no claim of historical mathematical priority or pedagogical superiority is made. The contribution is their organization around a classroom observation and an executable formalization. Neither academic peer review nor Mathlib acceptance is claimed. Community feedback on existing overlapping lemmas and useful reusable results is welcome.
