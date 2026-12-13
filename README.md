# Nine-Jump Theory

The Nine-Jump Staircase: decimal prefixes, nested ceilings, and recursive division.

Classroom investigation by Christopher Miller-Gonzalez, inspired by an anonymous sixth-grade student's observations. Formalization drafted with AI assistance. No claim of historical priority is made.

The fold S(N) = N / 10 + N % 10 (natural-number division) satisfies S(9n) = 9 ceil(n/10). Iterating gives S^k(9n) = 9 ceil(n/10^k). The least folding level reaching 9 for n > 0 is the least k with n ≤ 10^k. The code also formalizes exact division by nine and a general-base decomposition.

## Verification

Initial proof scripts are unverified until the Lean build succeeds. Run `lake update`, `lake exe cache get`, and `lake env lean NineJump.lean`. The project pins Lean and Mathlib v4.19.0 for reproducibility. No public submission has been made.
