# CBMC repair ledger

## 2026-12-14 — v69 evidence and v70 follow-up
- Run #3 [49220581169](https://github.com/mllr7chrstphr-jpg/Nine-Jump-Theory/actions/runs/49220581169): header, copy, null, decoder1 passed; decoder2 object capacity error; token division cancelled without verdict.
- Run #4 [49223535160](https://github.com/mllr7chrstphr-jpg/Nine-Jump-Theory/actions/runs/49223535160), commit 1419c9337e63eb43c648e5fcad651c5e439a57e3: decoder2 and decoder3 each 0/446 failed, verification successful, unwinding assertions enabled. Bounds respectively 22/2 and 31/3 encoded/output bytes. Token-product cancelled during propositional reduction; no verdict. Cancellation cause not established by the solver log alone.
- Harness commit eff74a77ef7a956afc11939ec563e8ad00b16682 adds full-width Boolean acceptance equality; retains original product and division assertions.
- Workflow commit 1306818e6879e309a3af74ac9e6c3aaab683b58a requests alternative Z3 backend for original arithmetic obligations, plus separate Boolean job. CBMC pinned, Z3 distro version logged (not independently pinned). Production hashes and safety flags unchanged. Successor run ID not yet returned at first lookup. No new proof verdict yet.
- Outstanding: token product positivity and division equivalence, full-domain decoder refinement and memory safety. Bounded decoder evidence does not cover 64 MiB.

## v71–v72: confirmed compositional token verification
- Run #5 [49272025442](https://github.com/mllr7chrstphr-jpg/Nine-Jump-Theory/actions/runs/49272025442): token-product with Z3 passed 293/293 properties; Boolean and division jobs cancelled without verdict.
- Run #6 [49336378913](https://github.com/mllr7chrstphr-jpg/Nine-Jump-Theory/actions/runs/49336378913), commit 8be2a8ccf0c2041c21b5ed0cf3032d5d69c08c6d: independent Boolean acceptance check with Z3 passed 293/293; no production change.
- Lean #88 [49336378845](https://github.com/mllr7chrstphr-jpg/Nine-Jump-Theory/actions/runs/49336378845): token_product_iff_division, token_cursor_induction, periodic_copy_index passed. Combined with the established exact 32-bit product bound and native Boolean/product contracts, this establishes the token equivalence compositionally; original direct CBMC division query remains inconclusive.
- Cumulative CBMC property results: 2,936 including overlap/unreachable paths. Confirmed unified Lean theorems: 93. Previously mapped symbolic obligations: 66.
- New abstract decoder token-budget, replay, count and content lemmas submitted at bacedbb4adea91a1c4a5ca61912ecf7e9fc70cf3; verdict pending. These do not yet establish raw byte parsing, replay memory access, or universal native refinement.
