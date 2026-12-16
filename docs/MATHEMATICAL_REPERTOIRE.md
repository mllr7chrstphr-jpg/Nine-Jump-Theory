# AIM-E Mathematical Repertoire — a28 checkpoint

Experimental audit and decision prototype, not a runtime-integrated product release. a27 remains consolidated baseline.

For compatible mechanisms S with declared equivalent output contracts, define avoided work A_i, required preparation P_i, additive costs w and p, and incremental overhead h_i. G(S)=w(union A_i)-p(union P_i)-sum h_i. Count shared eliminated work once; share required setup only when identity, validity and lifetime permit. Do not infer actual wall-clock gain from this model.

Four-way measured costs T00 (direct), T10 (A), T01 (B), T11 (both): I=T10+T01-T00-T11; D=min(T10,T01)-T11. Positive I is not sufficient for promotion; negative I does not preclude the combined route winning. Require matched contracts, correctness and full cost comparison against strongest eligible single and direct routes. Observed sample extrema are descriptive, not statistical confidence intervals. Revalidate on source, dependency, workload or hardware change.

Fresh audit: 351 pairwise comparisons a1–a27; a1–a26 recorded digest lineage, a27 freshly hashed. a23→a24 44 identical/2 modified/1 added; a25→a26 46/3/1; a26→a27 49/1/3; a23→a27 44/2/7. a28 experimental overlay has 10 separately hashed source files; v1–v74 historical inventory lacks complete source fingerprints. Identical source does not prove semantic equivalence or transferable timings.

Local tests: 351 lineage cases, 500 exhaustive subset oracle cases for retained OverlapPlanner, 1000 sample-envelope cases; 1851 passed. Reanalysis of existing attention samples (not fresh timings): common translation I=-8.677774 ms, D=1.154925 ms; mixed I=-4.903936 ms, D=.527913 ms; random group I=.338859 ms, D=-.297227 ms. Combined fastest observed for translation/mixed, grouping alone for random. Declared duplicate-key groups, unmasked CPU experiment. Preserve defaults.

Atlas V4 adds local interactive repertoire with pairwise source comparisons, cost calculator, variable key and factorial evidence. Private history and website not published here. This commit records findings, not synchronization of the full local code package. Remaining gates: runtime integration, fresh target-hardware calibration (ARM64 and x86), actual Mac setup, historical recovery, new formal verification, concurrency/durability, realistic model and GPU tests, independent replication, security and licensing. No production-ready claim.
