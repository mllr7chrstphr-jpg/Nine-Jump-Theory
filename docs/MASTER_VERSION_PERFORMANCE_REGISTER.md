# AIM-E master version performance register
Status: a28 experimental development; a27 latest consolidated baseline. Historical measurements are recorded, not rerun here. Prefer the strongest matched workload route, not the newest release. Do not infer universal superiority from specialized benchmarks.

| Capability | Reference | Evidence / limitation |
|---|---|---|
| Native SIMD dense/Delta | a23–a26 shared kernels | a26 observed structured 0.598236 ms vs PyTorch 2.035408; no inherent version win established |
| Reversible restructuring / discovered signed classes | a24 | retain established implementation |
| Declared signed architecture | a25 | preparation benefit, not universal inference win |
| Learned partial sharing | a26 | 21.31% fewer parameters, 0.37 pp accuracy loss, small digits dataset |
| Fixed grouped attention | a25 | declared duplicate keys |
| Dynamic grouped attention | a26 | 2.584269 ms vs cached full BLAS 4.840116; NumPy projection |
| Canonical prepared rank queries | a24 | a23 .645569 / a24 .472147 / a25 .481494 ms |
| Shared consumers | a25 | architectural convenience |
| Persistent journal / compaction | a26 | 7.767083 ms vs grouped SQLite 116.835105; single owner fixed population |
| Full fixed-grid | a24 | local 2.010149 ms, dense 1.876018 |
| Incremental rows | a25 | workload-dependent |
| Fractional dependency reuse | a26 | local 2.012733 ms; no demonstrated overall win |
| Arbitrary-base digit execution | a25 | prepared digit arrays |
| Batched limb addition | a26 | 9.18x encoded GMP at 1024 limbs; not resident GMP |
| Native dense multiplication | a27 | Karatsuba 23.310955 vs a26 schoolbook 45.699112 ms; GMP 3.228402 |
| Native sparse multiplication | a27 | .258599 vs encoded GMP 3.173579 ms, four nonzero limbs |
| Catalytic multiplication / automatic routing | a27 | optional GMP and heuristic |
| Prepared exact reciprocal division | a27 | selected divisors only; direct division remains fallback |
| Reference-point multiplication | a28 | Python experiment only; native and GMP comparison pending |

Sources: a25 historical capability table, a26 and a27 consolidated product assessments, a28 initial experimental source on this branch. Historical research generations v1–v74 are separate from alpha numbering; full older mechanism ranking remains open.

## Promotion rules
Freeze a23 performance, a24 restructuring, a25 co-design, a26 selective amplification, a27 arithmetic baselines. Benchmark relevant paths on identical inputs and output contracts, including recognition, preparation, allocation, conversion, memory, and unfavorable cases. Preserve correctness and quality constraints; report hardware, repeats and raw samples. Compare native and catalytic alternatives including resident GMP where relevant. Keep prior default unless a new path earns promotion. ARM64 and x86-64 comparisons remain open. No production or universal superiority claim.
