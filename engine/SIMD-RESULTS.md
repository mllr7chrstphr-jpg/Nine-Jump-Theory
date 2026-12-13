# SIMD modular reduction experiment
AI-assisted research by Christopher Miller-Gonzalez. Established byte-sum modular arithmetic; no priority claim.
For modulo 255, every byte has residue weight one because 256 mod 255 = 1. SIMD SAD against zero sums bytes in 64-bit lanes. Batches bounded at 1 MiB ensure no overflow (total <= 267386880). Reduce each batch and combine remainders. This is a remainder-only algorithm, not full division.
AMD EPYC 9V74 x86-64 virtualized host, GMP 6.3.0, g++ -O3 -mavx2 -mavx512bw -mavx512f. Both runs used same seed, randomized method order, 11 rounds, median milliseconds; 12165 correctness comparisons per run including zero and all-ones inputs. Inputs already loaded. No independent machine validation.
Repeat results (bits, inputs, GMP general, GMP internal mod_34lsub1 then %255, scalar, AVX2, AVX512):
4096,120,0.007891,0.001642,0.002003,0.001192,0.000951
65536,120,0.098308,0.018457,0.025599,0.011367,0.011037
1048576,120,1.33258,0.33827,0.432372,0.256266,0.234633
8388608,24,2.04053,0.651222,0.744032,0.541367,0.539202
First run at 1048576 bits: general 1.32916, specialized 0.328015, scalar 0.444991, AVX2 0.230377, AVX512 0.242917 ms. AVX512 not always faster than AVX2. GMP internal symbol is not a stable API.
Prior art: https://homepage.cs.uiowa.edu/~jones/bcd/mod.shtml ; https://flintlib.org/doc/mpn_extras/flint_mpn_mod_2exp48m1.html
Modular.lean formalizes the natural-number block-sum identity; compiler status pending. It does not prove C++/SIMD machine-code correctness. Native benchmark source and raw CSVs are in the separately distributed experimental archive. No production readiness or security guarantee.
