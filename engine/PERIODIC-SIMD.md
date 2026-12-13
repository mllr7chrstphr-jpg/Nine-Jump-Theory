# Periodic positional accumulation (research experiment)
Christopher Miller-Gonzalez; substantial AI assistance. No historical priority claim.
For D=2^w-1 (2<=w<=32), byte weights W_i=2^(8i mod w) repeat with period p=w/gcd(w,8). Group byte values by i mod p, then take the weighted sum modulo D. Widths 2,4,8,16,32 instead use aligned SIMD field sums. The periodic implementation uses bounded batches of up to 256 repetitions of a stride of 64*p/gcd(p,64) bytes; each 16-bit accumulator <=65280 and total weighted batch sum <2^59. It reads all bytes with bounded scratch storage. Automatic dispatch uses aligned SIMD for >=64 limbs where applicable, periodic SIMD for other widths at >=1024 limbs, public GMP otherwise. No security/constant-time or optimality claim.
Local AMD EPYC 9V74 x86-64, GMP 6.3.0, g++ -O3 -mavx512f -mavx512bw -mavx512dq. 69,778 initial comparisons, then 89,601 comparisons in each of two periodic runs, zero mismatches (includes reference self-checks). Second periodic run changed random seed and dispatcher. 31 widths checked, 14 timed. Median of seven randomized-order rounds, 40 preloaded million-bit inputs (includes zero and all-ones). Final repeat results, width/general GMP ms/auto ms:
2/0.447615/0.063986
3/0.431290/0.172640
4/0.586595/0.066110
5/0.429157/0.189395
6/0.429477/0.143987
7/0.417950/0.205840
8/0.449628/0.056135
11/0.498011/0.148534
12/0.446593/0.154943
13/0.442567/0.228204
16/0.482458/0.068022
24/0.469037/0.167873
31/0.481225/0.327063
32/0.445171/0.063085
Specialized GMP (internal mod_34lsub1 then %D, only where w divides 48) remains faster at widths 3,6,12,24 in final run. This is one host, not independent replication. Prior modular natural-number theorem passed CI 49141168178; periodic theorem and compiled SIMD not formally verified. Native source, raw results and run logs are distributed in GPF_Periodic_SIMD_Research.zip, not committed here. Periodic digit weighting and modular accumulation are established arithmetic concepts; priority or production readiness not established.
