# GPF Core v8 research milestone

Christopher Miller-Gonzalez, with substantial AI assistance. Experimental, not production ready or independently security audited. No historical priority claim.

Consolidated source repository and full Git history distributed separately in GPF_Core_v8.zip and GPF_Core_v8.git.bundle (local commit 1612b5e05f79f3314d30caca535279131adceffc). This document records results, not an upload of the full v8 source.

## Network prototype
Native AVX-512/GMP/OpenMP [5,3] redundant residue codec, pairwise coprime moduli 247,251,253,254,255, minimum triple product 15685241. Balanced 47 bytes/16 digits (58.75% raw efficiency), density 239 bytes/80 digits (59.75%). Bounded chunks, HKDF-derived transfer key, AES-256-GCM, authenticated header and digest, temporary output publication after verification. One TCP connection, test-only omitted or damaged logical records, not actual TCP packet-loss recovery. No key exchange, replay protection, forward secrecy, multi-peer transport or audited security.

Two runs each passed 164 network scenarios and 18 timed round trips; clean build passed 223 local transfer scenarios and 3096 checksum comparisons. Network throughput median of three observations for 32 MiB, two threads per sender and receiver: balanced 157.629 and 137.751 MiB/s, density 102.516 and 150.089 MiB/s. Same host loopback, cached disk I/O, no WAN or durability guarantees.

## Stronger baseline
Revised native AVX2 systematic GF(256) reference uses contiguous original shards, avoids earlier interleaving cost and reconstructs only missing original shards. Both benchmark runs passed 500 small-file comparisons. 8 MiB, second run, five randomized rounds, encode/decode ms:
- GPF balanced, four threads: 19.451 / 16.864
- GPF density, four threads: 29.667 / 20.814
- GF256 AVX2, one thread: 3.387 / 2.675

Conventional reference wins. This supersedes any generalized speed advantage inferred from earlier reference-code comparisons. Raw codec timings include allocation/copying but not network, disk or cryptography. Same surviving IDs 0,3,4. No independent host validation. Intel ISA-L absent; zfec installation failed. Optional ISA-L ctypes adapter packaged but untested. Next: equal-thread-budget optimized third-party comparisons, all loss patterns, independent validation, formal proofs and protocol review. Existing Lean block-sum proof does not verify native code.

External comparators: https://github.com/intel/isa-l and https://github.com/tahoe-lafs/zfec .
