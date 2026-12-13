from weighted import *
import random,time,platform,statistics
rng=random.Random(417)
count=levels=0
for B in list(range(2,33))+[64,100,256,65536]:
    for D in sorted(set([1,B-1,B//2,max(1,B-3)] if B<=256 else [B-1,B-3,B//2])):
        for N in list(range(400))+[rng.getrandbits(64) for _ in range(20)]:
            q,r=divmod(N,D)
            assert divide(N,B,D)==(q,r)
            v=N; n=q
            for k in range(8):
                assert v==D*n+r
                n=quotient_step(n,r,B,D); v=fold(v,B,D); levels+=1
            assert actual_depth(N,B,D)<=depth_bound(N,B,D)
            count+=1
print(f'{count:,} input/base/divisor combinations; {levels:,} quotient-map comparisons; all passed')
print(platform.python_version(),platform.machine())
for B,D in [(10,7),(10,9),(16,15),(256,251),(256,7)]:
    ns=[rng.getrandbits(64) for _ in range(1000)]
    out=[]
    for name,f in [('builtin',lambda n:divmod(n,D)),('weighted',lambda n:divide(n,B,D))]:
        ts=[]
        for _ in range(3):
            t=time.perf_counter(); [f(n) for n in ns];ts.append((time.perf_counter()-t)*1000)
        out.append(f'{name}={statistics.median(ts):.3f} ms')
    print(B,D,*out)
