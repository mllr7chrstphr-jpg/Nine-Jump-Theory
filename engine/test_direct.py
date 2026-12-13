from direct import *
import random,time,statistics,platform
rng=random.Random(417)
count=levels=0
for B in list(range(2,101))+[128,256,1000,10000,65536,2**32]:
    for N in list(range(1000))+[rng.getrandbits(256) for _ in range(100)]+[B**j+t for j in range(1,5) for t in (-1,0,1)]:
        q,r=divmod(N,B-1)
        assert prefix_division(N,B)==iterative(N,B)==(q,r)
        v=N
        for k in range(9):
            assert direct_fold_from_qr(q,r,B,k)==v,(B,N,k,v)
            levels+=1; v=fold(v,B)
        count+=1
print(f'{count:,} base/input cases; {levels:,} folding-level comparisons; all passed.')
print(platform.python_version(),platform.machine())
for bits in (32,256,4096):
    ns=[rng.getrandbits(bits) for _ in range(1000)]
    for B in (10,256,65536):
        out=[]
        for name,fn in [('builtin',lambda n,b:divmod(n,b-1)),('iterative',iterative),('prefix',prefix_division)]:
            ts=[]
            for _ in range(3):
                start=time.perf_counter(); [fn(n,B) for n in ns]; ts.append((time.perf_counter()-start)*1000)
            out.append(f'{name}={statistics.median(ts):.3f} ms')
        print(bits,B,*out)
