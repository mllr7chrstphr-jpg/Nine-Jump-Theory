from adaptive import divide,trace
import random,time,statistics,platform
rng=random.Random(12345); count=0
for D in list(range(1,129))+[251,255,256,257,9999,65535,2**32-1]:
    for N in list(range(100))+[rng.getrandbits(256) for _ in range(30)]+[D-1,D,D+1,D*D]:
        for mode in ('adaptive','near','binary'):
            assert divide(N,D,mode)[:2]==divmod(N,D)
        a,t=trace(N,D,[D+1,1<<D.bit_length(),D+3,D+1]); assert D*a+t==N
        count+=1
print(f'{count} input/divisor cases; {count*3} division checks; {count} mixed-base trace checks passed')
print(platform.python_version(),platform.machine())
for D in (7,9,251,255,257,9999,65535):
    ns=[rng.getrandbits(256) for _ in range(500)]
    result=[]
    for mode in ('builtin','near','binary','adaptive'):
        ts=[]
        for _ in range(3):
            t=time.perf_counter(); vals=[divmod(n,D) if mode=='builtin' else divide(n,D,mode) for n in ns]; ts.append((time.perf_counter()-t)*1000)
        result.append(f'{mode}={statistics.median(ts):.3f}ms'+('' if mode=='builtin' else f' ({statistics.mean(v[2] for v in vals):.1f} folds)'))
    print(D,*result)
