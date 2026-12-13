from njae import *
import random,time,statistics,platform
rng=random.Random(42)
count=0
for b in list(range(2,101))+[256,1000,10000,65536,2**32]:
    for n in list(range(1000))+[rng.getrandbits(256) for _ in range(100)]:
        assert divide(n,b)==divmod(n,b-1)
        if b&(b-1)==0: assert divide_binary(n,b.bit_length()-1)==divmod(n,b-1)
        p=(b-1)*n
        for k in range(8):
            assert p==nested(n,b,k)
            p=fold(p,b)
        if n:
            k=depth(n,b)
            assert n<=b**k and (k==0 or n>b**(k-1))
        count+=1
print(f'{count:,} base/input pairs passed quotient, remainder, eight nested levels and positive-depth checks.')
print(platform.python_version(),platform.machine())
for bits in [32,256,4096]:
    nums=[rng.getrandbits(bits) for _ in range(1000)]
    for b in [10,256,65536]:
        funcs=[('builtin',lambda n:divmod(n,b-1)),('fold',lambda n:divide(n,b))]
        if b&(b-1)==0: funcs.append(('bit-fold',lambda n:divide_binary(n,b.bit_length()-1)))
        results=[]
        for name,f in funcs:
            times=[]
            for _ in range(3):
                t=time.perf_counter(); [f(n) for n in nums]; times.append(time.perf_counter()-t)
            results.append(f'{name}={statistics.median(times)*1000:.3f} ms')
        print(bits,b,', '.join(results))
