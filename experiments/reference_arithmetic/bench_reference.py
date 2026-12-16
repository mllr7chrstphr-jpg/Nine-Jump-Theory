import random, time, statistics, json, platform, sys
from reference_arithmetic import multiply

def main():
    rng=random.Random(28); checks=0; results={}
    for a in range(256):
        for b in range(256):
            assert multiply(a,b)==a*b; checks+=1
    for k in (1024,8192,32768):
        for kind in ('near','dense','asymmetric','threshold','sparse'):
            pairs=[]
            for i in range(64):
                x=(1<<k)+rng.choice((-1,1))*rng.getrandbits(32)
                y=(1<<k)+rng.choice((-1,1))*rng.getrandbits(32)
                if kind=='dense': x,y=rng.getrandbits(k),rng.getrandbits(k)
                if kind=='asymmetric': y=rng.getrandbits(k//2)
                if kind=='threshold': x,y=(1<<k)-rng.getrandbits(k//4+1),(1<<k)+rng.getrandbits(k//4+1)
                if kind=='sparse': x=sum(1<<p for p in rng.sample(range(k),4));y=rng.getrandbits(k)
                pairs.append((x,y))
            expected=[a*b for a,b in pairs]; timings={'direct':[],'adaptive':[]}
            for i in range(7):
                for name in rng.sample(list(timings),2):
                    start=time.perf_counter_ns();out=[a*b for a,b in pairs] if name=='direct' else [multiply(a,b) for a,b in pairs];timings[name].append((time.perf_counter_ns()-start)/1e6)
                    assert out==expected;checks+=len(out)
            results[f'{k}_{kind}']={n:statistics.median(t) for n,t in timings.items()}
    print(json.dumps({'platform':platform.platform(),'python':sys.version,'checks':checks,'median_ms':results},indent=2))
if __name__=='__main__':main()
