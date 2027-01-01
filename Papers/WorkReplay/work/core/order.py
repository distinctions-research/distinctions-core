"""Exhaustive order test. Directions label consecutive bonds. i uses i-1 and i."""
from itertools import product
from collections import deque
def guard(w,i,k=2):
    N=len(w)
    return (w[i-1]=='1' and w[i]=='0' and
            any(w[(i-1-a)%N]=='1' for a in range(1,k+1)) and
            any(w[(i+a)%N]=='0' for a in range(1,k+1)))
def swap(w,i):
    z=list(w);z[i-1],z[i]=z[i],z[i-1]
    return ''.join(z)
def bad(w,k=2):
    return {i for i in range(len(w)) if len(set((w+w)[i:i+k+1]))==1}
def heights(w):
    h=[0]
    for v in w:h.append(h[-1]+(1 if v=='0' else -1))
    return h
def state(h):
    return ''.join('0' if x<y else '1' for x,y in zip(h,h[1:]+h[:1]))
def metric(n,k):
    d=[n]*n;d[0]=0
    for _ in range(n):
        for i in range(n):
            for a,c in [(1,1),(-1,1),(k+1,k-1),(-1-k,k-1)]:
                d[(i+a)%n]=min(d[(i+a)%n],d[i]+c)
    return d
def sharp(n,k):
    d=metric(n,k)
    h=[-x for x in d];h[0]=-2
    assert guard(state(h),0,k) and not bad(state(h),k)
    h[0]+=2;steps=0
    while h!=d:
        i=min((j for j in range(n) if h[j]<d[j]),key=lambda j:h[j])
        assert i and guard(state(h),i,k)
        h[i]+=2; steps+=1
    assert steps==sum(d) and guard(state(h),0,k)
    return steps
def check(n,k):
    moves=diamonds=capped=count=0
    for z in product("10",repeat=n):
        w=''.join(z); count+=1
        m=w.count('1')
        old=bad(w,k);capped+=not old
        jobs={i for i in range(n) if guard(w,i,k)}
        if n<(k+1)*min(m,n-m):assert jobs
        if not old and n>=(k+1)*min(m,n-m):assert not jobs
        for i in jobs:
            v=swap(w,i);moves+=1
            assert bad(v,k)<=old
            for j in jobs:
                if i<j:
                    diamonds+=1
                    assert guard(v,j,k) and guard(swap(w,j),i,k)
                    assert swap(v,j)==swap(swap(w,j),i)
        if 2*m==n:
            h=heights(w)[:-1]
            assert jobs=={i for i in range(n) if min(h[i-1],h[(i+1)%n])>h[i] and min(h[(i-1-k)%n],h[(i+1+k)%n])>=h[i]+3-k}
            if not old:assert all(abs(h[i]-h[(i+k+1)%n])<=k-1 for i in range(n))
    return (count,moves,diamonds,capped)
def formation(n,k):
    # Evaluate every possible prefix until stable. In live sectors any cycle
    # with a defect would stall an endpoint. This recursion would then fail.
    cache={}
    def worst(w):
        if w not in cache:
            cache[w]=0 if not bad(w,k) else 1+max(worst(swap(w,i)) for i in range(n) if guard(w,i,k))
        return cache[w]
    return max(worst(''.join(z)) for z in product('10',repeat=n) if (k+1)*min(z.count("0"),z.count("1"))>n)
if __name__=='__main__':
    for k in (2,3,4):
        runs=[check(n,k) for n in range(2*k+2,15)]
        print('k',k,'all words, moves, diamonds, capped',*map(sum,zip(*runs)))
        print('worst live stabilization until N=14',[(n,formation(n,k)) for n in range(2*k+2,15)])
        print('sharp gaps',[(n,sharp(n,k)) for n in (12,24,48,96)])

