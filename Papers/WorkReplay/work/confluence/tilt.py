"""Directed height bounds for ring contacts. Standard library only."""
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product

def live(n,m,a,b):
    return n < (a+1)*m and n < (b+1)*(n-m)

def offer(w,i,a,b):
    n=len(w)
    return (w[i-1]==1 and w[i]==0 and
            any(w[(i-1-j)%n] for j in range(1,a+1)) and
            not all(w[(i+j)%n] for j in range(1,b+1)))

def swap(w,i):
    z=list(w)
    z[i-1],z[i]=z[i],z[i-1]
    return tuple(z)

def bad(w,a,b):
    ww=w+w
    return {(i,c) for i in range(len(w)) for c,k in [(0,a),(1,b)]
            if ww[i:i+k+1]==(c,)*(k+1)}

def distances(n,m,a,b):
    # Integer distances in N times the tilted metric.
    D=n-2*m
    edges=[(1,n-D),(-1,n+D),(a+1,n*(a-1)-(a+1)*D),
           (-1-b,n*(b-1)+(b+1)*D)]
    assert min(c for _,c in edges)>0
    d=[10*n*n]*n;d[0]=0;heap=[(0,0)]
    while heap:
        r,i=heappop(heap)
        if d[i]!=r:continue
        for step,c in edges:
            j=(i+step)%n
            if d[j]>r+c:
                d[j]=r+c
                heappush(heap,(r+c,j))
    return d

def profile(n,m,a,b):
    assert live(n,m,a,b)
    D=n-2*m
    d=distances(n,m,a,b)
    u=[-d[-i] for i in range(n)]
    def decode():
        h=[u[i]+i*D for i in range(n)]+[u[0]+n*D]
        assert all(abs(x-y)==n for x,y in zip(h,h[1:]))
        return tuple(int(x>y) for x,y in zip(h,h[1:]))
    u[0]-=2*n
    w=decode()
    assert sum(w)==m and not bad(w,a,b) and offer(w,0,a,b)
    w=swap(w,0);u[0]+=2*n
    assert w==decode()
    count=0
    while u!=d:
        i=min((j for j in range(n) if u[j]<d[j]),key=u.__getitem__)
        assert i!=0 and offer(w,i,a,b)
        u[i]+=2*n
        w=swap(w,i);count+=1
    assert w==decode() and not bad(w,a,b) and offer(w,0,a,b)
    assert sum(d)==count*n
    return count

def exhaust(n,a,b):
    tops={};tested=0;blocked=0;arcs=0
    words={}
    for w in product((0,1),repeat=n):
        m=sum(w);old=bad(w,a,b)
        jobs={i for i in range(n) if offer(w,i,a,b)}
        if live(n,m,a,b):assert jobs
        if not jobs:
            blocked+=1
            assert not live(n,m,a,b)
            if n==(a+1)*m or n==(b+1)*(n-m):assert not old
        if not old:
            assert n<=(a+1)*m and n<=(b+1)*(n-m)
            if not live(n,m,a,b):assert not jobs
        for i in jobs:
            v=swap(w,i);arcs+=1
            assert bad(v,a,b)<=old
            assert all(offer(v,j,a,b) for j in jobs if j!=i)
        words[w]=(jobs,old)
    @lru_cache(None)
    def without_zero(w):
        return max([0]+[1+without_zero(swap(w,i)) for i in words[w][0] if i!=0])
    @lru_cache(None)
    def formation(w):
        jobs,old=words[w]
        if not old:return 0
        return 1+max(formation(swap(w,i)) for i in jobs)
    for w,(jobs,old) in words.items():
        m=sum(w)
        if live(n,m,a,b):
            assert formation(w)<=m*(n-m)+1
        if not old and 0 in jobs:
            tops[m]=max(tops.get(m,0),without_zero(swap(w,0)))
            tested+=1
    for m in range(n+1):
        if live(n,m,a,b):
            assert tops[m]==profile(n,m,a,b)
    # Dynamic programming over all allowed start words and all future
    # contact choices. Count both the least and greatest service at zero.
    horizons=0
    for m,W in tops.items():
        d=distances(n,m,a,b)
        D=[(d[i]+d[-i])//(2*n) for i in range(n)]
        assert all(2*n*D[i]==d[i]+d[-i] for i in range(n))
        graph={w:[(swap(w,i),int(i==0)) for i in jobs]
               for w,(jobs,old) in words.items() if not old and sum(w)==m}
        least=most={w:0 for w in graph}
        p=0
        for t in range(1,3*n+W+1):
            least={w:min(least[v]+a for v,a in jobs) for w,jobs in graph.items()}
            most={w:max(most[v]+a for v,a in jobs) for w,jobs in graph.items()}
            while sum(max(0,p+1-x) for x in D)<=t:p+=1
            assert min(least.values())==max(0,(t-W+n-1)//n)
            assert max(most.values())==p
            horizons+=1
    formation.cache_clear();without_zero.cache_clear()
    return len(words),blocked,arcs,tested,len(tops),horizons

def main():
    small=[exhaust(n,a,b) for a,b in product(range(1,5),repeat=2)
           if (a,b)!=(1,1) for n in range(a+b+2,12)]
    print("Exhaustive small rings. Words, jams, arcs, post-call starts, exact maxima, service horizons:")
    print(*map(sum,zip(*small)))
    profiles=moves=nonzero=0
    for a,b in product(range(1,7),repeat=2):
        if (a,b)==(1,1):continue
        for n in range(a+b+2,25):
            for m in range(1,n):
                if live(n,m,a,b):
                    moves+=profile(n,m,a,b)
                    profiles+=1;nonzero+=int(2*m!=n)
    print(f"Directed profiles {profiles}, nonzero tilt {nonzero}, intervening moves {moves}")
    print(" N  m  a  b   D     sharp intervening moves")
    for n,m,a,b in [(12,6,2,2),(12,5,2,2),(12,7,2,2),(24,12,3,2),
                    (24,10,3,2),(24,14,3,2),(24,14,1,3),(24,10,3,1),
                    (48,16,4,2),(48,23,4,2),(48,29,4,2)]:
        print(f"{n:2} {m:2} {a:2} {b:2} {n-2*m:3}       {profile(n,m,a,b):5}")
    w=tuple(map(int,"001101"))
    assert bad(w,1,1) and not any(offer(w,i,1,1) for i in range(6))
    print("Both radii 1: balanced 001101 jams before reaching the cap.")

if __name__=="__main__":main()
