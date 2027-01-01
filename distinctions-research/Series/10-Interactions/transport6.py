"""Independent finite primal and dual enumerations and checks of the fork code."""
from itertools import product,combinations
from random import Random
from functools import lru_cache

def match(dist,A,B,l):
    @lru_cache(None)
    def f(i,left):
        if not i:return l*len(left)
        return min([l+f(i-1,left)]+[l+dist[A[i-1]][j]+f(i-1,left[:k]+left[k+1:]) for k,j in enumerate(left)])
    return f(len(A),tuple(B))

def potential(dist,A,B,l):
    n=len(dist)
    return max(sum(p[i] for i in A)+sum(l-p[j] for j in B)
               for p in product(range(l+1),repeat=n)
               if all(abs(p[i]-p[j])<=dist[i][j] for i,j in combinations(range(n),2)))

def run_static(rng):
    N=0
    for n in [2,3,4,5]:
        for _ in range(80):
            d=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):d[i][j]=d[j][i]=rng.randrange(1,7)
            for k,i,j in product(range(n),repeat=3):d[i][j]=min(d[i][j],d[i][k]+d[k][j])
            l=rng.randrange(1,5)
            A=[rng.randrange(n) for _ in range(rng.randrange(7))]
            B=[rng.randrange(n) for _ in range(rng.randrange(7))]
            assert potential(d,A,B,l)==match(d,A,B,l)
            N+=1
    d=[[abs(i-j) for i in (0,1,4,10)] for j in (0,1,4,10)]
    assert potential(d,[0,2],[1,3],5)==16==match(d,[0,2],[1,3],5)
    print(f"Static matching and potential optima agree for {N} random metrics and the four-site example.")

def causal(rng):
    total=0
    for z in range(180):
        n=6
        edges={(i,j):rng.randrange(4) for i,j in combinations(range(n),2) if rng.random()<.45}
        d=[[0 if i==j else edges.get((i,j),1000) for j in range(n)] for i in range(n)]
        for k,i,j in product(range(n),repeat=3):d[i][j]=min(d[i][j],d[i][k]+d[k][j])
        pair=[[min(d[i][k]+d[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
        A=[0,2];B=[1,3];l=4
        dual=-1
        for u,v,x,y in product(range(l+1),repeat=4):
            p=[u,x,v,y]
            if any(p[i]-p[j]>pair[i][j] for i in A for j in B):continue
            dual=max(dual,u+v+2*l-x-y)
            a=[max([0]+[p[i]-d[i][k] for i in A]) for k in range(n)]
            b=[min([l]+[p[j]+d[j][k] for j in B]) for k in range(n)]
            assert all(x<=y for x,y in zip(a,b))
            for (i,j),c in edges.items():
                charge=sum((a[i]>s>=a[j]) or (b[i]<=s<b[j]) for s in range(l))
                assert charge<=2*c
            total+=1
        assert dual==match(pair,A,B,l)
    print(f'Time graphs: 180 matching optima and {total} feasible price vectors with both cut charges.')

def fork():
    found=0
    # Fixed protocol shape. One center bit copied to both leaves.
    # One public reply at each leaf uses its own bit and the center bit.
    for table in product(range(16),repeat=3):
        enc,left,right=table
        knownA={};knownB={}
        for a,b,x,y in product(range(2),repeat=4):
            code=(enc>>(2*a+b))&1
            F=(left>>(2*code+x))&1,(right>>(2*code+y))&1
            if knownA.setdefault((F,a,x),(b,y))!=(b,y):break
            if knownB.setdefault((F,b,y),(a,x))!=(a,x):break
        else:
            found+=1
            assert all(i in (6,9) for i in table)
    assert found==8
    print("Fork: 4096 fixed-shape Boolean circuits, 8 exact codes, all XOR up to complements.")
if __name__=='__main__':
    r=Random(771000)
    run_static(r)
    causal(r)
    fork()
