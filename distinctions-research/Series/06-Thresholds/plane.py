"""Verify the parity switching in §§8–9, cut ranks and numerical inequalities.
Run with Python 3.10 or newer. Uses only the standard library.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import log2
from random import Random

from graph2 import rank


def lists(p,t,a):
    """Points labeled x*p+y. Use t finite slopes and the vertical direction."""
    x,y=divmod(a,p)
    lines=[sum(1<<(u*p+(r*(u-x)+y)%p) for u in range(p)) for r in range(t)]
    lines.append(((1<<p)-1)<<(x*p))
    for v,w in combinations(lines,2):
        assert v&w==1<<a
    parts=[u^(1<<a) for u in lines]
    even,odd=[],[]
    for mask in range(1<<(t+1)):
        c=1<<a
        for i,h in enumerate(parts):
            if mask>>i&1:
                c^=h
        (odd if mask.bit_count()%2 else even).append(c)
        assert c>>a&1
    assert even[0]==1<<a
    return lines,even,odd


def plane(p,t,q):
    L=p*p
    r=Random(10000*p+100*t+q)
    R=[[r.randrange(1,1<<q) for _ in range(q)] for _ in range(L)]
    A,B,V,W=[],[],[],[]
    for a in range(L):
        lines,even,odd=lists(p,t,a)
        V+=lines
        W+=odd
        for dest,side in [(A,odd),(B,even)]:
            for w in side:
                for u in range(q):
                    dest.append(sum(R[i][u]<<(q*i) for i in range(L) if w>>i & 1))
    dim=rank(V)
    assert rank(W)==dim and 2*L<=dim*(dim+1) and dim<=(t+1)*p
    assert len(A)==len(B)==L*q*2**t
    assert min(A+B)>0 and rank(A)<=dim*q
    for a in range(L):
        for u in range(q):
            assert B[(a*2**t)*q+u]==R[a][u]<<(a*q)
    # Walsh moments suffice because their inverse transform is the histogram.
    def transpose(X):
        return [sum(1<<j for j,col in enumerate(X) if col>>i & 1) for i in range(L*q)]
    a,b=map(transpose,(A,B))
    def moments(X,S):
        y=0
        for i in S:
            y^=X[i]
        return y.bit_count()
    checked=0
    for k in range(1,t+1):
        for S in combinations(range(q*L),k):
            assert moments(a,S)==moments(b,S)
            checked+=1
    print(f"Plane p={p}, t={t}, q={q}: {len(A)} core inputs, {checked:,} moments, line rank {dim}.")


def weighted():
    # Exhaust all binary 4-row multisets of up to five nonzero columns.
    from itertools import combinations_with_replacement
    count=0
    for C in combinations_with_replacement(range(16),5):
        rows=[sum(1<<j for j,col in enumerate(C) if col>>i&1) for i in range(4)]
        dist={(i,j):(rows[i]^rows[j]).bit_count() for i,j in product(range(4),repeat=2)}
        u=[]
        for i in range(4):
            j,k=(i+1)%4,(i+2)%4
            u.append(F(dist[i,j]+dist[i,k]-dist[j,k],2))
        if min(u)<=0 or any(dist[i,j]!=u[i]+u[j] for i,j in combinations(range(4),2)):
            continue
        w=[1/a for a in u]
        W=sum(w)
        z=[sum(w[i] for i in range(4) if col>>i&1) for col in C]
        B=[row^sum(1<<j for j,v in enumerate(z) if v>W/2) for row in rows]
        z=[min(v,W-v) for v in z]
        assert all(v*(1-v/W)<=1 for v in z)
        e=[(row.bit_count()-a)/2 for row,a in zip(B,u)]
        E=sum(x*y for x,y in zip(e,w))
        assert sum(v*v for v in z)==W*(1+2*E)
        assert all((B[i]&B[j]).bit_count()==e[i]+e[j] for i,j in combinations(range(4),2))
        count+=1
    assert count>0
    print(f"Weighted identities: {count:,} positive additive distance cases, four rows and five columns.")


def quartic():
    tested=0
    for groups in [(1,2,3),(3,7,9),(5,7,8,9),(10,15,20)]:
        for w in product(*(range(n+1) for n in groups)):
            K=sum(min(x,n-x) for x,n in zip(w,groups))
            z=[F(x*(n-x),n) for x,n in zip(w,groups)]
            Q=sum(F(x*(x-1)*(n-x)*(n-x-1),n*n) for x,n in zip(w,groups))
            Q+=sum(z)**2-sum(x*x for x in z)
            assert F(K*(K-1),8)<=Q<=K*(K-1)
            assert bool(Q)==(K>1)
            tested+=1
    print(f"Quartic inequalities: {tested:,} weight patterns.")


def graphcuts():
    # Exact cut rank over every assignment for three tiny graphs, including
    # readers owning nonincident edges. These do not assume the asymptotic loss
    # term is small at tiny size.
    for v,edges in [(3,[3,6,5]),(4,[5,9,6,10]),(4,[3,5,9,6,10,12])]:
        hist=Counter()
        for owner in product(range(v), repeat=len(edges)):
            best=max(rank([col&~s for i,col in zip(owner,edges) if s>>i&1])
                     for s in range(1<<v))
            hist[best]+=1
        assert sum(hist.values())==v**len(edges) and min(hist)>0
        print(f"Cut ranks for {v} vertices, {len(edges)} edges: {sorted(hist.items())}.")


def envelope():
    cases=0
    for b in range(1,7):
        m=2**b
        for j in range(1,101):
            f=1-(1-j/100)/m
            C=min((1-(m-k)*(1-f))**1.5/k**.5 for k in range(1,m))
            recovered=min(1,max([1-1/m]+[1-(1-(C*C*k)**(1/3))/(m-k) for k in range(1,m)]))
            assert abs(recovered-f)<1e-12
            cases+=1
    print(f"Inverse tradeoff: {cases} budget/price pairs.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for par in [(3,2,2),(3,3,3),(5,4,2),(5,5,1)]:
        plane(*par)
    weighted()
    quartic()
    graphcuts()
    envelope()

