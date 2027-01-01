"""Exact witness search, signed-table construction, and small independent checks."""
from collections import Counter
from itertools import combinations, product, combinations_with_replacement
from fractions import Fraction as Q
from math import prod, comb
from random import Random
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def witness(U,V):
    def oriented(A):return Counter(tuple(x*a[0] for x in a) for a in A)
    h=oriented(U);h.subtract(oriented(V))
    h={x:y for x,y in h.items() if y}
    if not h:return None
    rows=list(zip(*h))
    basis=[((1,)*len(h),())]
    for i in range(1,len(rows)+1):
        piv={};out=[]
        for w,word in basis:
            for k,row in enumerate(rows):
                v=tuple(x*y for x,y in zip(w,row))
                a=list(map(Q,v))
                for j,b in piv.items():
                    if a[j]:a=[x-a[j]*y for x,y in zip(a,b)]
                if not any(a):continue
                j=next(j for j,y in enumerate(a) if y)
                piv[j]=[x/a[j] for x in a]; out.append((v,word+(k,)))
                if i%2==0 and dot(v,h.values()):
                    assert len(set(word+(k,)))==i
                    return word+(k,)
        basis=out
    raise AssertionError("unknown table pair")
def countgap(U,V,S):
    def cost(T):return sum(abs(sum(u[i] for i in S)) for u in T)
    return Q(abs(cost(U)-cost(V)),2*len(S))
def verify(U,V):
    a=witness(U,V)
    first=next((s for r in range(1,len(U[0])+1) for s in combinations(range(len(U[0])),r) if countgap(U,V,s)),None)
    if first is None:assert a is None
    else:assert len(first)==len(a) and countgap(U,V,a)>=Q(1,2)
def table(n,E):
    # Coefficients store the actual columns, in run-length form.
    pairs=list(combinations(range(n),2))
    weights={e:(1 if e in E else -n*n) for e in pairs}
    W=sum(map(abs,weights.values()));M=4*n*(1+W)
    H=Counter()
    def sign(plus=(),minus=(),flipped=()):
        return tuple(x for i in range(n) for x in ((1,1) if i in plus else (-1,-1) if i in minus else (-1,1) if i in flipped else (1,-1)))
    unit=(1,)*(2*n)
    H[unit]+=M*(n+1);H[sign()]-=M
    for i in range(n):H[sign(flipped=[i])]-=M
    for (i,j),a in weights.items():
        H[sign([i])]+=a;H[sign([j])]+=a
        H[sign([i],[j])]-=a;H[unit]-=a
    assert sum(H.values())==0
    return H,M*(n+1)-sum(weights.values())
def delta(H,x):
    return Q(sum(h*abs(dot(v,x)) for v,h in H.items()),sum(x))
def reduction():
    total=0
    for n in range(2,5):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            E={x for i,x in enumerate(pairs) if mask>>i&1}
            H,off=table(n,E)
            omega=max(len(s) for r in range(1,n+1) for s in combinations(range(n),r) if set(combinations(s,2))<=E)
            mx=0
            for x in product((0,1),repeat=2*n):
                if not any(x):continue
                total+=1;v=abs(delta(H,x));mx=max(mx,v)
                if v==off+omega-1:
                    assert x[::2]==x[1::2] and sum(x)==2*omega
            assert mx==off+omega-1
    H,o=table(4,{(0,1),(0,2),(1,2),(2,3)})
    assert [delta(H,tuple(int(i//2 in S) for i in range(8))) for S in [[0],[0,1],[0,3],[0,1,2],range(4)]]==[2988,2989,2972,2990,2974]
    rng=Random(812)
    for i in range(1000):
        x=[rng.randrange(20) for _ in range(8)]
        assert abs(delta(H,x))<=o+2
    print('All graphs on 2–4 vertices:',total,'nonempty subsets, plus 1000 weighted trials')
def parity():
    for r in range(2,12,2):
        for m in [r,r+1]:
            cols=[(1,)+u+(1,)*(m-r) for u in product((-1,1),repeat=r-1)]
            # Extra duplicate is of the first row. Only use full algorithm on modest sizes.
            U,V=([u for u in cols if prod(u)==y] for y in (1,-1))
            if r<=6:verify(U,V)
            assert countgap(U,V,range(r))==Q(comb(r-2,r//2-1),r)
    rng=Random(112)
    for _ in range(240):
        k=rng.randint(1,9);m=rng.randint(2,9)
        def draw():return [tuple(rng.choice((-1,1)) for i in range(m)) for j in range(k)]
        U=draw();V=draw();verify(U,V)
        verify(U,[tuple(-x for x in u) for u in U[::-1]])
    print('Shortest witness and reversal tests passed, alternating coefficient through order 10.')
if __name__=='__main__':parity();reduction()

