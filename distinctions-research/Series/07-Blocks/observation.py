"""Exact checks for polynomial evaluations, parity switching and the rank bound."""
from itertools import combinations, product
from math import comb
from collections import Counter
from blocks import rank

def binary_product(L,vectors,m):
    V=[]
    for v in vectors:
        if rank(V+[v])>len(V):V.append(v)
    span=[]
    for j in range(1,m+1):
        for S in combinations(V,j):
            b=(1<<L)-1
            for c in S:b&=c
            span.append(b)
    assert rank(span)==L
    assert L<=sum(comb(len(V),j) for j in range(1,m+1))
    return len(V)

def experiment(p,m,t,q):
    k=t*(m-1)+1
    assert k<=p
    P=list(product(range(p),repeat=m))
    if m==4: P=P[::p+1]  # Deterministic subset, cubics still present.
    L=len(P)
    E=[tuple(sum(u*j**r for r,u in enumerate(a))%p for j in range(k)) for a in P]
    W={(j,y):sum(1<<x for x,w in enumerate(E) if w[j]==y)
        for j in range(k) for y in range(p)}
    r=binary_product(L,list(W.values()),m)
    d=L*q
    H=(1<<(k-1))
    D=H*d
    rows=[[bytearray((D+7)//8) for _ in range(d)] for _ in range(2)]
    # Fixed small invertible blocks. All columns nonzero.
    R=[([1] if q==1 else ([1,3] if i%2 else [3,2])) for i in range(L)]
    assert all(rank(a)==q for a in R)
    for a in range(L):
        ell=[W[j,v] for j,v in enumerate(E[a])]
        for packet in combinations(ell,m):
            z=(1<<L)-1
            for u in packet:z&=u
            assert z==1<<a
        for mask in range(1<<k):
            parity=mask.bit_count()%2
            column=1<<a
            for j,g in enumerate(ell):
                if mask>>j&1:column^=g^(1<<a)
            assert column>>a&1
            if mask==0:assert column==1<<a
            for h in range(q):
                j=(a*H+mask//2)*q+h
                w=column
                while w:
                    x=(w&-w).bit_length()-1
                    w&=w-1
                    for b in range(q):
                        if R[x][b]>>h&1:rows[parity][x*q+b][j//8]|=1<<(j%8)
    hard,easy=([int.from_bytes(u,'little') for u in B] for B in rows)
    assert rank(hard)==d and rank(easy)<=q*r
    seen=0
    # The joint-one counts determine all observed binary patterns.
    def visit(i,order,left,right):
        nonlocal seen
        if order==t:return
        for j in range(i,d):
            a,b=left&hard[j],right&easy[j]
            assert a.bit_count()==b.bit_count()
            seen+=1
            visit(j+1,order+1,a,b)
    visit(0,0,(1<<D)-1,(1<<D)-1)
    assert seen==sum(comb(d,i) for i in range(1,t+1))
    print("p,m,t,q",(p,m,t,q),"core d,D",(d,D),"ranks (base,easy,hard)",(r,rank(easy),d),"moments",seen)
    return seen

if __name__=='__main__':
    print("No appended units in these rank calculations.")
    print("Verified projections",sum(experiment(*s) for s in [(5,2,4,2),(5,3,2,2),(7,3,3,1),(7,4,2,1)]))
