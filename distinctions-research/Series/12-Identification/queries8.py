"""Finite checks of moment separation, Parseval and the pattern matrix argument."""
from itertools import product, combinations
from math import prod,comb
from fractions import Fraction as F
from collections import Counter
def cube(r):return list(product((-1,1),repeat=r))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
for r in range(2,14,2):
    a=F(comb(r-2,r//2-1),r*2**(r-1))
    assert abs(sum(abs(sum(y))*prod(y) for y in cube(r)))==a*2*r*2**r
for m in range(2,7):
    X=cube(m)
    for p in [list(range(m)),[1]*m,[2**i for i in range(m)]]:
        h=[abs(dot(p,x)) for x in X]
        coeff=[sum(q*prod(z[j] for j in S) for z,q in zip(X,h))
               for r in range(m+1) for S in combinations(range(m),r)]
        assert sum(k*k for k in coeff)==len(X)*sum(v*v for v in h)
# Orthogonality of the row and column factors of the signed pattern matrix
for b,M in [(2,3),(3,2),(4,2)]:
    rows=list(product(product(range(M),repeat=b),cube(b)))
    cols=cube(b*M)
    U=[];V=[]
    for r in range(2,b+1):
        for S in combinations(range(b),r):
            for j in product(range(M),repeat=r):
                u=[prod(v[i] for i in S) if tuple(s[i] for i in S)==j else 0 for s,v in rows]
                w=[prod(x[i*M+k] for i,k in zip(S,j)) for x in cols]
                assert dot(u,u)*M**r==len(rows) and dot(w,w)==len(cols)
                assert all(dot(u,a)==0 for a in U) and all(dot(w,c)==0 for c in V)
                U.append(u);V.append(w)
    print('Pattern matrix',len(rows),'by',len(cols),len(U),'orthogonal components at degrees >= 2')
# Restricting parity alternatives to any proper subset preserves multiplicities.
for h in range(2,9):
    for i in range(h):
        assert Counter(y[:i]+y[i+1:] for y in cube(h) if prod(y)>0)==Counter(y[:i]+y[i+1:] for y in cube(h) if prod(y)<0)
print('Exact parity gaps through 12, Parseval through 6 and deletion checks through 8 passed.')

