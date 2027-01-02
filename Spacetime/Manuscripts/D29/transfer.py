"""D29. Complete races, claimant transport and determinant return. Python 3.10+."""
from itertools import product, permutations
from fractions import Fraction as F
from collections import Counter
from math import factorial
def torus(*dims):
    V=list(product(*(range(i)for i in dims)))
    return {x:{x[:j]+((x[j]+s)%n,)+x[j+1:] for j,n in enumerate(dims)
               for s in [-1,1]} for x in V}
def offset(m,S):
    return {i:{m+(i+s)%m if i<m else (i-s)%m for s in S} for i in range(2*m)}
def product_foil():
    B=offset(7,[0,1,3])
    return {(x,i):{(y,i)for y in B[x]}|{(x,i^j)for j in (1,2,4)}
            for x in B for i in range(8)}
def glued():
    n=31
    D=(0,1,3,8,12,18)
    sites=[set()for _ in range(2*n)]
    for i in range(n):
        for k,d in enumerate(D):
            sites[i].add(6*i+k)
            sites[n+(i+d)%n].add(6*i+k)
    G={i:set()for i in range(6*n)}
    for c in sites:
        for x in c:
            G[x]|={y for y in c if (x%6<3)!=(y%6<3)}
    return G

def races(G,x,a):
    """All terminal maximal matching outcomes. Return None if one stalls."""
    U,V=G[x]-{a},G[a]-{x}
    # Enumerate only genuinely maximal sets. In these finite examples all
    # crossed supports are matchings or unions of tiny complete components.
    edges={(u,v) for u in U for v in V if v in G[u]}
    rows=sorted(U)
    out=[]
    def match(idx,used,d):
        if idx==len(rows):
            if any(i not in d and j not in used for i,j in edges):return
            if len(U)-len(d)!=1 or len(V)-len(d)!=1:
                out.append(None);return
            u,=U-set(d)
            v,=V-used
            f={**d,u:x,a:v}
            assert set(f)==G[x] and set(f.values())==G[a]
            out.append(f)
            return
        u=rows[idx]
        # A permanent deletion is possible only when all its neighbors
        # already fired or can be consumed by a later row.
        if all(v in used or any((w,v)in edges for w in rows[idx+1:]) for i,v in edges if i==u):
            match(idx+1,used,d)
        for i,v in edges:
            if i==u and v not in used:
                d[i]=v
                match(idx+1,used|{v},d)
                del d[i]
    match(0,set(),{})
    assert out
    return out
def test(name,G):
    good={}
    cnt=Counter()
    for x in G:
        for a in G[x]:
            R=races(G,x,a)
            if None in R:cnt['bad race']+=1
            else:good[x,a]=R
    D=Counter()
    witness=None
    for x in G:
        L={a:{b for b in G[x] if a!=b and len(G[a]&G[b])>=2} for a in G[x]}
        for a in G[x]:
            for b in L[a]:
                C=L[a]&L[b]
                D[len(C)]+=1
                for z in G[a]&G[b]-{x}:
                    sq=((x,a),(a,z),(z,b),(b,x))
                    if not all(e in good for e in sq):continue
                    for c in C:
                        for maps in product(*(good[e]for e in sq)):
                            path=[c]
                            for f in maps:path.append(f[path[-1]])
                            cnt['all']+=1
                            if path[-1]!=c:
                                cnt['moved']+=1
                                w=(x,a,z,b,*path)
                                if witness is None or w<witness:witness=w
    print(name,'sites',len(G),'bad directed edges',cnt['bad race'],'of',sum(map(len,G.values())))
    print('common claimants at ordered linked pairs',sorted(D.items()))
    print('lost claimant loops on four safe edges',cnt['moved'],'of',cnt['all'])
    if witness:print('first failing square and actual arm path',witness[:4],witness[4:])
    return cnt,D
def determinant(d):
    terms=list(permutations(range(d)))
    def parity(p):return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
    # The fourth leg leaves and is replaced by basis input j. Project
    # onto the original determinant. Retain the lost leg as output i.
    B=[[sum(parity(p)*parity(p[:-1]+(j,))for p in terms if p[-1]==i and j not in p[:-1])
        for j in range(d)]for i in range(d)]
    assert B==[[factorial(d-1)*(i==j)for j in range(d)]for i in range(d)]
    # Direct contraction on matrix units of arbitrary input density.
    for j,k in product(range(d),repeat=2):
        assert F(sum(r[j]*r[k]for r in B),factorial(d)**2)==F(int(j==k),d*d)
    print('determinant',d,'replacement success',F(1,d*d))
if __name__=='__main__':
    determinant(4)
    grid,D=test('grid',torus(8,8,8))
    assert not grid['bad race'] and grid['all'] and not grid['moved'] and set(D)=={2}
    twist,D=test('twist',offset(19,[0,1,2,4,7,12]))
    assert not twist['bad race'] and twist['moved'] and set(D)=={2}
    plane,D=test('plane',torus(8,8))
    assert not plane['bad race'] and not plane['all'] and set(D)=={0}
    four,D=test('four-dimensional',torus(6,6,6,6))
    assert not four['bad race'] and four['all'] and not four['moved'] and set(D)=={4}
    for name,G in [('product',product_foil()),('glued',glued())]:
        b,D=test(name,G)
        assert b['bad race']==sum(map(len,G.values()))
    print('PASS')
