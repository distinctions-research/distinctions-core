"""Certificates and exhaustive classification for sections 2.3 through 2.7.
No solver dependencies. Coordinates and binary linear forms use bit masks.
"""
from pathlib import Path
import io,csv,sys
from itertools import product, permutations
from collections import Counter

# Diagonal maps for a diagonally corrected task at widths 2 and 3.
# The digit i is multiplication by i in GF(4) or GF(8).
even={
 (0,1,9,7):((0,2,3,2),(0,2,7,4)),
 (0,5,9,3):((0,2,2,2),(0,2,6,4)),
 (2,1,1,7):((2,3,2,0),(2,5,6,0)),
 (2,1,9,7):((2,3,2,3),(2,5,6,3)),
 (2,4,1,7):((2,2,2,0),(2,4,6,0)),
 (6,9,10,5):((2,2,3,3),None),
 (6,12,11,5):((2,2,2,2),None),
}
# Forms x,y,z,j in the entropy proof and three generators of a
# compatible 3-dimensional subspace on two copies.
half={
 (2,12,9,7):((1,4,5,13),(11,53,192)),
 (2,12,10,7):((1,4,6,14),(11,53,192)),
 (2,13,2,3):((1,4,5,2),(7,89,153)),
 (2,13,10,7):((1,4,6,14),(5,26,192)),
 (6,5,9,3):((1,2,8,7),(7,88,176)),
 (6,5,11,5):((1,2,3,7),(5,57,82)),
}
def span(X):
    S={0}
    for x in X:
        if x not in S:S |= {x^y for y in S}
    return S
def rank(X):
    return len(span(X)).bit_length()-1
def closure(A,*seeds):
    S=span(seeds)
    while True:
        n=len(S)
        for i,r in enumerate(A):
            if 1<<i in S and r not in S:S |= {y^r for y in S}
        if len(S)==n:return S
def forcing(A):
    # Minimum number of whole coordinates whose values force all words.
    for s in sorted(range(16),key=int.bit_count):
        if len(closure(A,*(1<<i for i in range(4) if s>>i&1)))==16:
            return s.bit_count()
def scalar(A):
    return min(rank([r^((d&(1<<i))) for i,r in enumerate(A)]) for d in range(16))
def canon(A):
    return min(tuple(sum(1<<i for i,k in enumerate(pi) if A[j]>>k&1)
                     for j in pi) for pi in permutations(range(4)))
def rank_code(A,m,d):
    order=1<<m
    modulus={2:7,3:11}[m]
    def mul(x,y):
        if not y:return 0
        t=x<<1
        return (x if y&1 else 0)^mul(t^modulus if t&order else t,y>>1)
    # Images of the basis vectors, with coordinate i in block i of m bits.
    return rank([sum(1<<(i*m+l) for i,r in enumerate(A) if r>>j&1)
                  ^(mul(1<<l,d[j])<<(j*m)) for j in range(4) for l in range(m)])
def allowed(A,B,t):
    # Paired input difference. A reader with equal local words needs equal answers.
    u,v=t&15,t>>4
    return all(((u|v)>>i)&1 or ((u&a).bit_count()%2==0 and (v&b).bit_count()%2==0)
               for i,(a,b) in enumerate(zip(A,B)))
def clique(A,B,k):
    # Normalize a candidate by translating one member to 0.
    S=[v for v in range(1,256) if allowed(A,B,v)]
    if len(S)<k-1:return False
    bits=sum(1<<x for x in S)
    forward={x:sum(1<<y for y in S if y>x and bits>>(x^y)&1) for x in S}
    def search(U,l):
        if l==0:return True
        while U.bit_count()>=l:
            x=(U&-U).bit_length()-1
            if search(U&forward[x],l-1):return True
            U &= U-1
        return False
    return search(bits,k-1)
def catalog(profiles):
    change=Counter()
    out=io.StringIO()
    writer=csv.writer(out,lineterminator=chr(10))
    writer.writerow(['a','b','c','d','type','B1','B2','B3','B4','B5','B6','rate'])
    for A,t in profiles.items():
        for i,j in permutations(range(4),2):
            B=list(A)
            B[i]^=1<<j
            change[t,profiles[tuple(B)]]+=1
        def cost(n):
            if t=='H':return (5*n+1)//2
            if t=='S':return 2*n+int(n==1)
            if t=='O':return 2*n+n%2
            return int(t)*n
        writer.writerow([*A,t,*(cost(n) for n in range(1,7)),cost(6)/6])
    path=Path(__file__).with_name('Four_reader_prices.csv')
    if '--export' in sys.argv:path.write_text(out.getvalue())
    assert path.read_text()==out.getvalue()
    assert len(list(csv.DictReader(path.read_text().splitlines())))==4096
    order='0123HSO'
    assert [[change[i,j] for j in order] for i in order]==[
        [0,12,0,0,0,0,0],[12,456,1512,0,0,0,0],[0,1512,19704,5904,1224,720,96],
        [0,0,5904,8520,360,240,24],[0,0,1224,360,96,0,48],[0,0,720,240,0,96,0],
        [0,0,96,24,48,0,0]]
    S=[A for A in profiles if profiles[A]=='S']
    O=[A for A in profiles if profiles[A]=='O']
    assert min(sum((x^y).bit_count() for x,y in zip(a,b)) for a in S for b in O)==3
    assert (0,5,9,3) in S and (14,5,9,3) in O
    print('Price catalog verified. All 49152 directed changes and 1232 distances between S and O.')
def main():
    for A,(d,e) in even.items():
        assert rank_code(A,2,d)==4
        if e is not None:assert rank_code(A,3,e)==6
    for A,((x,y,z,j),V) in half.items():
        assert j in closure(A,x) & closure(A,y)
        assert len(closure(A,x,y))==len(closure(A,z,j))==16
        assert rank(V)==3 and all(allowed(A,A,t) for t in span(V))
    profiles={}
    simple,counts,orbits={},Counter(),Counter()
    for A in product(*[[x for x in range(16) if not (x>>i&1)] for i in range(4)]):
        r=scalar(A)
        f=forcing(A)
        if f+r==4:
            profiles[A]=str(r)
            simple[A]=r
            counts['linear',r]+=1
        else:
            assert (r,f)==(3,2)
            C=canon(A)
            orbits[C]+=1
            assert C in half or C in even
            typ='half' if C in half else 'odd' if even[C][1] is None else 'one'
            profiles[A]=dict(half='H',odd='O',one='S')[typ]
            counts[typ]+=1
            assert all(any(not allowed(A,A,x) for x in span([u,v])) for u in range(1,16) for v in range(1,u))
    assert set(orbits)==set(even)|set(half)
    assert (len(simple),counts['half'],counts['one'],counts['odd'])==(3850,144,88,14)
    catalog(profiles)
    print('All 4096 off-diagonal patterns. Linear cases by rate:',[counts['linear',i] for i in range(4)])
    print('Half-integral rate:',counts['half'],'singleton penalty:',counts['one'],'odd penalty:',counts['odd'])
    print('Exceptional orbits:',len(orbits),'All closure, rank and subspace certificates passed.')
    num=Counter()
    for A,r in simple.items():
        if A[0]&2:continue
        B=(A[0]^2,)+A[1:]
        if simple.get(B)!=r:continue
        num[r]+=1
        assert not clique(A,B,1<<(9-2*r))
    print('One changed entry, normalized unordered pairs at equal linear prices:',sorted(num.items()))
    print('No compatible set reaches the required size for a one-bit saving.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    main()
