"""Finite checks for the metric operator theorem. Requires standard Python only."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as cr, product
import math

p = 1009
assert all(p % d for d in range(2, math.isqrt(p)+1))

def rank(rows):
    pivots = {}
    for row in rows:
        row = [int(x) % p if not isinstance(x,F) else
               x.numerator*pow(x.denominator,-1,p)%p for x in row]
        for i,r in enumerate(row):
            if r == 0:
                continue
            if i not in pivots:
                a = pow(r,-1,p)
                pivots[i] = [(a*x)%p for x in row]
                break
            row[:] = [(x-r*y)%p for x,y in zip(row,pivots[i])]
    return len(pivots)

def sym(k,l,pairs):
    return [(k[i]*l[j]+k[j]*l[i]) for i,j in pairs]
def wedge(k,l):
    return [k[i]*l[j]-k[j]*l[i] for i,j in pairs]
def outer(x,y):
    return [u*v for u in x for v in y]

pairs = list(combinations(range(4),2))
squares = list(cr(range(4),2))
curvs = list(cr(range(6),2))
# Bianchi reads R_01,23 - R_02,13 + R_03,12 = 0.
curvs.remove((2,3))
unit = [[int(i==j) for j in range(4)] for i in range(4)]
triples = [(-1,0,-1),(0,1,1),(-1,-1,1),(0,-1,1),(1,1,-1),
           (-1,1,0),(0,-1,-1),(-1,0,1),(0,1,-1),(1,1,1)]

def rays(k):
    represent = [j for j in range(4) if j != next(i for i,v in enumerate(k) if v)]
    return [sym(wedge(k,unit[i]),wedge(k,unit[j]),curvs) for i,j in cr(represent,2)]
def restrictions(k):
    # sym(k,e_i) gives dual coordinates of contraction with k, for output
    # variables scaled by two on off-diagonal entries relative to diagonals.
    return [outer(sym(k,e,squares),c) for e in unit for c in rays(k)]
for k0 in [1,2]:
    ks = [(k0,*t) for t in triples]
    assert all(sum(x*x for x in k[1:]) < 4 if k0==2 else
               sum(x*x for x in k[1:]) > 1 for k in ks)
    m = [r for k in ks for r in restrictions(k)]
    assert len(m)==240 and len(m[0])==200 and rank(m)==190
    assert rank([r for k in ks for r in rays(k)])==20
    # All balance rows lie in the span of the 20 evaluations for a cubic.
    # Independently check with many integer directions.
    other = [r for k in product(range(-1,2),repeat=4) if any(k) for r in restrictions(k)]
    assert rank(m+other)==190
    print('k0 =',k0,'rank 190 mod',p,'and curvature span 20')

mom = [[F(x) for x in v] for v in
       [(F(17,8),F(15,8),0,0),(1,0,0,0),
        (F(25,16),F(15,16),F(3,4),0),(F(25,16),F(15,16),-F(3,4),0)]]
for v in mom:
    assert v[0]**2-sum(x*x for x in v[1:])==1
def contrast(z):
    return z[2]+z[3]-z[0]-z[1]
assert all(contrast(col)==0 for col in zip(*mom))
def delta(i,j):
    return contrast([v[i]*v[j]/v[0] for v in mom])
diag = [delta(i,i) for i in (1,2,3)]
assert diag==[-F(9,17),F(18,25),0] and sum(diag)==F(81,425)
assert all(delta(i,j)==0 for i,j in squares if i==0 or i!=j)
rows=[]
for turn in range(3):
    for rot in (False,True):
        a,b,_=diag
        mat=[[a,0,0],[0,b,0],[0,0,0]] if not rot else [
            [(a+b)/2,(a-b)/2,0],[(a-b)/2,(a+b)/2,0],[0,0,0]]
        rows.append([mat[(i-turn)%3][(j-turn)%3] for i,j in cr(range(3),2)])
assert rank(rows)==6
print('Unit masses, total four-momentum, spatial flux contrast',diag,'rank 6')
vs = [(0,0,0)]+[tuple(s if j==i else 0 for j in range(3)) for i in range(3) for s in (-1,1)]
vs += [(1,1,0),(0,1,1),(1,0,1)]
v4 = [(2,*v) for v in vs]
assert rank([sym(v,v,squares) for v in v4])==10
assert rank(v4[:7])==4
print('Ten timelike velocity rays span stress and four independent constraint rows.')
