"""Check the affine edge list, both linear entropy codes, and the transfer identities."""
import csv,io,sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
sys.path.insert(0,str(Path(__file__).parent/'previous'))
from entropy7 import graph,score
P,Qz,Qx=graph(0,0),graph(1,0),graph(0,1)
s=io.StringIO()
out=csv.writer(s,lineterminator='\n')
out.writerow(['from','to','z0x0','z1x0','z0x1','return_edge'])
for a,b in sorted(P):
    out.writerow([a,b,*(G[a,b][0] for G in [P,Qz,Qx]),P[a,b][1]])
f=Path(__file__).with_name('Boundary.csv')
if '--export' in sys.argv:f.write_text(s.getvalue())
assert f.read_text()==s.getvalue()
def rank(rows):
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()
            if i not in piv:
                piv[i]=v;break
            v^=piv[i]
    return len(piv)
def test(base,z,x):
    assert 0<=z<=base and 2*z<=x
    def bits(i,j):return [1<<k for k in range(i,j)]
    c=3*base-z
    W=bits(0,c);U=bits(c,c+z);V=bits(c+z,c+2*z);X=bits(c+2*z,c+2*z+x)
    R={'A':W+U,'B':W+V,'C':W[:2*base]+X,'D':W[c-2*base:]+[a^b for a,b in zip(X,U+V+[0]*(x-2*z))]}
    h={'A':3*base,'B':3*base,'C':2*base+x,'D':2*base+x,'AB':3*base+z}
    for n in range(1,5):
        for S in combinations(R,n):
            v=h.get(''.join(S),3*base+x+(z if n>2 or S==('C','D') else 0))
            assert rank(sum((R[q] for q in S),[]))==v
test(0,0,1)
ct=0
for b in range(1,13):
    for z in range(b+1):
        for x in range(2*z,2*z+4):test(b,z,x);ct+=1
for i in range(11):
    z=Q(i,10)
    for j in range(31):
        x=Q(j,10);G=graph(z,x)
        assert score(G)==(2*z-x,0)
        assert sum(v for v,r in G.values())==240+34*z+43*x
        assert sum(v*r for v,r in G.values())==30+5*z+5*x
        for e in G:assert G[e][0]==P[e][0]+z*(Qz[e][0]-P[e][0])+x*(Qx[e][0]-P[e][0])
        if z<1 and 0<2*z-x<=2*z/3:
            l=min(1-z,Q(1,2));y=2*z-x
            t=y/(2*l);u=(z-3*y/2)/(1-l)
            assert 0<=u<=1 and (3*l*t+(1-l)*u,4*l*t+2*(1-l)*u)==(z,x)
print('All 15 ranks checked in',ct+1,'codes. Edge counts and scores checked at 341 rational points.')

