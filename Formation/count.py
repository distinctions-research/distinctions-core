"""Three white sites, exact rational bounds and finite Fock checks."""
from fractions import Fraction as F
from math import factorial as fac
import numpy as np
from itertools import combinations
from scipy.linalg import expm

def coefficients(d=10):
    w={(0,0):1}
    for m in range(d+1):
        yield [w.get((j,0),0) for j in range(3)]
        u={}
        for i,j in w:
            for dx,dy in [(0,0)]*3+[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]:
                u[i+dx,j+dy]=u.get((i+dx,j+dy),0)+w[i,j]
        w=u
def kernel(t):
    return [sum(F((-1)**m*q,fac(2*m))*t**(2*m) for m,q in enumerate(x)) for x in zip(*coefficients())]
def law(a,b,c):
    det=a**3-2*a*b*b+2*b*b*c-a*c*c
    both=(1-2*(a*a-b*b)**2+(a*a-c*c)**2)/4
    return both,(4*both-a*a+det*det)/8
def certified():
    a,b,c=kernel(F(1))
    tail=F(3**22,fac(22))
    assert F(104,10000)+tail<a<F(106,10000)-tail
    assert -F(2397,10000)+tail<b<-F(2395,10000)-tail
    assert abs(a)+tail+F(3,200)<F(26,1000)
    assert abs(b)+tail+F(3,200)<F(255,1000)
    v=F(255,1000)**4
    assert (1-2*v)/4>F(247,1000)
    assert (1-F(26,1000)**2-2*v)/8>F(123,1000)
    for base,margin,target in [(247,53,40),(123,9,250)]:
        assert F(base,1000)**2-F(9,100)**2/2>F(margin,1000)
        assert F(49,100)*F(margin,1000)>F(1,target)
    print('Honeycomb coefficients at u=1',*(round(float(x),10) for x in (a,b,c)))
    print('Single interval probabilities',*(round(float(x),10) for x in law(a,b,c)))
    print('Certified jitter and fractions 1/40 and 1/250.')
def exact():
    n=7
    A=np.zeros((n,n))
    for j in range(3):
        for i in (j,j+1):A[i,j+4]=1
    A-=A.T.copy()
    out=[]
    for t in [.45,.995,1.,1.005]:
        U=expm(t*A)
        values=np.zeros((2,1<<n))
        for q in range(n+1):
            sets=list(combinations(range(n),q))
            for x in sets:
                i=sum(1<<k for k in x)
                psum=0
                for y in sets:
                    j=sum(1<<k for k in y)
                    z=abs(np.linalg.det(U[np.ix_(y,x)]))**2
                    psum+=z
                    d=(i^j)>>4
                    if d in [2,5]:values[0,i]+=z
                    if d==2:values[1,i]+=z
                assert abs(psum-1)<2e-12
        t0=np.zeros(2)
        for mask in range(8):
            sites=[i+4 for i in range(3) if mask>>i&1]
            c=np.linalg.det(U[np.ix_(sites,sites)])**2
            s=(-1)**((mask>>1)&1)
            t0[1]+=s*c/8
            if len(sites)%2==0:t0[0]+=s*c/4
        assert max(abs(t0-values.mean(axis=1)))<2e-12
        out.append(values)
    assert np.max(abs(out[-1]-out[1]))<=.09
    print('Full Fock comparison passed for all 128 words at four dates.')
if __name__=='__main__':certified();exact()
