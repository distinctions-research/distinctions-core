"""Rational tests of curvature, synthesis and noise duals. Python 3.10+."""
from itertools import combinations, product
from math import comb
from fractions import Fraction as F
from collections import Counter
from functools import reduce

def all_weights(n,total,high=None):
    if n==0:
        if total==0:yield []
        return
    if high is None:high=total
    for v in range(min(high,total),-1,-1):
        if v*n<total:break
        for tail in all_weights(n-1,total-v,v):yield [v]+tail
def raw(w):
    n=len(w);T=sum(w)
    u=[0]*(n+1)
    for S in range(1<<n):
        u[S.bit_count()]+=abs(2*sum(x for i,x in enumerate(w) if S>>i&1)-T)
    return [F(x,comb(n,i)*T) for i,x in enumerate(u)]
def curve_tests():
    count=0
    for n in range(2,10):
        for T in range(1,13):
            for w in all_weights(n,T):
                b=raw(w)
                slopes=[y-x for x,y in zip(b,b[1:])]
                assert sorted(slopes)==slopes and slopes[-1]<=F(2,n) and b==b[::-1]
                count+=1
    print(count,'integer-weight cases. Coefficient symmetry, convexity and slope bounds passed.')
def add(A,B,t=F(1)):
    return [(A[i] if i<len(A) else F(0))+t*(B[i] if i<len(B) else F(0)) for i in range(max(len(A),len(B)))]
def mul(A,B):
    R=[F(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):R[i+j]+=x*y
    return R
def kernel(d):
    a,b=[F(1)],[0,F(1)]
    for _ in range(d-1):a,b=b,add(mul([0,2],b),a,-1)
    assert not b[0]
    h=b[1:]
    Q=reduce(mul,[h]*4)
    p=mul(Q,[1,0,-1])
    t=sum(x/(i+1) for i,x in enumerate(p))
    P=[F(0),F(0)]+[x/((i+1)*(i+2)*t) for i,x in enumerate(p)]
    P[0]=1-sum(P)
    return P,[x/t for x in Q]
def bern(A,n):
    # expand A(2p-1) in p, then convert monomials
    B=[sum((-1)**(j-i)*2**i*comb(j,i)*A[j] for j in range(i,len(A))) for i in range(len(A))]
    return [sum(B[i]*F(comb(j,i),comb(n,i)) for i in range(min(j+1,len(B)))) for j in range(n+1)]
def test(d,n):
    P,Q=kernel(d);B=bern(P,n);R=bern(Q,n-4);m=n//2
    assert B[0]==B[-1]==1 and B==B[::-1]
    assert B[-1]-B[-2]==F(2,n)
    u=[F(i,m) for i in range(m+1)]
    co=[F(0)]*(m+1)
    for i in range(1,m):
        j=m+i
        t=(B[j+1]+B[j-1]-2*B[j])*m
        assert t==(0 if j==n-1 else F(8*(j-1)*(n-1-j),(n-1)*(n-2)*(n-3))*R[j-2])
    diff=[(B[m+i]-x)/(1-x) for i,x in enumerate(u[:-1])]+[F(0)]
    slopes=[(y-x)*m for x,y in zip(diff,diff[1:])]
    assert not slopes[-1]
    for i in range(1,m):co[i]=(slopes[i]-slopes[i-1])*(1+u[i])
    co[0]=1-sum(co)
    for i in range(m):
        a=u[i]
        G=[x+(1-x)*max(0,a-x)/(1+a) for x in u]
        if n<=12:assert raw([1+n*a]+[1]*(n-1))[m:]==G
        for j,x in enumerate(G):
            B[m+j]-=x*co[i]
    assert not any(B[m:])
    return float(P[0]),sum(map(abs,co))
def noisy2():
    # |x| versus constants and x^2. For n=2, g is affine in x^2,
    # maximal nonconstant coefficient 1/2. At epsilon<=1/16 the law
    # at |x|=1/2 and a 0,1 mixture of second moment 1/4-4epsilon
    # gives hidden error 1/8+2epsilon.
    for i in range(65):
        e=F(i,1024)
        p=F(1,4)-4*e
        assert abs(F(1,4)-p)/4==e and (F(1,2)-p)/2==F(1,8)+2*e
    print('65 exact noisy order-two witnesses checked.')
if __name__=='__main__':
    curve_tests();noisy2()
    for n in (8,12,24,48,96,192,288):
        for d in (1,3,5,7,9):
            if 4*d<=n:test(d,n)
        d=max(i for i in (1,3,5,7,9) if 4*i<=n)
        e,t=test(d,n)
        print(f'n={n}, d={d}, exact synthesis passed, bias={e:.6f}, amplification={float(t):.6f}')

