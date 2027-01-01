"""Mixture determinant, partial record loss, interval coefficients."""
import numpy as np
from fractions import Fraction as Q
from scipy.linalg import expm
from scipy.special import gamma
from scipy.stats import binom
def checks():
    A=np.array([[0,1],[1,0]]); B=np.diag([1,-1])
    C=np.array([[0,-1j],[1j,0]]);p=.4;q=1-p
    for s in [.3,.1,.03,.01]:
        a=expm(1j*s*A);b=expm(1j*s*B)
        def matrix(u):
            R=[A,B,C]
            return np.array([[(x@u@y@u.conj().T).trace().real/2 for y in R] for x in R])
        M=p*matrix(a@b)+q*matrix(b@a)
        V=1-4*p*q*(1-(1-2*np.sin(s)**4)**2)
        assert abs(np.linalg.det(M)-V)<2e-14
        e=(1-np.sqrt(V))/2
        print('Order test: s, V, error/leading term',s,V,e/(4*p*q*s**4))
    for N in [10,40,100]:
        x=np.arange(N+1)
        for r in [.05,.2,.5,.9]:
            # Marks with probability r of an explicit erasure, otherwise exact.
            for k in [1,4,7]:
                tv=0
                for j,mass in enumerate(binom.pmf(x,N,r)):
                    f=binom.pmf(np.arange(j+1),j,.5)
                    tv+=mass*abs(np.pad(f,(k,0))-np.pad(f,(0,k))).sum()/2
                v=N*r/4
                assert 1-8*v/k**2-1e-12<=tv<=1/v+k*np.sqrt(np.pi)/(2*np.sqrt(v))+1e-12
    print('36 marked transcript tests passed.')
    def coeff(n):
        P=gamma(n+1)*gamma(n/2)/(2*gamma(1.5*n))
        T=n*gamma(n)**2/gamma(2*n)*P
        Q0=T/(3*P)
        b=lambda j: n*j/12/((j+1)*n+2)-n*j/12/(2*n+2)
        w=3*(3*n+2)/(8*(2*n+1))
        return 6*Q0*(b(3)-w*b(2))/(P*b(2)),T*b(3)/(P*b(2))
    for n in range(3,43):
        r,t=coeff(n)
        assert abs(coeff(n+2)[0]/r-3*(3*n+4)*(3*n+8)/(16*(2*n+3)*(2*n+5)))<1e-11
        if n<=5:print('n, r, t',n,Q(float(r)).limit_denominator(),Q(float(t)).limit_denominator())
    n=4
    P=Q(1,10);T=P*Q(1,35);F=2*T/P
    a=lambda j:Q(-n*j,12*(j*n+2)*((j+1)*n+2))
    B2=Q(n*2,12*(3*n+2))-Q(2*n,12*(2*n+2))
    A2=a(2)-2*a(1);A3=a(3)-3*a(1)
    v=Q(3*(n+1),2*(3*n+2));j=Q(3*n,8*(3*n+2)*(2*n+1))
    print('4D constant, scalar coefficient',1-P+F,-P*A2+F*(A3-v*A2-j*B2))
    assert 1-P+F==Q(67,70) and -P*A2+F*(A3-v*A2-j*B2)==-Q(1,11025)
if __name__=='__main__':checks()
