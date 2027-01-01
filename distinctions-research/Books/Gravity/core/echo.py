"""Checks of the order-erasure laws and pooling test, §§39–42."""
import numpy as np
from scipy.stats import binom
from scipy.linalg import expm
import sympy as sy
from math import sqrt
def check_tv():
    for n in (5,10,50,200,1000,10000):
        for p in (.2,.5,.71):
            w=binom.pmf(np.arange(n+1),n,p)
            for k in (1,2,5,100):
                variation=abs(np.pad(w,(0,k))-np.pad(w,(k,0))).sum()/2
                assert variation<k*w.max()+1e-12
                if k==1:assert abs(variation-w.max())<1e-12
                # Nonlinear map of a circle, a rotation in nonuniform coordinates
                # f(z)=z+0.2 sin z. Binomial orbit projected onto 23 display bins.
                a=np.arange(n+1+k)*.013
                idx=(23*((a+.2*np.sin(a))%(2*np.pi))/(2*np.pi)).astype(int)
                d=np.bincount(idx,np.pad(w,(0,k))-np.pad(w,(k,0)),minlength=23)
                assert abs(d).sum()/2<=variation+1.e-12
    for h in (1/4,1/8,1/16,1/32):
        k=round(1/h**2);n=k**3
        print('fixed-separation binomial TV bound',h,k*binom.pmf(n//2,n,.5))
def basis(d):
    B=[]
    E=np.eye(d, dtype=complex)
    for j in range(d):
        for k in range(j):
            a=np.outer(E[j],E[k])/sqrt(2)
            B.extend([a+a.T,1j*(a-a.T)])
        if j:
            r=np.zeros(d)
            r[:j]=1;r[j]=-j
            B.append(np.diag(r/np.linalg.norm(r)))
    return np.array(B)
def quantum():
    rng=np.random.default_rng(90923)
    for d in range(2,8):
        def herm():
            A=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            return (A+A.T.conj())/2
        for _ in range(10):
            U,V=expm(1j*herm()),expm(1j*herm())
            p=rng.uniform(.13,.87)
            B=basis(d)
            Y=p*(U@B@U.T.conj())+(1-p)*(V@B@V.T.conj())
            T=np.einsum('ijk,nkj->in',B,Y)
            assert np.max(abs(T.imag))<1e-12
            theta=np.angle(np.linalg.eigvals(U.T.conj()@V))
            det=np.prod([1-4*p*(1-p)*np.sin((a-b)/2)**2 for j,a in enumerate(theta) for b in theta[:j]])
            assert abs(np.linalg.det(T.real)-det)<1.e-12
            F=herm()
            ev=np.linalg.eigvalsh(F)
            s=.004
            eps=np.array([4*p*(1-p)*np.sin(s*s*(a-b)/2)**2 for j,a in enumerate(ev) for b in ev[:j]])
            L=sum(np.log1p(-eps))/s**4
            assert abs(L+p*(1-p)*d*sum((ev-ev.mean())**2))<2.e-6
    print("60 exact-formula volume comparisons and leading defects passed.")
def pooling():
    x,y=sy.symbols('x y')
    assert sy.simplify((1-(1-x)-(2*x-y)/15)/525-(13*x+y)/7875)==0
    # The flat three-chain probability relative to a pair.
    n=sy.Symbol('n',positive=True)
    P=sy.gamma(n+1)*sy.gamma(n/2)/(2*sy.gamma(3*n/2))
    Q=sy.gamma(n)*sy.gamma(n+1)/(3*sy.gamma(2*n))
    beta=lambda k: n*k/(12*((k+1)*n+2))
    assert sy.simplify(3*Q*(beta(3)-3*beta(1))/(beta(2)-2*beta(1))-n*sy.gamma(n)**2/sy.gamma(2*n)*3*(3*n+2)/(4*n+2))==0
    print("Common receipt discount test and chain factor passed.")
if __name__=='__main__':
    pooling();check_tv();quantum()
