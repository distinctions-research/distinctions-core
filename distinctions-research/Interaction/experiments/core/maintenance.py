"""Frozen and running calibration. Dense finite Liouville solves for small worlds."""
import numpy as np
from scipy.linalg import expm
from math import pi
delta=1/8
def pars(phi):
    theta=-np.arcsin(delta*np.sin(phi))
    v=np.cos(theta)+3*delta*np.cos(phi)
    flux=phi-3*theta
    c=1/16+delta**2/4-delta*np.cos(flux)/4
    return theta,v,c
def infer(c):
    target=np.arccos(np.clip((1/16+delta**2/4-c)*4/delta,-1,1))
    lo,hi=np.zeros_like(target),np.zeros_like(target)+np.pi
    for _ in range(56):
        t=(lo+hi)/2
        lt=t+3*np.arcsin(delta*np.sin(t))<target
        lo=np.where(lt,t,lo);hi=np.where(lt,hi,t)
    return 1/pars((hi+lo)/2)[1]
def chain(phi,n=12):
    t=pars(phi)[0]
    shift=np.roll(np.eye(n),1,axis=1)
    a=(np.exp(1j*t)*shift+delta*np.exp(1j*phi)*np.linalg.matrix_power(shift,3))/(2j)
    return a+a.conj().T
def diamond(phi):
    H=np.zeros((4,4),complex)
    H[0,1:3]=1;H[1,3]=1;H[2,3]=np.exp(1j*phi)
    return H+H.conj().T
def hs2(A):return np.vdot(A,A).real/A.shape[0]
def liouville(H,u,lam):
    """Rate by full Poisson equation, one phase authority per vertex."""
    n=len(H);I=np.eye(n);R=2*(1-I)
    A=1j*(np.kron(H,I)-np.kron(I,H.T))
    U=np.diag(u)
    star=(H@U+U@H)/2
    M=np.diag((lam*R).ravel())-A
    K=np.linalg.lstsq(M,(lam*R*star).ravel(),rcond=2e-14)[0].reshape(n,n)
    assert np.linalg.norm(M@K.ravel()-(lam*R*star).ravel())<1e-8
    value=0
    for i in range(n):
        p=np.zeros(n);p[i]=1
        value+=hs2((u[i]*H-K)*np.abs(p[:,None]-p[None,:]))
    S=hs2(H@U-U@H)/2
    C=hs2(H@H@U-U@H@H)/8
    assert abs(value-S-2*hs2((1-I)*(K-star)))<1e-10
    return value,S,C
def check():
    rng=np.random.default_rng(29013)
    for H in [diamond(pi),diamond(0),diamond(1.3),chain(0),chain(pi/3),chain(pi)]:
        n=len(H);u=rng.normal(size=n);err=[]
        for lam in (30,60,120,240):
            value,S,C=liouville(H,u,lam)
            err.append(abs(lam**2*(value-S)-C))
        if C>1e-10:
            assert err[-1]<5e-4*C and err[-1]<.03*err[0]
        else:assert max(err)<1e-9
        print('n',n,'fast',round(S,6),'second',round(C,6),'error at 240',err[-1])
    for p in (0,.45,1.1,2.34,pi):
        H=chain(p)
        n=len(H);i,j=0,2
        C=lambda u:hs2((H@H)*(u[:,None]-u[None,:]))/8
        U,V=np.eye(n)[[i,j]]
        c=2*n*(C(U)+C(V)-C(U+V))
        assert abs(c-pars(p)[2])<1e-13
        assert abs(infer(c)-1/pars(p)[1])<1e-12
        vals=[]
        for lam in (45,90):
            def approx(u):
                v,s,_=liouville(H,u,lam)
                return lam*lam*(v-s)
            vals.append(2*n*(approx(U)+approx(V)-approx(U+V)))
        estimate=(4*vals[1]-vals[0])/3
        assert abs(estimate-c)<5e-7
        print('phi',round(p,4),'exact two-hop',round(c,8),'estimated',round(estimate,8),'b',round(infer(estimate),7))
    assert abs(expm(-1j*diamond(0)*pi/2)[0,3])>1-1e-13
    for t in np.linspace(0,11,140):assert abs(expm(-1j*diamond(pi)*t)[0,3])<1e-13
    t=np.linspace(.001,pi-.001,1001)
    assert np.max(abs(infer(pars(t)[2])-1/pars(t)[1]))<1e-12
    print('Diamond and two-step cost inversion passed.')
if __name__=='__main__': check()
