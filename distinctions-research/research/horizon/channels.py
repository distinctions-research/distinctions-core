"""Operator checks for the clock echo and sharp band examples."""
import numpy as np
from math import sin,sqrt,pi,factorial
from scipy.linalg import expm,norm
from scipy.integrate import quad
from world import f,d,h,lam,kap,sig,q
from functools import reduce
kron=lambda *a:reduce(np.kron,a)
I=np.eye(2);X=np.array([[0.,1.],[1.,0.]])
Z=np.diag([1.,-1.])
for k in range(1,65):
    j=np.arange(1,k+1)
    w=np.sqrt(j*(k+1-j))/2
    A=np.diag(w,1)-np.diag(w,-1)
    for t in [.1,1.,pi]:
        amp=expm(t*A)[0,-1]
        assert abs(amp-sin(t/2)**k)<3e-12
        assert abs(amp)<=np.prod(w*t)/factorial(k)+2e-12
    assert abs(np.prod(w)/factorial(k)-2.**-k)<1e-13
    if k<6:
        g=[kron(*([Z]*a+[X]+[I]*(k-a))) for a in range(k+1)]
        hs=[v/2*(np.eye(2**(k+1))+1j*u@v1) for v,u,v1 in zip(w,g,g[1:])]
        H=sum(hs);L=kron(*([I]*k+[Z]))
        for i,G in enumerate(hs):
            assert np.linalg.eigvalsh(G)[0]>-1e-10
            if i<k-1:assert norm(G@L-L@G)<1e-12
            if i>0:assert norm(G@g[0]-g[0]@G)<1e-12
            for J in hs[i+2:]:assert norm(G@J-J@G)<1e-11
        for t in [.7,pi]:
            U=expm(-1j*H*t)
            B=U.conj().T@g[0]@U
            assert norm(B-sum(a*b for a,b in zip(expm(t*A)[0],g)))<2e-12
            state=kron(*([np.array([1,0])]*k+[np.ones(2)/sqrt(2)]))
            assert abs(np.vdot(state,(B-L@B@L)@state).real/2-sin(t/2)**k)<2e-12
print("64 transfer profiles and five full matrix families passed")

for m in [1,2,5,10,50,200]:
    i=np.arange(m);p=np.sqrt((i+1)*(m-i))/2
    P=np.diag(p,1)+np.diag(p,-1)
    U=expm(-1j*.03*P);v=np.eye(m+1,dtype=complex)[0]
    y=np.array([f(2*np.arcsin(sqrt(j/m))) for j in range(m+1)])
    for r in range(105):
        t=r*.03;a=sin(t/2)**2
        dist=np.abs(v)**2
        assert abs(np.arange(m+1)@dist/m-a)<1e-12
        assert np.linalg.norm((y-f(t))*v)<=3*pi/sqrt(m)+1e-12
        v=U@v
    z=expm(-1j*pi*P)[:,0]
    assert abs(abs(z[-1])-1)<1e-12
print('Internal clock count and pulse bounds passed')
minus=np.array([0,1,-1,0])/sqrt(2);Q=np.outer(minus,minus)
u=np.array([np.exp(-1j*d),np.exp(1j*d)]*2)/2
Zs=kron(Z,I)
for n in [1,2,20,2000,1000000]:
    for s in [-1,1]:
        for t in np.linspace(0,pi,81):
            a=quad(f,0,t,points=[x for x in (h,2*h) if x<t])[0]
            g=quad(lambda v:v*f(v),0,t,points=[x for x in (h,2*h) if x<t])[0]
            w=expm(-1j*lam*a*(Q-q*np.eye(4))/sqrt(n))@u
            V=expm(1j*s*Zs*t/sqrt(n))
            R=V@Q@V.conj().T-Q+np.eye(4)*s*kap*t/sqrt(n)
            r=np.linalg.norm(R@w)**2+(n-1)*abs(np.vdot(w,R@w))**2
            assert sqrt(r)<=(t*(1+lam*h)+t*t)/sqrt(n)+1e-10
            if t>=2*h:assert abs(np.exp(1j*s*lam*kap*g)+1j*s)<1e-11
print("810 coherent pulse residuals and signs passed")

def finite_clock(m,n,s):
    # One clock sign. The other is conjugate by parity of clock count.
    def collective(B):
        return sum(kron(np.eye(4**j),B,np.eye(4**(n-1-j))) for j in range(n))
    J=collective(Zs)
    M=collective(Q)
    i=np.arange(m);p=np.sqrt((i+1)*(m-i))/2
    P=np.diag(p,1)+np.diag(p,-1)
    F=np.diag([f(2*np.arcsin(sqrt(j/m))) for j in range(m+1)])
    unit=np.eye(4**n);B=s*kron(np.eye(m+1),J)/sqrt(n)+kron(P,unit)
    A=B+lam*kron(F,M-n*q*unit)/sqrt(n)
    psi=kron(np.eye(m+1)[:,0],*([u]*n))
    v=expm(-1j*pi*B)@psi;w=expm(-1j*pi*A)@psi
    v=v.reshape(m+1,-1);w=w.reshape(m+1,-1)
    ix=8*np.arange(m+1)>=7*m
    succ=np.linalg.norm((v+1j*s*w)[ix])**2/4
    assert 0<=succ<1+1e-9
    return succ
print('Small autonomous experiments outside the asymptotic regime. Joint probability of copying and correct bit')
for n in (1,2):
    for m in [4,8,12]:
        print(n,m,*[round(finite_clock(m,n,s),7) for s in [-1,1]])
