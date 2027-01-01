"""Independent matrix checks for the random passive work reduction and propagation."""
import numpy as np
from itertools import product
from scipy.linalg import expm, norm
from math import pi,sqrt,factorial
rng=np.random.default_rng(42605)
def hmat(n):
    v=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));return (v+v.conj().T)/(3*sqrt(n))
def hs2(H):
    return norm(H)**2/len(H)
def bracket(H,G):return H@G-G@H
def evolve(A,B,t):
    E=expm(1j*A*t);return E@B@E.conj().T
def avg(X):return np.trace(X).real/len(X)
for k in range(2,7):
    n=5; I=np.eye(n);h=[hmat(n) for _ in range(k)]
    scores=[];goals=[]
    for marks in product([0,1],repeat=k):
        ix=[j for j in range(k) if marks[j]]
        jx=[j for j in range(k) if not any(marks[max(0,j-1):j+2])]
        if not ix or not jx:continue
        goals.append(sum(hs2(bracket(h[i],h[j])) for i in ix for j in jx))
        row=[]
        for signs in product([-1,1],repeat=len(ix+jx)):
            A=sum(s*h[i] for i,s in zip(ix,signs))
            B=sum(s*h[j] for j,s in zip(jx,signs[len(ix):]))
            b=.5/(1+norm(A,2))
            t=pi/(1+2*norm(B,2));U=expm(-1j*t*B)
            w=avg((I-b*(A-avg(A)*I))@(U.conj().T@A@U-A))
            assert abs(2*w/b-hs2(bracket(A,U)))<1e-10
            e=hs2(bracket(A,B)); row.append(e)
            assert 4/pi**2*e-1e-10<=2*w/(t*t*b)<=e+1e-10
        scores.append(np.mean(row))
    assert np.allclose(scores,goals)
    s=sum(scores)/2**k
    assert 16*s+1e-10>=sum(hs2(bracket(h[i],h[j])) for i,j in product(range(k),repeat=2) if abs(i-j)>1)
print("Signed work identities for every assignment of two to six bands passed")
for k in range(2,8):
    for eps in (0.,1.e-7,.02):
        n=k+1
        # One-particle bands. Errors confined to interior, preserving port tests.
        h=[]
        for i in range(k):
            H=np.zeros((n,n),complex);H[i:i+2,i:i+2]=hmat(2)
            H[1:k,1:k]+=eps*hmat(k-1)
            h.append(H)
        U=np.eye(n);U[0,0]=-1
        B=np.eye(n);B[-1,-1]=-1
        w=np.array([np.ptp(np.linalg.eigvalsh(a)) for a in h])
        leak=sqrt(sum(hs2(bracket(h[i],h[j])) for i,j in product(range(k),repeat=2) if i+1<j))
        for t in [.01,.1,.4]:
            Bt=evolve(sum(h),B,t)
            val=norm(Bt-U@Bt@U,2)/2
            assert val<=t**k*np.prod(w)/factorial(k)+sqrt(n)*leak*t*t*sqrt(k)*np.exp(2*sqrt(t*w.sum()))+1e-12
print("54 finite band tests including perturbed interiors passed")
