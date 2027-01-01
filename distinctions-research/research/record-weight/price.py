"""Independent real-orbit, energy floor, phase-price and conformal checks."""
import numpy as np
from scipy.linalg import expm, norm
from rotation import Pau,gen,bell,rise,magic,power
from math import comb,sqrt
from scipy.optimize import brentq
from fractions import Fraction as F
rng=np.random.default_rng(8697)
def kronall(*ops):
    A=1
    for x in ops:A=np.kron(A,x)
    return A
for L in range(1,7):
    # signal order pilot, Sym^L(AB). One-letter operators obtained by lifting.
    x,k,O,T=bell(L)
    y=[gen(L,np.kron(np.eye(2),q)) for q in Pau]
    D=sum(np.kron(p,q) for p,q in zip(Pau,x))
    d=T.shape[0];il=np.eye(d);id2=np.eye(2)
    a,b=rng.normal(size=(2,3))
    s=sum(u*np.kron(p,id2)+v*np.kron(id2,p) for u,v,p in zip(a,b,Pau))
    Z=sum(u*p for u,p in zip(a,Pau))
    S=np.kron(Z,il)+np.kron(id2,gen(L,s))
    assert norm(D@S-S@D)<1e-9
    P=rise(L);P=P@P.T
    G=np.kron(np.eye(4),gen(L,s))+np.kron(s,il)
    assert norm(P@G-G@P)<1e-9
    D0=np.linalg.eigvalsh(D)
    assert min(abs(D0+(L+2)))<1e-9 and abs(max(D0)-L)<1e-9
    assert abs(np.linalg.eigvalsh(S-D)[0]+L+(L+1)*norm(a)+L*norm(b))<1e-8
    assert np.linalg.eigvalsh(S+D)[0]<=-L-2-(L-1)*norm(a)-L*norm(b)+1e-8
    # exact activation, tags traced out
    E,U=np.linalg.eigh(D)
    pr=[U[:,np.abs(E-e)<1e-5] for e in set(np.rint(E))]
    pr=[V@V.conj().T for V in pr]
    assert norm(S-sum(t@S@t for t in pr))<1e-7
    # Charge matrix directly fixes comparison for all single-letter matrix units.
    P4=P.reshape(4,d,4,d)
    for i in range(4):
        for j in range(4):
            e=np.zeros((4,4));e[j,i]=1
            assert np.allclose((L+1)*P4[i,:,j,:],il*(i==j)+gen(L,e))
    avg=np.kron(id2/2,T)
    assert abs(np.trace(S@avg))<1e-8 and abs(np.trace(D@avg))<1e-8
    print('L',L,'symmetric flight dimension',2*d,'extreme energies',round(min(D0)),round(max(D0)))
# Sharp instantaneous inequality. Build random count-banded h and arbitrary pilot.
for k in range(1,7):
    for q in range(64):
        d=k+2
        u=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        h=u+u.conj().T
        h[0,-1]=h[-1,0]=0
        E=np.linalg.eigvalsh(h)
        R=(E[-1]-E[0])/2
        psi=rng.normal(size=d)+1j*rng.normal(size=d);psi/=norm(psi)
        n=np.diag(np.arange(d))
        v=np.vdot(psi,1j*(h@n-n@h)@psi).real
        e=np.vdot(psi,h@psi).real-E[0]
        assert e+1e-9>=R*(1-np.sqrt(max(0,1-(v/(k*R))**2)))
        s=(q+1)/64
        assert abs(s*s+(1-(1-np.sqrt(1-s*s)))**2-1)<1e-12
print('384 finite charge inequalities verified')
# Nonlinear correction vanishing at tracial first order.
for L in [10,20,80,320,1280]:
    for K in [F(3,4),F(4),F(7)]:
        floor=-min(-F(k,L)+K*F(k*(k+2)-3*L,L*(L-1)) for k in range(L%2,L+1,2))
        assert abs(floor-F(1,4)/K)<12*K/L
print('15 nonlinear completions with the same tracial linear law')
# Round conformal constraint under radial profiles on the unit 3-sphere, antipodal.
# For w=w(z), z=cos(theta), Delta w=(1-z^2)w_ss-3z w_s.
from numpy.polynomial.chebyshev import chebgauss
n=256;t=np.pi*np.arange(1,n+1)/(n+1)
z=np.cos(t);wt=2*np.sin(t)**2/(n+1)
for q in range(200):
    A=rng.uniform(.5,2);B=rng.uniform(0.01,.1);radius=rng.uniform(.7,1.7)
    a,b=rng.uniform(-.02,.02,size=2)
    w=np.log(radius)+a*z*z+b*z**4
    dw=2*a*z+4*b*z**3
    lap=(1-z*z)*(2*a+12*b*z*z)-3*z*dw
    grad=(1-z*z)*dw**2
    p=A*np.exp(2*w)*(3-2*lap-grad)-B*np.exp(4*w)
    assert min(p)>0
    budget=p*np.exp(-2*w)+B*np.exp(2*w)+A*grad
    assert abs(wt@budget-3*A)<1e-10
    assert min(p)<=3*A*radius**2+1e-9
    assert 2*np.sqrt(B)*(wt@np.sqrt(p))<=3*A+1e-9
print('200 inhomogeneous constraints and integrated budgets verified')
