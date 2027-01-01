"""Checks for charge at two locations. Requires NumPy and SciPy.
These computations supplement the proofs. No numerical PDE solution is assumed.
"""
import numpy as np
from numpy.linalg import norm
from scipy.linalg import eigh
from scipy.integrate import quad
from math import sin,cos,pi,sqrt

rng = np.random.default_rng(460060)
tol = 5e-9
def op(A): return norm(A,2)
def eye(n): return np.eye(n,dtype=complex)
def lifted(H,n,i):
    d=len(H)
    return np.kron(eye(d**i),np.kron(H,eye(d**(n-i-1))))
def tensor_n(v,n):
    u=np.ones(1,dtype=complex)
    for _ in range(n): u=np.kron(u,v)
    return u
def decompose(n,s,c,delta):
    # Single ordered slot basis signal/receiver even parity logical subspaces.
    # The number bank is exactly reduced to bW, rW, e0.
    Z=np.diag([1,1,-1,-1])
    v=np.array([0,1,-1,0])/sqrt(2)
    proj=np.outer(v,v)
    D=4**n
    Hs=np.kron(eye(3),sum(s*lifted(Z,n,i) for i in range(n)))
    K=np.kron(np.array([[0,0,0],[0,c*c,c*sqrt(n)],[0,c*sqrt(n),n]]),eye(D))
    V=np.kron(np.diag([0,0,1]),sum(lifted(proj,n,i) for i in range(n)))
    H=Hs+K+V
    lam,U=eigh(H)
    ad=lambda X:1j*(H@X-X@H)
    A=U@((U.conj().T@Hs@U)/(1+delta**2*(lam[:,None]-lam[None,:])**2))@U.conj().T
    B=H-A
    dA=ad(A)
    ddA=ad(dA)
    assert op(A-delta**2*ddA-Hs)<tol
    assert op(A-Hs)<=delta*n+tol
    assert op(A)<=n+tol and op(B)<=(c*c+4)*n+tol
    assert op(dA)<=n+tol and op(ddA)<=n/delta+tol
    assert op(A@B-B@A)>1.e-4
    return Hs,H,A,B,dA,ddA,lam,U

def bell(angle):
    return np.array([np.exp(-1j*angle),np.exp(1j*angle)])/sqrt(2)
def offdiagonal(n,s,c,delta):
    Hs,H,A,B,dA,ddA,l,U=decompose(n,s,c,delta)
    d=.43
    angle=.06
    k=.7
    readings=np.empty((2,2))
    for i,a in enumerate([0,-angle]):
        for j,p in enumerate([0,k/n]):
            vec=np.kron([0,sqrt(1-p),sqrt(p)],tensor_n(np.kron(bell(a),bell(d)),n))
            readings[i,j]=np.vdot(vec,H@vec).real
            assert abs(readings[i,j]-(c*sqrt(1-p)+sqrt(n*p))**2-n*p*sin(d-a)**2/2)<tol
    mixed=readings[1,1]+readings[0,0]-readings[0,1]-readings[1,0]
    assert abs(mixed-k*(sin(d+angle)**2-sin(d)**2)/2)<tol
    assert abs(mixed)>1.e-4
    psi0=np.kron([1/sqrt(2),1/sqrt(2),0],tensor_n(np.kron(bell(0),bell(d)),n))
    for t in [0,.1,.2,.6]:
        psi=U@(np.exp(-1j*t*l)*(U.conj().T@psi0))
        mirror=U.conj()@(np.exp(1j*t*l)*(U.T@psi0.conj()))
        assert norm(psi.conj()-mirror)<tol
        for X in (A,B,H,dA,ddA):
            assert abs(np.vdot(psi,X@psi)-np.vdot(mirror,X.conj()@mirror))<tol
    return H,A,B,dA,ddA

def unit(n):
    u=rng.normal(size=n)
    return u/norm(u)

def stress_round(n,s,c,tau):
    """Degree-two endpoint modes on unit round RP3. They overlap but
    distinguish the two locations. The disjoint bump proof uses the Fredholm
    alternative and works in all smooth cases stated in the note.
    """
    H,A,B,dA,ddA=offdiagonal(n,s,c,tau)
    V=pi*pi
    C=500*(1+c*c+1/tau)
    K=8
    ha=np.array([1.,0,0,0])
    hb=np.array([cos(.43),sin(.43),0,0])
    for _ in range(8):
        O=np.linalg.qr(rng.normal(size=(4,4)))[0]
        x=O[:,0];E=O[:,1:]
        def harmonic(p):
            z=p@x
            g=p@E
            val=z*z-.25
            grad=2*z*g
            hess=2*np.outer(g,g)-2*z*z*np.eye(3)
            assert abs(np.trace(hess)+K*val)<tol
            L=2*hess+(2/3)*K*val*np.eye(3)
            divL=(4/3)*(3-K)*grad
            P=((1+val)/3*np.eye(3)+L/(4*(K-3)))/V
            assert norm(grad/3+divL/(4*(K-3)))<tol
            assert abs(np.trace(P)-(1+val)/V)<tol
            return (1+val)/V,grad/V,L/V,divL/V,P
        a,ga,La,da,Pa=harmonic(ha)
        b,gb,Lb,db,Pb=harmonic(hb)
        gF=-(ga-gb)/K
        S=(3/(4*K*(K-3)))*(La-Lb)
        divS=(3/(4*K*(K-3)))*(da-db)
        assert norm(divS-gF)<tol
        # Delta F = a-b, div j = -(a-b) dA.
        ad=lambda X:1j*(H@X-X@H)
        r=a*A+b*B+C*n/V*eye(len(A))
        j=np.array([-u*dA for u in gF])
        p=np.array([[Pa[i,k]*A+Pb[i,k]*B+S[i,k]*ddA+
                     C*n/(3*V)*(i==k)*eye(len(A))
                     for k in range(3)] for i in range(3)])
        assert norm(sum(p[i,i] for i in range(3))-r)<tol
        assert norm(ad(r)-(a-b)*dA)<tol
        for i in range(3):
            assert norm(ad(j[i])+divS[i]*ddA)<tol
        for _ in range(4):
            u=unit(3);v=unit(3)
            # Test null-vector pairs. Signs arbitrary as both spheres sampled.
            D=r+np.einsum('i,iab->ab',u+v,j)+np.einsum('i,j,ijab->ab',u,v,p)
            assert np.linalg.eigvalsh(D)[0]>0

def geometry():
    # Conformal uplift with z=sum_{i=3,4} x_i^2 and RP3 unit quotient.
    eps=.08
    alpha=1.25
    lam=.9
    V=pi*pi*np.expm1(3*eps)/(3*eps)
    C=800
    B=0.
    P=np.diag([0,0,1,1])
    for _ in range(50):
        O=np.linalg.qr(rng.normal(size=(4,4)))[0]
        x=O[:,0];E=O[:,1:];z=x@P@x
        dw=2*eps*E.T@P@x
        hw=2*eps*(E.T@P@E-z*np.eye(3))
        assert abs(dw@dw-4*eps**2*z*(1-z))<tol
        assert abs(hw.trace()-eps*(4-8*z))<tol
        Ric=np.exp(-2*eps*z)*(2*np.eye(3)-hw+np.outer(dw,dw)-(hw.trace()+dw@dw)*np.eye(3))
        R=Ric.trace()
        F=alpha*Ric-lam*np.eye(3)
        assert np.linalg.eigvalsh(F)[0]>0
        n=int(rng.integers(1,300))
        k=np.sqrt(lam/(2*alpha))
        t=rng.uniform(-.95,.95)
        a=np.sqrt(2*C*n/(3*V*lam))*cos(k*t)
        da=-np.sqrt(2*C*n/(3*V*lam))*k*sin(k*t)
        dda=-k*k*a
        rr=C*n/(V*a**4)
        rs=F.trace()/(2*a**2)
        ps=F/a**2-rs*np.eye(3)
        G00=R/(2*a**2)+3*da**2/a**4
        gij=(Ric-R/2*np.eye(3))/a**2+np.eye(3)*(da**2/a**4-2*dda/a**3)
        assert abs(alpha*G00-B-rr-rs)<tol
        assert norm(alpha*gij+B*np.eye(3)-ps-rr*np.eye(3)/3)<tol
        # Static inverse design with nonuniform, nonisotropic radiation.
        rr=1.01*C*n/(V*a**4)
        pr=rr*np.diag([.33,.33,.34])
        Bs=2*C*n/(V*a**4)
        F0=alpha*Ric-a*a*((2*Bs-rr)*np.eye(3)+pr)
        G=F0.trace()/(2*a*a)
        ps=F0/a**2-G*np.eye(3)
        assert abs(alpha*R/(2*a*a)-Bs-(rr+2*(Bs-rr)+G))<tol
        assert norm(alpha*(Ric-R/2*np.eye(3))/a**2+Bs*np.eye(3)-ps-pr)<tol
    # Static positivity at separately chosen large scale.
    for n in [1,10,100]:
        a=sqrt(100*C*n/(alpha*V))
        rr=1.01*C*n/(V*a**4); pr=rr*np.diag([.33,.33,.34]); Bs=2*C*n/(V*a**4)
        assert np.linalg.eigvalsh(alpha*Ric-a*a*((2*Bs-rr)*np.eye(3)+pr))[0]>0
    return V

if __name__=='__main__':
    for n in [1,2,3]:
        for s in [1,-1]:
            stress_round(n,s,1.25,.3)
    print('Two-terminal charge witness, reciprocal commutator, mirror cancellation and bounded derivatives passed')
    print('48 degree-two round mode checks with 192 sampled null-vector pairs passed')
    print('50 inhomogeneous Einstein identities, both spatial and normal rows, passed. Reference volume', geometry())

def horizon():
    B=.7
    V=11.15
    alpha=1.1
    C=80
    lam=.5
    rhostar=1.4
    eps=.07
    # Compactify u in the future reach integral using x=1/u.
    def length(k,a):
        return sqrt(3*alpha)*quad(lambda x:1/sqrt(rhostar*x**4+B-1.5*k*x*x/(a*a)),0,1)[0]
    target=length(0,1)
    prior=np.inf
    for n in [2**i for i in range(8,61,4)]:
        a=(C*n/(V*rhostar))**.25
        z=rng.uniform()
        R=np.exp(-2*eps*z)*(6-4*eps*(4-8*z)-8*eps*eps*z*(1-z))
        adot=sqrt(C*n/(3*alpha*V)-lam*a*a/(2*alpha)+B*a**4/(3*alpha))
        addot=-lam*a/(2*alpha)+2*B*a**3/(3*alpha)
        # Normal and trace of spatial rows at fixed B in expanding chart.
        rhos=(alpha*R-3*lam)/(2*a*a)
        assert abs(alpha*(R/(2*a*a)+3*adot**2/a**4)-B-rhos-rhostar)<tol
        trG=-R/(2*a*a)+3*(adot**2/a**4-2*addot/a**3)
        assert abs(alpha*trG+3*B-(rhostar-rhos))<tol
        reach=length(lam,a)/a
        assert reach<prior and reach*a>=target*(1-1.e-13)
        prior=reach
    assert abs(reach*a/target-1)<1e-8 and reach<.05 and 10/sqrt(n)<reach
    print('14 expanding fixed-constant horizon and Einstein normal/spatial-trace checks passed')
if __name__=='__main__':
    horizon()
