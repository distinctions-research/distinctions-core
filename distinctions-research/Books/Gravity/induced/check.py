"""Offline checks of the mixed restoring cost, the moment bounds and sphere spectra."""
from math import pi
import numpy as np
import sympy as sy
from scipy.integrate import quad
from scipy.sparse.csgraph import shortest_path

def algebra():
    x,y,w,h,k=sy.symbols('x y w h k')
    D=lambda a,b:(x+a)*(y+b)-w**2
    assert sy.expand(D(h,0)*D(0,k)-D(h,k)*D(0,0)-w**2*h*k)==0
    assert sy.simplify(sy.diff(sy.log(D(h,k)),h,k)+w**2/D(h,k)**2)==0
    print("Pin and mixed derivative identities verified exactly.")

def spectral(M,h,k):
    n=len(M)
    def pin(a,b):
        Q=M.copy()
        Q[0,0]+=a
        Q[-1,-1]+=b
        return Q
    s,U=np.linalg.eigh(M)
    def F(t):
        a=1/(s+t)
        x=(U[0]**2)@a+1/h
        y=(U[-1]**2)@a+1/k
        z=(U[0]*U[-1])@a
        return -np.log1p(-z*z/(x*y))
    def moments():
        # Exact log-moment formula, with all four settings regularized together.
        A1=A0=0.
        for a,b,sign in [(0.,0.,1),(h,k,1),(0.,k,-1),(h,0.,-1)]:
            m=np.linalg.eigvalsh(pin(a,b))
            A1+=sign*m@np.log(m)
            A0-=sign*(m**2)@np.log(m)/2
        return A1,A0
    return F,moments,pin

def network_tests():
    rng=np.random.default_rng(20179)
    for n in range(2,8):
        for test in range(5):
            r=rng.uniform(.15,.65,(n,n))*np.triu(rng.random((n,n))<.4,1)
            for j in range(n-1):r[j,j+1]=.65
            J=r+r.T
            M=np.diag(.2+J.sum(axis=1))-J
            h,k=rng.uniform(.9,2.,2)
            F,moments,pin=spectral(M,h,k)
            A1=quad(F,0,np.inf,epsabs=3.e-13)[0]
            A0=quad(lambda t:t*F(t),0,np.inf,epsabs=3.e-13)[0]
            assert np.allclose([A1,A0],moments(),rtol=5.e-7,atol=6.e-12)
            r=int(shortest_path(J,unweighted=True)[0,-1])
            lo=np.linalg.eigvalsh(M)[0]
            hi=np.linalg.eigvalsh(pin(h,k))[-1]
            assert lo/(2*n-2)<=A0/A1<=hi/(2*r)
            assert A1*A1<=F(0)*A0
            # Correlated records on a finite irregular comparison graph.
            L=rng.uniform(.1,.3,(6,6))
            L=L+L.T
            L=np.diag(L.sum(axis=1))-L
            C=np.kron(np.eye(6),M)+np.kron(L,np.eye(n))
            V=np.linalg.inv(C)
            def logdet(A):
                sign,lg=np.linalg.slogdet(A)
                assert sign>0
                return lg
            R=np.r_[0:6*n:n,n-1:6*n:n]
            Rnoise=V[np.ix_(R,R)]+np.diag(np.repeat([1/h,1/k],6))
            twiceMI=logdet(Rnoise[:6,:6])+logdet(Rnoise[6:,6:])-logdet(Rnoise)
            cost=lambda a,b:logdet(C+np.kron(np.eye(6),pin(a,b)-M))
            assert abs(twiceMI+cost(h,k)-cost(h,0)-cost(0,k)+cost(0,0))<1.e-12
            assert abs(twiceMI-sum(F(t) for t in np.linalg.eigvalsh(L)))<1.e-12
    print("30 networks passed moment, path, determinant and information checks.")

def sphere():
    u,w,h,k=1.5,.6,1.9,.7
    M=np.array([[u,-w],[-w,u]])
    Fsc,moments,pin=spectral(M,h,k)
    A1,A0=moments()
    def F(t):
        D=lambda a,b:(t+u+a)*(t+u+b)-w*w
        return -np.log1p(-w*w*h*k/(D(h,0)*D(0,k)))
    assert abs(A1-quad(F,0,np.inf)[0])<1.e-12
    assert abs(A0-quad(lambda t:t*F(t),0,np.inf)[0])<1.e-12
    print("u=1.5, w=.6, h=1.9, k=.7")
    print("A1, A0, inverse G, Lambda, local a4 weight", A1,A0,A1/(12*pi),-3*A0/A1,F(0))
    print("Radii, inferred A1 (scalar), inferred A1 (matched), normalized scalar a4")
    estimates=[]
    # Both signs included in the four-component Dirac square spectrum.
    l=np.arange(120_000,dtype=float)
    mult=(2*l+3)*(l+1)*(l+2)/6
    spin=8*(l+1)*(l+2)*(l+3)/6
    for r in (4.,8.,16.,32.,64.):
        z=l*(l+3)/r**2
        I=.5*np.sum(mult*F(z))
        Ispin=.5*np.sum(spin*F((l+2)**2/r**2))
        a1=(12*I-A0*r**4)/(2*r**2)
        estimate=(4*I-Ispin)/r**2
        a4=(12*I-A0*r**4-2*A1*r**2)/F(0)
        print(r,a1,estimate,a4)
        # The trace grows strictly with radius.
        assert np.sum(mult*(F(z/1.001**2)-F(z)))>0.
        estimates.append([a1,estimate,a4])
    exact=np.array([A1,A1,29/15])
    err=np.abs(np.array(estimates)-exact)
    assert np.all(np.diff(err,axis=0)<0)
    assert max(err[-1]/exact)<.001
    # Compare directly to signed sums of vacuum frequencies at fixed spatial modes.
    for t in (0.,1.,8.):
        shifted=lambda a,b:np.sqrt(t+np.linalg.eigvalsh(pin(a,b))).sum()
        direct=.5*(shifted(h,k)-shifted(h,0)-shifted(0,k)+shifted(0,0))
        induced=-quad(lambda om:F(t+om*om),0,np.inf,epsabs=1.e-13)[0]/(2*pi)
        assert abs(induced-direct)<1.e-12
    print("Sphere and independent zero-point frequency checks passed.")

if __name__=='__main__':
    algebra()
    network_tests()
    sphere()
