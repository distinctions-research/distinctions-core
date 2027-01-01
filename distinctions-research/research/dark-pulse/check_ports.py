"""Finite verification for work from ports. Run with Python 3, NumPy and SymPy."""
from itertools import combinations
import numpy as np
import sympy as sy

rng=np.random.default_rng(104909)

def positive_ports():
    for k in range(1024):
        # Measured and omitted modes; through-ports may be exactly lossless.
        U=np.linalg.qr(rng.normal(size=(9,4)))[0]
        if k%3==0:U[5:]=0; U[:5]=np.linalg.qr(U[:5])[0]
        F=rng.normal(size=(9,3))
        if k%3==1:F[5:]=0
        h=rng.normal(size=3); x=rng.normal(size=4)
        b=rng.normal(size=3)
        Y=U@x; A=F@h; B=F@b
        through=Y@Y-Y[:5]@Y[:5]
        da=A@A-A[:5]@A[:5]
        db=B@B-B[:5]@B[:5]
        L=Y@A
        diff=L-Y[:5]@A[:5]
        incident=np.linalg.norm(Y+A)**2-np.linalg.norm((Y+A)[:5])**2
        assert np.isclose(incident,da+through+2*diff)
        assert diff*diff<=da*through+1e-9
        D=(A+B)@(A+B)-A@A-B@B
        assert (D-2*A[:5]@B[:5])**2 <=4*da*db+1e-9
        if k%3!=2:assert abs(diff)<1e-10
    print("PASS 1024 loss, transmission and polarization comparisons")

def pulses():
    # Compact lag support, exact causal gap and exact discrete time integration.
    for k in range(512):
        a,b=rng.normal(size=(2,30))
        u=np.zeros(100);v=np.zeros(100)
        u[12:42]=a;v[13:43]=b
        q=np.diff(u,prepend=0);p=np.diff(v,prepend=0)
        cross=np.r_[p[:0:-1],q]
        center=99
        start=rng.integers(center-8,center+8)
        cut=cross.copy()
        cut[:start]=0
        assert np.allclose(np.cumsum(cut)[center:],u)
        assert abs(np.sum((np.arange(100)-50)*q)+u.sum())<1e-10
        e=rng.random(100)*.01
        approx=np.cumsum(q+e)
        assert np.all(np.abs(approx-u)<=.01*np.arange(1,101)+1e-10)
    print("PASS 512 lag splits, discrete primitive areas and finite-error bounds")

def point_contacts():
    # Wedge with p and formal contraction followed by polynomial differentiation.
    p=sy.symbols('p:4')
    def wedge(A):
        return {(i,j):sy.expand(p[i]*A[j]-p[j]*A[i]) for i,j in combinations(range(4),2)}
    def get(F,i,j):
        if i==j:return sy.S.Zero
        return F[(i,j)] if i<j else -F[(j,i)]
    def contract(F):
        return [sum(sy.diff(get(F,i,j),p[i]) for i in range(4)) for j in range(4)]
    for m in range(1,7):
        A=[sum((i+j+1)*p[j]**(m-1)+(i+2)*p[j]**((m-1)//2)*p[(j+1)%4]**(m-1-(m-1)//2) for j in range(4)) for i in range(4)]
        F=wedge(A)
        B=[sy.expand(w/(m+2)) for w in contract(F)]
        assert wedge(B)==F
        assert all(sy.expand(p[i]*F[j,k]+p[j]*F[k,i]-p[k]*F[j,i])==0
                   for j,k,i in combinations(range(4),3))
    print("PASS exact contact correction at polynomial degrees 1 through 6")

def slow_channels():
    for omega in np.logspace(-6,0,13):
        for r in np.linspace(.01,1,16):
            eps=omega; R=r/omega
            nu=omega*np.geomspace(1e-6,1e6,2049)
            d=24*eps*omega*nu**2/(omega**2+nu**2)**2
            q=4*eps*omega*np.real(1j*nu*np.exp(-1j*nu*R)/(omega+1j*nu)**3)
            assert np.all(np.abs(q)<d*np.sqrt(17)/6+1e-23)
    # Exact signed static integral, and the diagonal transform from the impulse.
    omega,eps,t,nu=sy.symbols('omega eps t nu',positive=True)
    h=eps*omega*t**2*sy.exp(-omega*t)
    assert sy.simplify(sy.integrate(h,(t,0,sy.oo))-2*eps/omega**2)==0
    d=6*eps*sy.I*nu/(omega+sy.I*nu)**2
    assert sy.simplify(2*sy.re(d)-24*eps*omega*nu**2/(omega**2+nu**2)**2)==0
    print("PASS 208 hidden spectra, 426192 frequency tests and exact static integral")

def local_meter_charge():
    # Equation (1a), two nonthermal qubit meters, one hidden thermal qubit,
    # and a spectator visible vacuum of zero active modes.
    def D(x,y):
        e,v=np.linalg.eigh(y)
        a=np.linalg.eigvalsh(x)
        return a @ np.log(a) - np.diag(v.conj().T @ x @ v).real @ np.log(e)
    def marginal(rho,d):
        s=rho.reshape([2]*6).transpose([d,(d+1)%3,(d+2)%3,d+3,3+(d+1)%3,3+(d+2)%3]).reshape(2,4,2,4)
        return np.einsum('ikjk->ij',s)
    def random(n):
        return rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    def state():
        q=random(2)
        a=q@q.conj().T+.2*np.eye(2)
        return a/a.trace()
    for _ in range(256):
        beta=rng.uniform(.15,2)
        g=np.diag([1.,np.exp(-beta)]);g/=g.trace()
        i,j=state(),state()
        start=np.kron(np.kron(i,j),g)
        energies=np.array([v.bit_count() for v in range(8)])
        u=np.eye(8,dtype=complex)
        for k in range(4):
            sel=np.flatnonzero(energies==k)
            u[np.ix_(sel,sel)]=np.linalg.qr(random(len(sel)))[0]
        final=u@start@u.conj().T
        a,b=marginal(final,0),marginal(final,1)
        assert abs(energies@np.diag(final-start))<1e-10
        price=D(i,g)+D(j,g)-D(a,g)-D(b,g)
        rhs=D(final,np.kron(np.kron(a,b),g))
        assert abs(price-rhs)<1e-9 and price>=-1e-10
    print("PASS 256 autonomous two-meter identities with noncommuting states")

if __name__=="__main__":
    positive_ports();pulses();point_contacts();slow_channels();local_meter_charge()
