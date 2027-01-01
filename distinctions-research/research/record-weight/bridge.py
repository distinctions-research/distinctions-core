"""Checks of the source calibration, detector bound and nonlocal constraint."""
import numpy as np
from numpy.linalg import norm
from scipy.integrate import quad,solve_ivp
from math import pi,sqrt,sin,tan
rng=np.random.default_rng(63292)
def basis(n):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
def pinch(a,u):
    return (u*np.diag(u.conj().T@a@u))@u.conj().T
for n in range(2,18):
    for _ in range(8):
        u,v=basis(n),basis(n)
        a=(u*rng.normal(size=n))@u.conj().T
        b=(v*rng.normal(size=n))@v.conj().T
        M=b-a
        E=a-pinch(b,u);F=b-pinch(a,v)
        assert abs(np.trace(a@E+b@F)-norm(M)**2)<2e-10
        P=[np.outer(x,x.conj()) for x in u.T]
        Q=[np.outer(x,x.conj()) for x in v.T]
        defects=np.vstack([b@q@p-q@p@a for p in P for q in Q])
        assert abs(norm(defects,2)**2-norm(pinch(M@M,u),2))<1e-10
        assert norm(M,2)<=np.sqrt(n)*norm(defects,2)+1e-10
    flat=np.ones((n,n))/n
    assert abs(norm(flat,2)**2-n*norm(pinch(flat,np.eye(n)),2))<1e-11
print("128 pairs of noncommuting cuts plus 16 sharp one-way tests")
def q(d,t,s):
    return .5*sin(d-s*t)**2
def integral(d,T):
    return quad(lambda t:(q(d,t,-1)-q(d,t,1))/sqrt(q(d,t,1)*q(d,0,0)),0,T,epsabs=1e-18)[0]
for d in [.08,.25,.4,.5]:
    T=1e-5*d
    assert abs(integral(d,T)/T**2*tan(d)-2)<2e-5
    for t in np.linspace(.1*d,.9*d,9):
        N=2*pi/(sin(2*d)*sin(t)**2)
        phase=N*quad(lambda x:q(d,x,-1)-q(d,x,1),0,t)[0]
        assert abs(phase-pi)<1e-9
        assert .5*N*q(d,0,0)*integral(d,t)>1
        K=(basis(3)*rng.uniform(0,15,3))
        K=K@K.conj().T/12
        D=np.diag([0.,.2,1.])
        psi=basis(3)[:,0]
        N=rng.uniform(5,75)
        g0=np.vdot(psi,(K+N*q(d,0,0)*D)@psi).real
        ends=[solve_ivp(lambda z,v:-1j*(K+N*q(d,z,s)*D)@v,(0,t),psi,
            method="DOP853",rtol=1e-11,atol=1e-13).y[:,-1] for s in [-1,1]]
        assert 1-abs(np.vdot(*ends))<=g0*integral(d,t)+1e-9
print("36 analytic and 36 time-evolved detectors plus short-time coefficient")
m=pi*sqrt(2)/16
kernel=lambda r:pi/32*(1/sin(r/2)+1/np.cos(r/2))
def avg(f):
    return quad(lambda r: 4/pi*sin(r)**2*f(r),0,pi/2,epsabs=1e-11)[0]
assert abs(kernel(pi/2)-m)<1e-12
assert abs(avg(kernel)-1/3)<1e-11
for j in [1,2,3,4,5,6,7]:
    # Antipodally even radial u=1+c cos(theta)^(2j) on the round double cover.
    c=.01/j
    def u(r):return 1+c*np.cos(r)**(2*j)
    def f(r):
        z=np.cos(r);k=2*j
        return 3*u(r)-4*c*k*z**(k-2)*((k-1)-(k+2)*z*z)
    assert min(f(x) for x in np.linspace(0,pi/2,81))>0
    assert abs(avg(lambda r:kernel(r)*f(r))-u(0))<1e-10
    for q0 in [.25,.32,.40,.45]:
        p=3*q0/(1-q0)
        rhs=m**4*avg(lambda r:(f(r)*u(r)**3)**q0)**(1/q0)/avg(lambda r:kernel(r)**p)**(3/p)
        assert rhs<=1
print("Green kernel normalization and 28 concentration inequalities")

# Smooth completion in sections 33 and 34, using full first-wing space with pilot.
from scipy.special import logsumexp
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
for L in range(1,6):
    fields=[]
    for P in pauli:
        J=sum(np.kron(np.eye(2**r),np.kron(P,np.eye(2**(L-1-r)))) for r in range(L))
        fields.append(np.kron(P,J))
    def price(s,eps):
        a=eps*np.mean(s)
        e=np.linalg.eigvalsh(sum(x*y for x,y in zip(s,fields)))
        z=a*logsumexp(e/a)
        assert z>=e[-1]-1e-10 and z>=L*max(s)-1e-10
        assert z<=e[-1]+a*np.log(len(e))+1e-10
        return z
    for eps in [0.005,0.02,.2,1.]:
        z=price(np.ones(3),eps);assert z>L
        h=1e-5
        for v in np.eye(3):
            # The shear curvature can be large for small eps. Cancel the quadratic
            # truncation error of the centered secant with a second step size.
            def secant(dx):
                return (price(1+dx*v,eps)-price(1-dx*v,eps))/(2*dx)
            slope=(4*secant(h/2)-secant(h))/3
            assert abs(3*slope-z)<1e-7
        for t in [.005,.1,.3]:
            st=np.array([1+t,1-t,1])
            assert abs(price(st,eps)*3-price(3*st,eps))<1e-9
print("20 smooth positive completions with their pressure derivatives")
