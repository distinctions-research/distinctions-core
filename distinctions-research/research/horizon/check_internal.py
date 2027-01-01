"""Independent checks for An internal reading before arrival. Requires NumPy and SciPy.
Use a single BLAS thread to avoid overhead for many very small matrices.
"""
from fractions import Fraction
from math import comb, pi
from functools import reduce
import numpy as np
from numpy.linalg import norm
from scipy.integrate import quad

if not __debug__: raise SystemExit("Enable assertions")

def tensor(*x):
    return reduce(np.kron, x)

def energy(h,x):
    return np.vdot(x,h@x).real

def ket(n,j):
    return np.eye(n,dtype=complex)[:,j]

def proj(x):
    return np.outer(x,x.conj())

I=np.eye(2)
X=np.array([[0.,1.],[1.,0.]])
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1.])
P1=proj(ket(2,1))
A=np.kron(Z,I)
z=ket(2,0)
p=(ket(2,0)+ket(2,1))/np.sqrt(2)
d=.5
tau=pi
nu1=pi/(2*tau); nu2=pi/(2*(tau+d)); omega=.23
assert omega*(tau+d)<pi/2
def q(s,t):
    prob=np.sin(nu1*t)**2*np.sin(nu2*(t-d))**2
    return ((1-prob)*np.sin(d-s*t)**2+prob*np.sin(t)**2)/2
# Full one-slot launch and comparison.
CNOT=np.eye(4)[[0,1,3,2]]
U=np.kron((X+Z)/np.sqrt(2),I)@CNOT
V0=np.kron(U,U@np.diag(np.exp(1j*d*np.diag(A))))
V=np.eye(64,dtype=complex);V[:16,:16]=V0
swap=np.eye(16).reshape(4,4,4,4).swapaxes(0,1).reshape(16,16)
Q=np.kron(np.eye(4),(np.eye(16)-swap)/2)
assert norm(Q@Q-Q)<1e-12
for s in [1,-1]:
    Hf=V@(nu1*tensor(I+Y,I,np.eye(16))+nu2*tensor(I,I+Y,np.eye(16))+
         tensor(np.eye(4),np.eye(4)+s*A,np.eye(4)))@V.conj().T
    e,O=np.linalg.eigh(Hf)
    assert e[0]>-1e-10
    for t in np.r_[np.linspace(-tau,.6,51),0,d]:
        psi=O@(np.exp(-1j*(t+tau)*e)*(O.conj().T@ket(64,0)))
        assert abs(energy(Q,psi)-q(s,t))<3e-13
    # Explicit active-branch matrix on a whole slot, including number, controller
    # and timing spin. This test uses f(A)=A; it is a PSD and bill check.
    a0,a1,a2=np.eye(3)
    jplus=np.outer(ket(2,1),ket(2,0))
    def herm(t):return t+t.conj().T
    g=.34
    c=1.5
    delta=.09
    K0=g*(np.eye(6)+herm(tensor(np.outer(a1,a0),jplus)))
    Ir=np.eye(6)
    Hsmall=tensor(I,K0)+delta*tensor(I,proj(a1),P1)+tensor(I,proj(a2),I)
    Hsmall+=tensor(P1,c*c*tensor(proj(a1),P1)+c*herm(tensor(np.outer(a1,a2),jplus)))
    assert np.linalg.eigvalsh(Hsmall)[0]>-1e-10
    H=tensor(Hf,np.eye(12))+tensor(np.eye(64),Hsmall+omega*tensor(I+Y,Ir))+tensor(Q,I,proj(a2),I)
    x=tensor(ket(64,0),z,a0,z)
    E=energy(H,x);var=norm(H@x-E*x)**2
    assert abs(E-(1+nu1+nu2+g+omega))<1e-10
    assert abs(var-(1+nu1**2+nu2**2+g**2+omega**2))<1e-10
    if s==1:
        # Antiunitary in the physical basis, including the conditional rotation.
        anti=V@tensor(Z,Z,X,X,X,X)@V.T
        assert norm(anti@Q.conj()@anti.conj().T-Q)<1e-12
        assert norm(anti@ket(64,0)-ket(64,0))<1e-12
        flipped=anti@Hf.conj()@anti.conj().T
    else:
        assert norm(flipped-Hf)<1e-12
    for t in np.linspace(.001,d-.001,100):
        assert q(-1,t)>q(1,t)>0
print('106 full preparation/contact checks and two 768-dimensional energy means and variances with sign symmetry')

def probabilities(n,k,r):
    for j in range(max(0,k+r-n),min(k,r)+1):
        yield j,Fraction(comb(k,j)*comb(n-k,r-j),comb(n,r))
# Verify tower of exact replacements for fixed arity. The i-th summand
# conditions on the other N−1 sites and randomizes their clock locations.
for N in (12,16,24,48):
    m=N-1;r=N//2-1
    for k in range(m+1):
        for l in [1,3,5]:
            v1=dict(probabilities(m,k,l));v2={}
            for j,p0 in probabilities(m,k,r):
                for i,p1 in probabilities(r,j,l):v2[i]=v2.get(i,0)+p0*p1
            assert v1==v2
# Exact rational verification of the smooth bias cancellation for F=x².
for N in (8,12,32,64):
    m=N-1;r=N//2-1
    def debias2(k,m):return Fraction(k*(k-1),m*(m-1))
    for k in range(m+1):
        assert sum(p0*debias2(j,r) for j,p0 in probabilities(m,k,r))==debias2(k,m)
# A compact C3 example and empirical rate of the uniform error.
def f(x):
    y=(x-.15)/.65
    return np.where((0<y)&(y<1),256*(y*(1-y))**4,0.)
def fpp(x):
    y=(x-.15)/.65
    return np.where((0<y)&(y<1),256*(12*(y*(1-y))**2*(1-2*y)**2-8*(y*(1-y))**3)/.65**2,0.)
def corrected(m):
    x=np.arange(m+1)/m
    return f(x)-x*(1-x)*fpp(x)/(2*(m-1))
errs=[]
for N in [32,64,128,256,512]:
    m=N-1;r=N//2-1
    u=corrected(m);v=corrected(r)
    den=comb(m,r)
    row=[]
    for k in range(m+1):
        row.append(sum(comb(k,j)*comb(m-k,r-j)/den*v[j] for j in range(max(0,k+r-m),min(k,r)+1)))
    errs.append(np.max(np.abs(u-row)))
assert errs[-1]<errs[0]/60 and np.all(np.diff(errs)<0)
print("Exact half-lift composition and quadratic correction passed. C3 residuals",np.round(errs,8))

# Noncommuting projection test of the second-order dressing algebra.
rng=np.random.default_rng(63)
for i in range(60):
    dim=4
    C=rng.normal(size=(dim,dim))+1j*rng.normal(size=(dim,dim))
    q0=C@C.conj().T;q0/=norm(q0,2)
    D=np.eye(dim)
    B=np.linalg.inv(D+q0)
    la=1/np.sqrt(4.+i)
    ell,g,d0=rng.uniform(0.1,3,3)
    zero=np.zeros_like(B)
    de=d0*D-ell**2*B
    HH=np.block([[zero,g*D/la,zero],[g*D/la,d0*D,ell*D/la],
                 [zero,ell*D/la,(D+q0)/la**2]])
    L=np.block([[D,zero],[zero,D],[-la**2*g*ell*B@B,-la*ell*B]])
    E=np.block([[zero,g*D/la],[g*D/la,de]])
    R=np.block([[zero,zero],[-la*g*ell**2*B@B,zero],
                [zero,la*ell*(B@de+g**2*B@B)]])
    assert norm(HH@L-L@E-R)<1e-10
print("60 block-dressing algebra checks")

# Integrated phase response in the scalar carrier approximation.
# This deliberately keeps the full rapidly oscillating three-state carrier.
# It supplies free-path q_s(t) and x(t), so it is not a full-slot simulation.
a=.03
b=.42
def pulse(t):
    return np.where((t>a)&(t<b),np.sin(pi*(t-a)/(b-a))**4,0.)
def F(s,t):return q(s,t)/(1+q(s,t))
def integ(fun):return quad(fun,a,b,epsabs=1e-13)[0]
c2=2*pi/integ(lambda t:pulse(t)**2*(F(-1,t)-F(1,t)))
h=c2*integ(lambda t:pulse(t)**2*F(1,t))/integ(lambda t:pulse(t)**2)
# x is strictly monotone over the experiment. The pulse here is f(x) with
# inverse time arcsin(sqrt(x))/omega−tau on its support.
for s in [1,-1]:
    ph=integ(lambda t:pulse(t)**2*(c2*F(s,t)-h))/2
    assert abs(np.exp(-1j*ph)-s)<1e-10

def marker(N,sgn,on,steps=2048):
    g=1.5
    omega_R=g*np.sqrt(N)
    dt=.55/steps
    t=(np.arange(steps)+.5)*dt
    v=pulse(t)
    H=np.zeros((steps,3,3),float)
    H[:,0,1]=H[:,1,0]=omega_R
    H[:,1,1]=.1+(c2 if on else h)*v*v
    if on:H[:,1,2]=H[:,2,1]=np.sqrt(c2*N)*v
    H[:,2,2]=N*(1+q(sgn,t))
    w,O=np.linalg.eigh(H)
    U=(O*np.exp(-1j*dt*w[:,None,:]))@O.transpose(0,2,1)
    # A common starting point of the two carriers is enough for this test.
    psi=np.array([1.+0j,0.,0.])
    for u in U:psi=u@psi
    return psi
def errors(N,steps):
    vals=[]
    for s in [1,-1]:
        v=marker(N,s,True,steps)
        w=marker(N,s,False,steps)
        vals.append(norm(v-s*w)**2/4)
    return np.array(vals)
for N in (10**4,10**6,10**8):
    errs=errors(N,4096)
    print(f"Reduced carrier at N={N}, pointer errors at t=.55",errs)
    if N==10**8:
        assert max(errs)<1e-3
        assert max(abs(errors(N,8192)-errs))<1e-5
print('Internal reading checks passed.')
