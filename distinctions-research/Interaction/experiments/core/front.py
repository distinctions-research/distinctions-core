"""Tests for the added path, the local speed test and a free ray across a varying profile."""
import numpy as np
import sympy as sp
from scipy.integrate import cumulative_trapezoid
from scipy.sparse import diags,kron,eye
from scipy.sparse.linalg import expm_multiply
from signals import X,Y,Z
A,B=1/16,1/32
smax=3/160
def data(s):
    t,p,r=np.arcsin(2*s),np.arcsin(-3*s/A),np.arcsin(s/B)
    a,d,e=np.cos(t),A*np.cos(p),B*np.cos(r)
    v=a+3*d+5*e
    c6=B**2/4+A**4/16+B*A**2/4*np.cos(t+r-2*p)
    return v,c6,t,p,r
def L(k,s):
    v,c6,t,p,r=data(s)
    return np.sin(k+t)+A*np.sin(3*k+p)+B*np.sin(5*k+r)
def band():
    z=sp.symbols('z',real=True)
    assert sp.expand(2*z-3*sp.chebyshevt(3,z)+sp.chebyshevt(5,z)-16*z*(1-z**2)**2)==0
    assert 24*smax<.49 and 1-4*smax**2>.98**2
    k=np.linspace(-np.pi,np.pi,4097)
    s=np.linspace(0,smax,401)
    v,c,t,p,r=data(s)
    assert np.all(np.diff(v)<0) and np.all(np.diff(c)<0)
    assert (t+r-2*p).max()<2.93
    for x in s:
        w,y,u,d,e=data(x)
        der=np.cos(k+u)+3*A*np.cos(3*k+d)+5*B*np.cos(5*k+e)
        assert abs(abs(der).max()-w)<1.e-13
        assert np.all(abs(der)<=w-(np.cos(u)/2-24*x)*np.sin(k)**2+1.e-14)
        freq=np.arange(26)*np.pi/13
        assert abs(abs(np.mean(np.exp(6j*freq)*L(freq,x)**2))**2-y)<1.e-15
    print('401 profiles, Fourier loop checks, 4097 velocities per profile passed. Length range',1/v[0],1/v[-1])
    rng=np.random.default_rng(9945)
    for _ in range(60):
        H=sum(np.kron(np.array([[1,0],[0,-1]]),T)*rng.normal() for T in (X,Y,Z))
        a=rng.normal(size=3);a/=np.linalg.norm(a)
        M=sum(c*T for c,T in zip(a,(X,Y,Z)))
        _,U=np.linalg.eigh(M)
        R=np.kron(np.eye(2),U)
        J=np.kron(np.eye(2),Z)
        V=R.conj().T@H@R
        out=(V+J@V@J)/2
        assert np.max(abs(out[::2,1::2]))<1.e-14
        assert np.max(abs(out[1::2,1::2]-np.trace(V.reshape(2,2,2,2)[:,1:,:,1:],axis1=1,axis2=3)))<1.e-14
def free_ray(N):
    # Reduce the two transverse axes by Fourier transform. z momentum is zero.
    # In the y fiber use p_y = eta in macroscopic eikonal units.
    T=.5
    h=4/N
    x=np.arange(N)*h
    kap=h**(-1/3)*2.
    s=smax*(.5+.46*np.cos(2*np.pi*x/4))
    v=data(s)[0]
    eta=.52
    px=np.sqrt(1-(eta*v)**2)
    S=cumulative_trapezoid(px,x,initial=0.)
    tau=cumulative_trapezoid(1/px,x,initial=0.)
    spin=np.stack([np.exp(-.5j*np.arcsin(eta*v)),np.exp(.5j*np.arcsin(eta*v))],axis=-1)/np.sqrt(2)
    # The half-angle gauge has real transport coefficient px'/2.
    def packet(t):
        env=np.exp(-.5*((tau-t-2.2)/.38)**2)/np.sqrt(px)
        f=(env[:,None]*spin*np.exp(1j*kap*(S-t))[:,None]).ravel()
        return f/np.linalg.norm(f)
    D=diags([1,-1,1,-1],[1,-1,1-N,N-1],shape=(N,N),dtype=float)/(2j)
    H=(kron(D,X)+kron(diags(L(h*kap*eta,s)),Y)).tocsr()
    f=expm_multiply((-1j*T/h)*H,packet(0),traceA=0.)
    assert abs(np.linalg.norm(f)-1)<1.e-9
    return np.linalg.norm(f-packet(T))
if __name__=='__main__':
    band()
    err=[free_ray(N) for N in (256,512,1024,2048,4096)]
    print('Free oblique ray, transverse Fourier fiber, leading-envelope errors',err)
    assert max(np.diff(err))<0 and err[-1]<.25
