"""Finite checks of clock. No external data. Requires NumPy and SciPy."""
from math import pi
import numpy as np
from scipy.integrate import quad

D=.48
def q(t,s,d=D):
    return .5*np.sin(d-s*t)**2

def h(x):
    return -1/(1+x)

def phase(interval,d=D):
    a,b=interval
    phases=np.array([quad(lambda t:h(q(t,s,d)),a,b,epsabs=1e-13)[0] for s in (1,-1)])
    c2=pi/(phases[1]-phases[0])
    return c2,phases*c2

def U(angles):
    # Reduced pair-of-reports space. Each page either blank, ++ or --.
    # Use the X basis of the working qubit, then collect two rows per page.
    a=np.eye(6,dtype=complex)
    zero=np.array([1.,1.])/np.sqrt(2)
    for i,b in enumerate(angles):
        v=np.zeros(6,complex)
        v[:2]=[1,np.exp(-1j*b)]
        v[:2]/=np.sqrt(2)
        v[(2*i+2):(2*i+4)]=-zero
        a-=np.outer(v,v.conj())
    np.testing.assert_allclose(a@a,np.eye(6),atol=1e-11)
    return a

def gatecoeff():
    # Two pages, active plus guard. R1=I and R2 interchanges them.
    a=np.eye(12,dtype=complex); a[:6,:6]=U(phase((0,T/4))[1])
    R=np.kron(np.array([[0,1],[1,0]]),np.eye(6))
    return R,a,np.array([((np.eye(12)+R)@(np.eye(12)+a))/4,
                         (R-a)/2,
                         ((np.eye(12)-R)@(np.eye(12)-a))/4])

def check_gates():
    R,a,w=gatecoeff()
    for theta in np.linspace(0,2*pi,17):
        z=np.exp(1j*theta)
        b=z**3*(w[0]+1j*z*w[1]+z**2*w[2])
        np.testing.assert_allclose(b.conj().T@b,np.eye(12),atol=1e-11)
        if abs(theta-pi/2)<1e-7:
            np.testing.assert_allclose(b,-1j*a,atol=1e-11)
        elif abs(theta-3*pi/2)<1e-7:
            np.testing.assert_allclose(b,1j*R,atol=1e-11)
    print('Unitary switch interpolation and both crossing orientations passed.')

def transfer(m,k,steps,r=.9):
    # B=1, simultaneous independent columns for signs + and -.
    # Exact frozen M with W, split symmetrically against the phase term.
    _,_,w=gatecoeff()
    dt=T/steps
    ts=(np.arange(steps)+.5)*dt
    theta=2*pi*ts/T
    z=np.exp(1j*theta)
    g=k*r**3
    de=m*r*np.cos(theta)/2
    omega=np.hypot(de,g)
    p=np.exp(-1j*de*dt)
    c=np.cos(dt*omega)
    s=-1j*np.sin(dt*omega)/omega
    u,v,a=p*(c-de*s),p*s*g,p*(c+de*s)
    c2,_=phase((0,T/4))
    p=np.exp(-.5j*dt*c2*h(q(ts[:,None],np.array([1,-1]))))
    x=np.zeros((12,2),complex); y=x.copy()
    x[:2]=1/np.sqrt(2)
    # Simultaneously estimate scalar nonadiabatic error.
    l,b=1+0j,0j
    for j in range(steps):
        f=z[j]
        W=f**3*(w[0]+1j*f*w[1]+f**2*w[2])
        x[1]*=p[j]
        x,y=u[j]*x+v[j]*(W.conj().T@y),a[j]*y+v[j]*(W@x)
        x[1]*=p[j]
        l,b=u[j]*l+v[j]*b,a[j]*b+v[j]*l
    np.testing.assert_allclose(np.linalg.norm(np.vstack([x,y]),axis=0),1,atol=1e-8)
    # Require zero switch, advanced cursor, correct double report AND ready phase.
    good=[abs(x[(8+2*j):(10+2*j),j].sum())**2/2 for j in range(2)]
    return np.array(good+[1-abs(b)**2])

def check_multi():
    # Exact intended arc actions, before finite switching corrections.
    for B in (1,2,3,5):
        p=T/B
        for j in range(B):
            c2,angles=phase((max(0,j*p-p/4),j*p+p/4))
            assert c2>0
            gate=U(angles)
            for i,angle in enumerate(angles):
                x=np.zeros(6,complex);x[:2]=[1,np.exp(-1j*angle)]
                x/=np.sqrt(2)
                goal=np.zeros(6);goal[(2+2*i):(4+2*i)]=1/np.sqrt(2)
                np.testing.assert_allclose(gate@x,goal,atol=1e-10)
    print('All ideal writes reset phase and duplicate labels on 1, 2, 3 and 5 tracks.')

def check_tag():
    # Exact whole-archive lift of the charge-conditioned clock on small registers.
    # Sample either ordered half-words or ordered pairs, both exactly.
    from itertools import permutations
    a=np.array([0,1,1,0,0,1,0,0])
    x=np.array([1,-1,1,-1,1,-1,1,1])
    def bilinear(ids):
        return np.mean([a[i]*x[j] for i,j in permutations(ids,2)])
    np.testing.assert_allclose(np.mean([bilinear(t) for t in permutations(range(8),4)]),
                               bilinear(range(8)),atol=1e-15)
    # Norms of empirical clock fluctuations on the free product.
    for L in (16,256,4096,65536):
        n=round(L**(3/8))
        coef=np.full(L,n/(L-1.))
        coef[:n]-=1/(L-1.)
        np.testing.assert_allclose(coef.sum(),n,atol=1e-10)
        assert np.linalg.norm(coef)<=2*n/np.sqrt(L)
    print('Exact finite tag lift and donor concentration checks passed.')

T=.445
if __name__=='__main__':
    check_tag()
    check_gates()
    check_multi()
    for i,m in enumerate((12000,120000,1200000)):
        k=round(m**(2/3))
        n=(4096,16384,49152)[i]
        old=transfer(m,k,n);now=transfer(m,k,2*n)
        print('m',m,'k',k,'joint successes (+,-), scalar return',now,'grid change',np.max(abs(old-now)))
        assert np.max(abs(old-now))<3e-3
    assert min(now)>.95
