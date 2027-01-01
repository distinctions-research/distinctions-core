"""Finite tests for resonance, recoil, signed work, and the long-wave approximation."""
import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad
from scipy.sparse import diags, kron
from scipy.sparse.linalg import expm_multiply
from maintenance import pars,delta
from math import pi
rng=np.random.default_rng(178)
X=np.array([[0,1],[1,0]])
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1,-1])
def hermitian(d):
    h=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    return (h+h.conj().T)/2
def calibration():
    for r in range(3,11):
        for _ in range(20):
            M=hermitian(r);ev,Q=np.linalg.eigh(M)
            a,b,c=ev[:3]
            z=np.sqrt((c-b)/(c-a))*Q[:,0]+np.sqrt((b-a)/(c-a))*Q[:,2]
            W=np.c_[z,Q[:,1]]
            assert np.linalg.norm(W.conj().T@M@W-b*np.eye(2))<1e-11
    # Count resolvable samples along one axis under the explicit fold example
    counts=[]
    for n in (12,16,20,24,28):
        e=2.**-n
        x=e*np.arange(round(2.5/np.sqrt(e)))
        y=2*np.cos(x)*(1-np.cos(x))
        counts.append(int((y<=e).sum()))
    assert abs(np.log2(counts[-1]/counts[0])/16-.5)<.01
    print('160 hidden-plane compressions passed. One-sided counts at the fold',counts)
    for m in (3,6):
        for _ in range(5):
            H=hermitian(m);P=np.diag([1]+[0]*(m-1))
            a=.71;U=expm(1j*a*P)
            W=(U.conj().T@H@U-U@H@U.conj().T)/(2*np.sin(a))
            assert np.linalg.norm(W-1j*(H@P-P@H))<1e-12
            def state(t):return expm(-1j*t*H)[:,1]
            x=quad(lambda t:np.vdot(state(t),W@state(t)).real,0,1.6)[0]
            assert abs(x-abs(state(1.6)[0])**2)<1e-11
    print('Signed energy integral recovers arrival probability in ten coherent trials.')
def cones():
    for _ in range(150):
        A=rng.normal(size=(3,3))
        G=A.T@A
        w=A.T@np.array([.1,.1,.2])
        p=rng.normal(size=3)
        q=rng.normal(size=3)
        energy=lambda u:w@u+np.linalg.norm(A@u)
        v=w+G@p/np.linalg.norm(A@p)
        assert v@q<=energy(q)+1e-11
        assert abs(v@p-energy(p))<1e-11
        V=(A@p)
        H=sum(vv*pa for vv,pa in zip(V,[X,Y,Z]))+w@p*np.eye(2)
        assert abs(np.linalg.eigvalsh(H)[-1]-energy(p))<1e-11
        a=.47
        # A second carrier at 47 percent of the first. Linear recoil parallel to p.
        e=1e-5
        assert abs((energy(p)-energy(p-e*p)-a*energy(e*p))/e-(1-a)*energy(p))<1e-8
    print("150 random drifted ellipsoids and collinear recoil gaps passed.")
def waves():
    # A smooth wave in x, with fixed transverse Fourier modes 1,2.
    # Compare exact evolving discrete samples against an independent spectral discretization.
    def make(n,spectral=False):
        h=2*pi/n;x=h*np.arange(n)
        def phi(z):return pi/2+.7*np.sin(x+z)
        def transverse(k,p):
            a,b,_=pars(p)
            if spectral:return k*b
            return (np.sin(k*h+a)+delta*np.sin(3*k*h+p))/h
        if spectral:
            F=np.fft.fft(np.eye(n),axis=0)/np.sqrt(n)
            dx=F.conj().T@np.diag(np.fft.fftfreq(n)*n)@F
        else:
            S=np.roll(np.eye(n),1,axis=1)
            dx=(S-S.T)/(2j*h)
        H=kron(dx,X)+kron(diags(transverse(1,phi(0))),Y)+kron(diags(transverse(2,phi(1))),Z)
        u=np.c_[np.exp(1j*x),.5*np.sin(x)+.1j].ravel()
        return H,u/np.linalg.norm(u)
    h0,u0=make(768,True)
    out=expm_multiply(-.4j*h0,u0).reshape(-1,2)
    errors=[]
    for n in (24,48,96,192,384,768):
        H,u=make(n)
        y=expm_multiply(-.4j*H,u).reshape(-1,2)
        norm=np.linalg.norm(y)
        assert abs(norm-1)<1e-9
        errors.append(np.linalg.norm(y-out[::(768//n)]*np.sqrt(768/n)))
    print("Wave errors vs Fourier reference",errors)
    assert errors[-1]<.01 and all(a>b for a,b in zip(errors,errors[1:]))
    t=np.linspace(0,pi,77);theta,v,_=pars(t)
    assert min(v)>=.625 and max(v)<=1.375
    for z in np.linspace(-pi,pi,1001):
        value=np.sin(z+theta)+delta*np.sin(3*z+t)
        target=np.sin(z)*(np.cos(theta)+delta*np.cos(t)*(3-4*np.sin(z)**2)-4*delta*np.sin(t)*np.cos(z)*np.sin(z))
        assert np.max(abs(value-target))<2e-14
if __name__=='__main__':
    calibration();cones();waves()
