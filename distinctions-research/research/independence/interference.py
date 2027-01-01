"""Test tomography using only scalar signed energy changes at positive times."""
import numpy as np
from scipy.linalg import expm
from numpy.linalg import norm
from numpy.polynomial.legendre import leggauss
def receipt(H,psi,j,sign):
    y=psi.copy();y[j]*=1j*sign
    return (np.vdot(y,H@y)-np.vdot(psi,H@psi)).real
def arrival_change(H,psi,j,t):
    x,w=leggauss(12)
    tot=0
    for z,p in zip(x,w):
        a=expm(-1j*H*t*(z+1)/2)@psi
        tot+=p*(receipt(H,a,j,1)-receipt(H,a,j,-1))*t/4
    return tot
def read(H,path,t):
    i=path[0]; j=path[-1]
    m=len(path)-1; D=2*m-2
    U=expm(-1j*t*H)
    total=0j
    for theta in 2*np.pi*np.arange(2*D+1)/(2*D+1):
        z=np.exp(1j*theta)
        psi=np.eye(len(H),dtype=complex)[:,i]
        for v in path[1:-1]:
            psi=U@psi
            assert v!=i
            psi[i]/=z;psi[v]*=z
        total+=arrival_change(H,psi,j,t)*z**(-D)/(2*D+1)
    expected=np.prod([U[b,a] for a,b in zip(path,path[1:])])*np.conj(U[j,i]*U[i,i]**(m-1))
    assert abs(total-expected)<5e-14
    return total
def cycle(H,path,t):
    return read(H,path,t)/(-1j*t)**(len(path)-1)
def richardson(fun,t):
    # polynomial extrapolation through four distinct positive times
    return 4*fun(t)-6*fun(2*t)+4*fun(3*t)-fun(4*t)
def loop(phi):
    h=np.zeros((4,4),dtype=complex)
    for v,u,z in [(1,0,1),(2,1,1),(3,2,1),(0,3,np.exp(1j*phi))]:
        h[v,u]=z;h[u,v]=np.conj(z)
    return h
def test():
    for phi in [0,np.pi/2,np.pi,4.2]:
        H=loop(phi)
        out=richardson(lambda t: cycle(H,[0,1,2,3,0],t),.006)
        assert abs(out-np.exp(1j*phi))<3e-6
        p=arrival_change(H,np.eye(4,dtype=complex)[:,0],2,np.pi/2)
        assert abs(p-abs(expm(-1j*H*np.pi/2)[2,0])**2)<2e-13
        print('flux',round(phi,6),'loop',complex(round(out.real,6),round(out.imag,6)),'opposite arrival',round(p,8))
    rng=np.random.default_rng(6)
    n=5
    A=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    H=(A+A.conj().T)*.23
    # Fix a gauge making all tree edges H[j,0] positive. Recover all entries.
    gauge=np.exp(-1j*np.angle(H[:,0]));gauge[0]=1
    goal=gauge[:,None]*H*gauge.conj()[None,:]-H[0,0]*np.eye(n)
    h=np.zeros_like(H);t=.003
    for j in range(1,n):
        h[j,0]=h[0,j]=np.sqrt(richardson(lambda t: read(H,[0,j],t).real/t**2,t))
        h[j,j]=-richardson(lambda t: np.angle(read(H,[0,j,j],t))/t,t)
        for i in range(1,j):
            h[j,i]=richardson(lambda t: cycle(H,[0,i,j,0],t),t)/(h[i,0]*h[0,j])
            h[i,j]=h[j,i].conjugate()
    err=np.max(abs(goal-h))
    print('Five modes, full complex reconstruction, largest entry error',f'{err:.4g}')
    assert err<3e-6
    # Explicit spin mirror transfer and the disabled branch
    for k in range(2,41):
        g=np.sqrt(np.arange(1,k+1)*np.arange(k,0,-1))/k
        h=np.diag(g,1)+np.diag(g,-1)
        assert abs(abs(expm(-1j*h*np.pi*k/2)[-1,0])-1)<1e-11
        assert abs(norm(h,2)-1)<1e-11
    print('Mirror transfers k=2 through 40 verified')
if __name__=='__main__':test()
