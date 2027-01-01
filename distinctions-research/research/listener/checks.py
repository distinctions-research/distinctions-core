"""Independent checks of a clock pulse, sampling correction and startup costs."""
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.stats import hypergeom,binom
def g(x):return (1-x*x)**2
def corrected(x,n):return g(x)-(1-x*x)*(12*x*x-4)/(2*n)
def sample(N):
    n=N-1;m=N//2-1
    # All eigenvalues of the leave-one-out population, conditional on choosing i.
    r=np.arange(n+1)
    x=2*r/n-1
    def expectation(k):
        # Exact factorial moments of the selected number of plus signs
        out=np.ones_like(x)
        for j in range(k):out*= (r-j)*(m-j)/(n-j)
        return out
    a,b,c,d=map(expectation,range(1,5))
    u=a/m;v=(b+a)/m**2;w=(c+3*b+a)/m**3;z=(d+6*c+7*b+a)/m**4
    second=4*v-4*u+1;fourth=16*z-32*w+24*v-8*u+1
    raw=1-2*second+fourth
    fix=raw-(16*second-4-12*fourth)/(2*m)
    if N==32:
        k=np.arange(m+1)
        weight=hypergeom.pmf(k[None,:],n,r[:,None],m)
        np.testing.assert_allclose(fix,weight@corrected(2*k/m-1,m),atol=1e-12)
    return np.max(abs(raw-g(x))),np.max(abs(fix-corrected(x,n)))
def spinpulse(N):
    # Test the leading clock Hamiltonian acting on a polarized clock plus N signs.
    # H = Xsum/2 + (2/3) g(Zbar) G. Intended rotation is pi/4, wait pi.
    m=np.arange(N+1)
    x=1-2*m/N
    b=np.sqrt(m[1:]*(N-m[:-1]))/2
    p=binom.pmf(m,N,.5)
    amp=0.
    for j,w in enumerate(p):
        if w<1e-17:continue
        z=N-2*j
        e,V=eigh_tridiagonal((2/3)*g(x)*z,b)
        zeta=np.sum(V[-1]*V[0]*np.exp(-1j*np.pi*e))
        amp+=w*zeta*(1j)**N*np.exp(1j*np.pi*z/4)
    return np.sqrt(max(0,2-2*amp.real))
if __name__=="__main__":
    print("N, raw defect, corrected defect, joint vector error, scaled error")
    for n in (16,32,64,128,256,512):
        a,b=sample(n)
        e=spinpulse(n)
        print(n,a,b,e,np.sqrt(n)*e)
        assert n*n*b<24
    assert e<.2
    for N in (16,64,256,1024):
        # One tagged slot driving exchange to N-1 blank positions
        t=np.pi*np.sqrt(N-1)/2
        assert abs(np.sin(t/np.sqrt(N-1))-1)<1e-12
        assert abs(np.sum(binom.pmf(np.arange(N+1),N,.5))-1)<1e-10
