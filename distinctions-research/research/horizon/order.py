"""Order-of-contact example and independent checks of the two clock estimates."""
from math import sqrt,pi,sin,ceil
import numpy as np
from scipy.integrate import quad
from scipy.stats import binom
from scipy.linalg import expm
import mpmath as mp

def test_order():
    mp.mp.dps=64
    a,b=mp.mpf(2),mp.mpf('.3')
    for order in range(6):
        # compress the m driven spins into the permutation-symmetric basis
        m=order
        free=mp.matrix(2*(m+1))
        for h in range(1,m+1):
            for z in (0,1):
                i=2*h+z
                free[i,i-2]=free[i-2,i]=mp.sqrt(h*(m-h+1))
        def overlap(t,sign):
            def vector(r):
                h=free.copy()
                h[2*m,2*m+1]=sign*a-1j*r*b
                h[2*m+1,2*m]=sign*a+1j*r*b
                return mp.expm(-1j*t*h)[:,0]
            return (vector(-1).H*vector(1))[0]
        N=10**(3*(2*m+2))
        x=mp.mpf('0.001')
        u=overlap(x,1)
        v=overlap(x,-1)
        expected=mp.exp((-2*b*b+2j*a*b)/(m+1)**2)
        got=u**N
        assert abs(got-expected)<mp.mpf('.000002')
        assert abs(v-mp.conj(u))<mp.mpf('1e-50')
        assert abs(got.imag)>mp.mpf('.01')
        print("m",m,"gap",mp.nstr(got.imag,11),"limit",mp.nstr(expected.imag,11))

def clock():
    # Verify free clock residual in the number/auxiliary sector, including exclusion.
    rng=np.random.default_rng(4721)
    for N in range(2,9):
        for t in rng.uniform(0,.3,10):
            omega=2.7
            w=omega*t
            # y_{b} acting on free product has mean sin(w), orthogonal part norm |cos(w)|.
            # The orthogonal parts at different sites are mutually orthogonal.
            A=(np.ones((N,N))-np.eye(N))/(N-1)
            L=np.ones((N,1))
            for slotvec in (np.array([1,0]),np.array([0,1]),np.array([1,1])/sqrt(2)):
                def act(weights):
                    return np.r_[slotvec[1]*weights.sum()/sqrt(N),slotvec[0]*weights]
                base=act(np.ones(N))
                assert abs(np.linalg.norm(base)-sqrt(N))<1e-12
                R2=(np.sin(w)-w)**2*N+np.cos(w)**2*sum(np.linalg.norm(act(col))**2 for col in A.T)
                assert sqrt(R2)<=3+sqrt(N)*abs(w)**3/6
    # Clock time width via binomial CDF, both thresholds and common price.
    def p(v):return sin(pi*v*v/2)**2
    for x in (.8,.92):
        for m in [10,100,1000,10000]:
            k=ceil(p(x)*m)
            def err(v):
                return sqrt(binom.cdf(k-1,m,p(v)) if v>=x else binom.sf(k-1,m,p(v)))
            area=quad(err,0,1,points=[x],epsabs=1e-10)[0]
            assert area*sqrt(m)<2
            print("mask",x,"m",m,"root-scaled integrated norm",round(area*sqrt(m),6))
    for j in (10**8,10**12,10**16):
        D=sqrt(3)*(pi*pi/(6*j))**.25*quad(lambda z:1/sqrt(1+z**4),0,1)[0]
        m=ceil(j**1.25)
        price=2*sqrt(2*pi*m)/D
        assert 4*j+4+price<6*j
        print("j",j,"clock fraction",price/(6*j),"command factor",j*D*D/sqrt(m))

def rms():
    I=np.eye(2); X=np.array([[0.,1.],[1.,0.]]);Y=1j*np.array([[0.,-1.],[1.,0.]])
    Z=np.diag([1.,-1.]);p=np.diag([0.,1.]);ket=np.eye(4)[:,0]
    Q=.5*np.array([[0,0,0,0],[0,1,-1,0],[0,-1,1,0],[0,0,0,0]])
    g=.5;kg=26.9780507105
    for j in (2.,11.,100.,1000.):
        for r in (-1,1):
            f=g*(np.kron(X,I)+r*np.kron(I,Y));amp=np.kron(Z-I,I)
            for t in (.001,.01,.03,.1):
                def run(s,k):
                    return expm(-.2j*t*(f+s*j*amp+k*Q))@expm(-.8j*t*(f+k*Q))@ket
                def prob(h,v):return np.vdot(v,h@v).real
                def S(v):return prob(np.kron(p,I),v)
                assert abs(S(run(1,0))-S(run(-1,0)))<1e-12
                for s in (-1,1):
                    v=run(s,kg)
                    assert np.linalg.norm(v[1:])<=sqrt(2)*g*t+1e-12
                    assert abs(S(v)-S(run(s,0)))<=2*kg*g*g*t**3+1e-12
                    assert abs(prob(Q,v)-prob(Q,run(0,0)))<=2*(kg+2*j)*g*g*t**3+1e-12
                    for b,u in [(np.kron((X+1j*Y)/2,I),-1j*g),(np.kron(I,(X+1j*Y)/2),r*g)]:
                        h=f+s*j*amp+kg*Q
                        assert np.linalg.norm((1j*(h@b-b@h)-u*np.eye(4))@ket)<1e-12
    print("Track and position bounds checked on both branches of both signs.")
if __name__=='__main__':
    test_order(); clock(); rms()
