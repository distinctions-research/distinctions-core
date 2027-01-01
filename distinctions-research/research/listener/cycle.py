"""The closed electronic cycle and an independent propagator test."""
import numpy as np
from scipy.integrate import quad
from scipy.special import betainc
from scipy.linalg import expm
d=.48
v=1/3
P=3*np.pi
omega=2/3
start=-3*d
delta=.04
T=.36
arrival=(d+delta/2)/(1-v)
def ramp(x):return betainc(5,5,np.clip(x,0.,1.))
def profile(t,l,r,w):
    return ramp((np.minimum(t-l,r-t))/w)
def p(t):return profile(t,.06,.34,.06)
def unit(t):return profile(t,0.,np.pi+delta,delta)
def integral_ramp(z):
    y=np.clip(z,0.,1.)
    return y*ramp(y)-.5*betainc(6,5,y)+np.maximum(z-1,0.)
def flight(t):
    return delta*(integral_ramp(t/delta)-integral_ramp((t-np.pi)/delta))
def mismatch(t,s):return .5*np.sin(d+v*t-s*flight(t))**2
def build(t):
    return np.pi/4*(profile(t,-1.3,-.18,.20)-profile(t,4,5.12,.20))/.92
def integrate(fun):return quad(fun,.06,.34,points=[.12,.28],epsabs=1e-13,epsrel=1e-12)[0]
def coeff(eta=1):
    f=lambda s:integrate(lambda t:p(t)**2/(eta+mismatch(t,s)))
    fp,fm=f(1),f(-1)
    a2=np.pi/(fp-fm)
    b2=a2*fm*eta/integrate(lambda t:p(t)**2)
    return a2,b2
def phase(t,s,eta=1):
    a2,b2=coeff(eta)
    return quad(lambda u:p(u)**2*(a2/(eta+mismatch(u,s))-b2/eta),.06,max(min(t,.34),.06),points=[.12,.28],epsabs=1e-12)[0]

def finite(N,s,n,eta=1):
    # Two paths, each with vacuum and bright amplitudes. Keep all scalar phases.
    c,b=np.sqrt(coeff(eta))
    dt=.28/n
    t=.06+dt*(np.arange(n)+.5)
    mask=p(t)
    def evolve(strength,q):
        D=N*(eta+q)
        h=np.sqrt(N)*strength*mask
        gap=np.hypot(h,D/2)
        ph=np.exp(-1j*dt*D/2)
        u=ph*np.cos(gap*dt)
        z=-1j*ph*np.sin(gap*dt)/gap
        a=u-D*z/2
        m=h*z
        b=u+D*z/2
        x,y=1.,0.
        bright=[]
        for k in range(n):
            x,y=a[k]*x+m[k]*y,m[k]*x+b[k]*y
            bright.append(abs(y)**2)
        assert abs(abs(x)**2+abs(y)**2-1)<2e-9
        return x,y,np.array(bright)
    x,y,m=evolve(c,mismatch(t,s));X,Y,M=evolve(b,0.)
    return abs(X-s*x)**2/4,np.max((m+M)/2),(abs(y)**2+abs(Y)**2)/2
def scalar():
    assert abs(flight(P+start)-np.pi)<1e-12
    assert abs(mismatch(arrival,1))<1e-12
    assert abs(phase(T,1)-np.pi)<1e-10 and abs(phase(T,-1))<1e-10
    a2,b2=coeff()
    print('a² b²',a2,b2,'arrival',arrival)
    for s in (1,-1):
        print('s',s,'N / write probability / max sampled bright / final bright / step change')
        for N in (4096,16384,65536,262144):
            n=max(8192,N//4)
            x=np.array(finite(N,s,n));y=np.array(finite(N,s,n//2))
            print(N,*x,'step change',np.max(abs(x-y)))
            assert np.max(abs(x-y))<1e-5
        assert x[0]>.999 and x[1]<.001
if __name__=='__main__': scalar()
