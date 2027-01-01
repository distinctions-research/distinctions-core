"""Self-gravitating round models, two exact-limiting experiments and internal clock estimates."""
import numpy as np
from scipy.integrate import quad, solve_ivp
from math import pi,sin,cos,sqrt,atan,log,exp
V=pi**2
d=atan(.5); q=.1; kap=.4; h=pi/3
lam=pi/(kap*h**2)
sig=sqrt(q*(1-q))
def f(t):
    if t<0 or t>2*h:return 0
    return sin(3*t)**2*(1 if t<h else -1)
def integrate(u):
    return sum(quad(u,a,b,epsabs=1e-12)[0] for a,b in [(0,h),(h,2*h),(2*h,pi)])
def err(m,n):
    Ec=lam*3*pi*(sig*pi+kap*pi*pi/2)/sqrt(m)
    En=lam*((1+lam*h)*pi**2/2+pi**3/3)/sqrt(n)
    # If clock count >=7/8 the two outputs have been copied
    tail=1/(2*sqrt(m)*(sin(5*pi/12)**2-7/8))
    return Ec,En,2*tail
def expansion(C,N=1,alpha=1,B=1,rho=1):
    P=N*C/V
    a=(P/rho)**.25
    k=3*alpha/a**2
    assert k<2*sqrt(B*rho)
    # z=a_initial/a, -dz/d(eta*a_initial)=sqrt((B+rho*z⁴-k z²)/(3 alpha))
    density=lambda z:sqrt(3*alpha/(B+rho*z**4-k*z**2))
    future=quad(density,0,1)[0]/a
    whole=quad(density,0,np.inf)[0]/a
    def proper(eta):
        assert eta<future
        ode=solve_ivp(lambda u,y:[-1/density(y[0]),1/y[0]],(0,a*eta),[1.,0.],
                      method='DOP853',rtol=1e-12,atol=2e-14)
        z,tau=ode.y[:,-1]
        assert z>0
        assert abs(quad(density,z,1)[0]-a*eta)<1e-9
        assert abs(tau-quad(lambda z:density(z)/z,z,1)[0])<1e-9
        return tau,z
    return a,future,whole,proper
def one_step(g,eta,s):
    # logical two-letter state, single slot overlap
    from scipy.linalg import expm
    psi=np.array([np.exp(-1j*d),np.exp(1j*d)]*2)/2
    v=np.array([0,1,-1,0])/sqrt(2)
    J=np.diag([1,1,-1,-1])
    M=np.outer(v,v)
    a=expm(-1j*eta*(s*J+g*M))@psi
    b=expm(-1j*eta*(s*J+g*q*np.eye(4)))@psi
    return np.vdot(b,a)
def fixedY(n,tau=3,g=5/6):
    return .5+.25*(one_step(g,tau/sqrt(n),1)**n-one_step(g,tau/sqrt(n),-1)**n).imag
if __name__=='__main__':
    assert abs(integrate(f))<1e-12
    assert abs(lam*kap*integrate(lambda x:x*f(x))+pi/2)<1e-12
    for n in [64,256,1024,4096,16384,65536,262144,2**24]:
        a,fut,whole,prop=expansion(13/12,n)
        tau,z=prop(3/sqrt(n))
        print("N=%d  a0=%.7f  future=%.8f  whole=%.8f  read=%.8f  proper=%.8f z=%.7f win=%.10f"%
              (n,a,fut,whole,3/sqrt(n),tau,z,fixedY(n)))
        assert fixedY(n)>.86
    assert abs(fixedY(64)-.86445546828)<1e-11
    for m,n in [(10**8,10**14),(10**9,10**16)]:
        C=1+lam+m/2+1
        a,fut,whole,prop=expansion(C,n)
        read=pi/sqrt(n)
        print("clock m, N, C, a0, future, whole, plateau-end, proper, z:",m,n,C,a,fut,whole,read,*prop(read))
        print("analytic errors",err(m,n),"success at least",1-sum(err(m,n))**2)
        assert read<fut<whole<d
        assert sum(err(m,n))<.032
        assert 3/a**2<1 and a*read<.1
    # Small- and large-size asymptotic thresholds
    for j in range(64):
        M=5+j;B=0.07+j/100
        alpha=1+j/200
        C=M*alpha**2/B*V
        a,fut,whole,prop=expansion(C,alpha=alpha,B=B,rho=B)
        assert abs(whole-2*fut)<1e-11
        assert abs((M*alpha**2/B)*B-M*alpha**2)<1e-8
    print('64 symmetric horizon integrals and echo test passed')
