"""The closed oscillator. Independent phase-space integration, without rotating coordinates."""
from scipy.integrate import solve_ivp
import numpy as np
from math import pi
import sympy as S
a,l,t,Q,w,M,V,s=S.symbols('a l t Q w M V s',real=True)
A=a*S.cos(t)-l*S.sin(t)/(M*w)
L=l*S.cos(t)+M*w*a*S.sin(t)
H=l*l/(2*M)+M*w*w*a*a/2+A*Q+s*S.sin(t)*V
def dot(F):
    return S.trigsimp(F.diff(a)*H.diff(l)-F.diff(l)*H.diff(a)+w*F.diff(t))
assert dot(A)==0 and dot(L)==-Q
assert S.trigsimp(L**2+(M*w*A)**2-l*l-(M*w*a)**2)==0
print('Exact quadrature and sensor energy identities passed.')
def cycle(freq=1.2, detuning=0., mass=1., gain=.3, lam=.25, p0=0.,turns=10):
    w=freq
    wo=w+detuning
    assert wo>0
    def rhs(_,z):
        t,I,a,l,x,p,y,r=z
        c,d=np.cos(t),np.sin(t)
        A=a*c-l*d/(mass*wo)
        G=p+r+lam*x
        return [w,(a*d+l*c/(mass*wo))*p-gain*c*G,
            l/mass-d*p/(mass*wo),-mass*wo**2*a-c*p,
            A+gain*d,-gain*d*lam,gain*d,0.]
    T=2*pi/w
    samples=np.linspace(0,T*turns,turns*100+1)
    sol=solve_ivp(rhs,[0,T*turns],[0,1.e4,0,0,0,p0,0,-p0],method='DOP853',
                  rtol=2.e-12,atol=2.e-13,t_eval=samples)
    assert sol.success
    t,I,a,l,x,p,y,r=sol.y
    A=a*np.cos(t)-l*np.sin(t)/(mass*wo)
    E=(l*l+(mass*wo*a)**2)/(2*mass)
    H=w*I+E+A*p+gain*np.sin(t)*(p+r+lam*x)
    err=np.max(abs(H-H[0]))
    assert np.min(I)>0 and err<2.e-7
    if detuning==0:
        tau=gain*(1-np.cos(t))/w
        B=-p0*samples+lam*gain*(t-np.sin(t))/(w*w)
        energy_expected=B**2/(2*mass)
        err=max(err,np.max(abs(x-tau)),np.max(abs(y-tau)),np.max(abs(p-(p0-lam*tau))))
        assert np.max(abs(x[::100]))<1.e-7
    else:
        assert lam==0
        energy_expected=(2*p0*np.sin(detuning*samples/2)/detuning)**2/(2*mass)
    err=max(err,np.max(abs(E-energy_expected)))
    assert err<2.e-7
    return err
errors=[]
for gain in [0,.03,.3]:
    for mass in [.8,1.3]:
        for lam in [0,.25,-.4]:
            for p0 in [0,.16]:
                errors.append(cycle(gain=gain,mass=mass,lam=lam,p0=p0))
for delta in [-.2,.08,.5]:
    errors.append(cycle(detuning=delta,p0=.3,lam=0,turns=30))
print(len(errors),'Hamiltonian trajectories. Maximum absolute energy or trajectory discrepancy',max(errors))

