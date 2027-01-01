"""Reduced work inequalities and the dressed example with zero energy variance."""
import numpy as np
from scipy.integrate import quad
from figures import q,d,diff
def factor(t):
    return np.sin(2*d)*np.sin(2*t)/np.sqrt(np.sin(2*d)**2-np.sin(2*t)**2)
def integral(T):
    return quad(lambda t:(q(t,-1)-q(t,1))/np.sqrt(q(t,1)*q(0,1)),0,T)[0]
def check(T,N=65536,n=32768):
    c2=np.pi/diff(T); b=np.sqrt(c2*N);dt=T/n
    def ham(t,s):return np.array([[c2,b],[b,N*(1+q(t,s))]])
    eig,u=np.linalg.eigh(ham(0,1));x=u[:,0]
    E=eig[0]
    assert abs(E-x@ham(0,1)@x)<1e-8
    assert np.linalg.norm(ham(0,1)@x-E*x)<1e-8
    def path(s):
        t=(np.arange(n)+.5)*dt
        z=(c2-N*(1+q(t,s)))/2
        w=np.hypot(z,b);ph=np.exp(-1j*(c2-z)*dt)
        co=ph*np.cos(w*dt);si=-1j*ph*np.sin(w*dt)/w
        a,h,v=co+z*si,b*si,co-z*si
        i,j=x
        for k in range(n):i,j=a[k]*i+h[k]*j,h[k]*i+v[k]*j
        y=np.array([i,j])
        # Bypass energy equals E, so include only the active half for work.
        W=(np.vdot(y,ham(T,s)@y).real-E)/2
        assert s*W<0
        return y,abs(W)
    a,l=path(1);b_,r=path(-1)
    overlap=abs((1+np.vdot(a,b_))/2)
    assert 1-overlap<=factor(T)*np.sqrt(l*r)+1e-7
    assert 1-overlap<=E*integral(T)+1e-7
    print('T',T,'E0',E,'W+',l,'W-',r,'trace distance',np.sqrt(1-overlap**2))
    # N -> infinity with dressed preparation, followed by short T
    h=lambda t,s:q(t,s)/(1+q(t,s))
    E_inf=c2*h(0,1)
    W_inf=np.sqrt(np.prod([c2*abs(h(T,s)-h(0,s))/2 for s in (-1,1)]))
    return E_inf*T*T,W_inf*T
if __name__=='__main__':
    for T in (.36,.18,.09,.045,.0225,.01125):
        x,y=check(T);print('N infinite: E*T^2 and W*T',x,y)
    assert abs(y-np.pi/2)<.004
    assert abs(x-np.pi/2*(1+q(0,1))*np.tan(d))<.004
    assert abs(integral(1e-5)*1e10-2/np.tan(d))<.001
