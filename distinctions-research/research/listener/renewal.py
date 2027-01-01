"""Finite checks for the random-marker detector. Run with Python 3, NumPy and SciPy."""
from math import pi, sin, cos, tan, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from scipy.optimize import brentq
from scipy.special import gammaln

d,v,T=.4,1/3,.3
P=3*pi
tau=d/v
x0,x1=.2,.33
q=lambda x: .5*np.sin(x)**2
J=lambda T:quad(lambda t:q(d+(1+v)*t)-q(d-(1-v)*t),0,T,epsabs=2e-14)[0]
root=brentq(lambda x:tan(x/2)-x,2,2.9)
eff=(1-cos(root))/root
X=np.array([[0,1],[1,0]],complex)
Y=1j*np.array([[0,-1],[1,0]],complex)
Z=np.diag([1.,-1.])
I=np.eye(2)
def op(a,i):
    return np.kron(np.kron(np.eye(2**i),a),np.eye(2**(2-i)))
def ss(i,j):
    return sum(op(a,i)@op(a,j) for a in (X,Y,Z))
Qp,Qm,Qr=[(np.eye(8)-ss(i,j))/4 for i,j in ((0,1),(0,2),(1,2))]
S,U,V=[op(X,i) for i in range(3)]
def geometry():
    C=(ss(0,1)+ss(0,2)+ss(1,2))/3
    np.testing.assert_allclose(C@C,np.eye(8),atol=1e-14)
    assert abs(np.trace(C))<1e-14
    for a in (X,Y,Z):
        z=sum(op(a,j) for j in range(3))
        np.testing.assert_allclose(C@z,z@C,atol=1e-14)
    for ang in (.1,.3,1.57):
        overlap=np.trace(expm(-1j*ang*C))/8
        assert abs(abs(overlap)**2-cos(ang)**2)<2e-15
    # Encoded invariant control in three spins of total spin 1/2.
    F=(np.eye(8)-C)/2
    W=-(np.eye(8)+ss(0,1))/2
    B=(ss(0,2)-ss(1,2))/(2*sqrt(3))
    np.testing.assert_allclose(F@B@B,F,atol=1e-14)
    np.testing.assert_allclose(F@(W@B+B@W),0,atol=1e-14)
    print('Invariant packet and exchange-encoded control algebra verified.')
def price():
    print('x*',root,'efficiency',eff)
    grid=np.linspace(.0001,30,10000)
    assert np.max((1-np.cos(grid))/grid)<=eff+1.e-9
    for dist in (.4,.7,1.):
        p=(1-sqrt(1-dist**2))/(1-cos(root))
        assert abs(p*cos(root)+(1-p)-sqrt(1-dist**2))<1.e-14
        assert abs(p*root*eff-(1-sqrt(1-dist**2)))<1.e-14
    for t in (T,.15,.075,.0375,.01875,.009375):
        print('T',t,'T^2 * exact optimum marked launch price',t*t*q(d)/(J(t)*eff))
    limit=tan(d)/(2*eff);print('limit',limit)
    assert abs(t*t*q(d)/(J(t)*eff)-limit)<.003
def direct(L,signs,t,three=False):
    # A fixed marked position is omitted. All n=L-1 others are identical.
    # Compute conditional lane states, retaining phases before raising overlap to n.
    n=L-1
    if three:
        rate=root/J(T); p=1/(1-cos(root))
        weights=[p/2,p/2,1-p]
        idle=(rate*P/4)%(2*pi)/P  # to protect repetition, drops for single-shot optimum
        rates=[rate*Qp,rate*Qm,idle*np.eye(8)]
    else:
        rate=pi/(2*J(T)); a=8*pi/(3*sin(4*d+4*T/3))
        weights=[.5,.5]
        rates=[rate*Qp+a*np.eye(8)/4,rate*Qm+a*Qr]
    states=[]
    for term in rates:
        h=v*(U-V)+term/n
        w=expm(-1j*tau*h)[:,0]
        for s in signs[:-1]:w=expm(-1j*P*(h+s*S))@w
        w=expm(-1j*t*(h+signs[-1]*S))@w
        states.append(w/np.linalg.norm(w))
    vectors=np.array(states)
    gram=(vectors@vectors.conj().T)**n
    rho=gram*np.sqrt(np.outer(weights,weights))
    np.testing.assert_allclose(np.trace(rho),1,atol=1.e-7)
    return rho
def td(a,b):
    return .5*np.sum(abs(np.linalg.eigvalsh(a-b)))
def finite():
    print('Exact coherent detector on one marker and paired ages')
    print('L   probability via X    optimal via three paths    one-cycle reset error    5-use errors')
    for L in [128,512,2048,8192,32768,131072,524288,2097152,8388608,33554432]:
        a,b=[direct(L,[s],T) for s in (1,-1)]
        c,e=[direct(L,[s],T,True) for s in (1,-1)]
        success=.5+.25*np.trace(X@(a-b)).real
        tri=.5+.5*td(c,e)
        reset=td(direct(L,[1],P),direct(L,[1],0))
        seq=[1,-1,-1,1]
        aa,bb=[direct(L,seq+[s],T) for s in (1,-1)]
        err=.5-.25*np.trace(X@(aa-bb)).real
        print(L, ' '.join(f'{z:.8f}' for z in (success,tri,reset,err)))
    assert success>.99 and tri>.99 and reset<.01 and err<.02
def filtered(y,n=0):
    lo,hi=q(x0),q(x1)
    u=np.clip((y-lo)/(hi-lo),0,1)
    w=4*u*(1-u)
    f=w**6
    if not n:return f
    fpp=(30*w**4*16*(1-2*u)**2-48*w**5)/(hi-lo)**2
    return np.maximum(0,f-.5*y*(1-y)*fpp/n)
def hyper(n,m,k):
    # compute the lift of the nonzero coefficients of the smaller filter
    k=k[:,None]
    f=filtered(np.arange(m+1)/m,m)
    r=np.flatnonzero(f)
    g=gammaln(np.arange(n+2)+1.)
    def bc(a,b):
        return np.where((b>=0)&(a>=b),g[a]-g[b]-g[a-b],-np.inf)
    return np.exp(bc(k,r)+bc(n-k,m-r)-bc(n,m))@f[r]
def pulse():
    mass=quad(lambda x:filtered(q(x)),x0,x1,epsabs=2.e-14)[0]
    strength=(1-v)*pi/mass
    begin=(d-x1)/(1-v); end=(d-x0)/(1-v)
    arr=d/(1-v); stop=(d+x0)/(1-v)
    print('smooth gate strength',strength,'arrival',arr,'plateau',end,stop)
    def sweep(ang,rate,t):
        # split at every critical angle to catch even a narrow compact support
        critical=[(i*pi+sg*r-ang)/rate for i in range(-6,7) for sg in (-1,1) for r in (x0,x1)]
        knots=sorted(k for k in critical if 0<k<t)
        return strength*quad(lambda u:filtered(q(ang+rate*u)),0,t,points=knots,limit=200)[0]/pi
    assert abs(sweep(0,v,tau)-2)<1.e-11
    for s in (1,-1):
        for t in (end,arr,stop):
            assert abs(sweep(d,v-s,t)-(1+s)/2)<2.e-11
        assert abs(sweep(d,v-s,P)-4)<2.e-11
    print('Phases checked at prelaunch, early interval endpoints, encounter and return.')
    print('L   sampled norm of micro replacement residual / strength   L^2 times that residual')
    for L in (512,2048,8192,32768,131072,524288):
        n=L-1;m=L//2-1;k=np.unique(np.round(np.linspace(0,.13,351)*n).astype(int));y=k/n
        err=np.max(abs(filtered(y,n)-hyper(n,m,k)))
        print(L,err,L**2*err)
    assert err<.0005
if __name__=='__main__':
    geometry();price();finite();pulse()

def cycles(L,r):
    # Bare evolution for alternating inputs, ignoring previous measurement.
    # Bound the complete measured sequence by the sequential projection inequality.
    n=L-1;rate=pi/(2*J(T));lam=rate/n
    Mp=(np.eye(8)+Qp-S@Qp@S)/2
    Mm=(np.eye(8)+Qm-S@Qm@S)/2
    H=np.array([v*(U-V)+lam*M for M in (Mp,Mm)])
    E=[expm(-1j*tau*(h-lam*np.eye(8)/2))[:,0] for h in H]
    evol={(t,s):[expm(-1j*t*(h-lam*np.eye(8)/2+s*S)) for h in H]
          for t in [T,P] for s in [-1,1]}
    def normalized(y):return y/np.linalg.norm(y)
    x=expm(-1j*tau*v*(U-V))[:,0]
    u=-normalized(evol[P,1][0]@x)
    ov=np.vdot(x,u)
    # Stable product-vector error from the residual square plus the mean phase.
    logamp=.5*np.log1p(-np.linalg.norm(u-ov*x)**2)*n
    ang=np.angle(ov)*n
    ret=sqrt(-2*np.expm1(logamp)+4*np.exp(logamp)*sin(ang/2)**2)
    p=[]
    for j in range(r):
        s=(-1)**j
        a,b=[normalized(w@z) for w,z in zip(evol[T,s],E)]
        p.append((1+s*(np.vdot(a,b)**n).imag)/2)
        E=[normalized(w@z) for w,z in zip(evol[P,s],E)]
    return ret,max(p),min(1.,4*sum(p))
if __name__=='__main__':
    print('Echo correction: ideal one-cycle state error; maximum bare late failure; upper bound on total failure for 32 reads')
    for level in (12,14,16,18,20,22):
        L=2**level
        x,y,z=cycles(L,32)
        print(L,x,y,z)
    assert x<1.e-5 and y<.001 and z<.01
