"""Finite certificates and replay. Stdlib for interval part, NumPy/SciPy for numerical checks."""
from fractions import Fraction as F
from math import factorial, isqrt, atan, sqrt, sin, cos, exp, pi
import cmath
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

# Directed rounding in a fixed integer scale. Every interval contains the target.
SCALE=10**36
class Iv:
    def __init__(self,x=0,hi=None):
        if hi is None:
            a=F(x)
            self.lo=(a.numerator*SCALE)//a.denominator
            self.hi=-((-a.numerator*SCALE)//a.denominator)
        else:
            self.lo=x; self.hi=hi
        assert self.lo<=self.hi
    def __neg__(self):
        return Iv(-self.hi,-self.lo)
    def __add__(self,y):
        y=iv(y)
        return Iv(self.lo+y.lo,self.hi+y.hi)
    def __mul__(self,y):
        y=iv(y)
        vals=[i*j for i in [self.lo,self.hi] for j in [y.lo,y.hi]]
        return Iv(min(vals)//SCALE,-((-max(vals))//SCALE))
    def __sub__(self,y):return self+(-iv(y))
    def __rsub__(self,y):return -self+iv(y)
    __radd__=__add__
    __rmul__=__mul__
    def square(self):
        if self.lo<=0<=self.hi:
            return Iv(0,-((-max(self.lo**2,self.hi**2))//SCALE))
        return self*self
    def sqrt(self):
        assert self.lo>=0
        return Iv(isqrt(self.lo*SCALE),1+isqrt(self.hi*SCALE))
    def bounds(self,dp=12):
        m=SCALE//(10**dp)
        a=self.lo//m; b=-(-self.hi//m)
        return "["+fmt(a,dp)+","+fmt(b,dp)+"]"
def fmt(k,dp):
    return ('-' if k<0 else '')+str(abs(k)//(10**dp))+'.'+str(abs(k)%(10**dp)).zfill(dp)
def iv(x):return x if isinstance(x,Iv) else Iv(x)
def trig(x,parity):
    assert isinstance(x,F) and abs(x)<=1
    # Taylor to total degree 34 incl. zeros; all derivatives bounded by one.
    v=sum((-1)**(k//2)*x**k/factorial(k) for k in range(parity,35,2))
    err=abs(x)**35/factorial(35)
    return Iv(Iv(v-err).lo,Iv(v+err).hi)
def cis(t):return trig(t,0),trig(t,1)
def cmul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c
def cpow(x,n):
    ans=(Iv(1),Iv(0))
    while n:
        if n%2:ans=cmul(ans,x)
        x=cmul(x,x);n//=2
    return ans
def certslot(t,s):
    g=F(5,6); r=F(13,12);q=F(1,10)
    C,S=cis(t);R,U=cis(r*t)
    A=C*R+S*U*(1/r)
    B=U*(g/(2*r))*(C*F(3,5)+S*s*F(4,5))
    z,w=cmul(cis(-g*t/2),(A,B))
    return cmul(cis(g*q*t),((1+z)*F(1,2),w*F(1,2)))
print("Directed rational enclosures, fixed Y measurement and optimal controller")
for n in [49,64,100,256,1024,4096,65536]:
    t=F(3,isqrt(n))
    assert isqrt(n)**2==n and t<F(1,2)-F(1,24)
    a,b=cpow(certslot(t,1),n);c,d=cpow(certslot(t,-1),n)
    py=F(1,2)+(b-d)*F(1,4)
    po=F(1,2)+((b-d).square()+(a-c).square()).sqrt()*F(1,4)
    assert py.lo>SCALE*859//1000 and po.lo>py.hi
    assert po.hi-po.lo<10**8
    if n in [64,256,1024]:
        assert py.lo>SCALE*{64:864455,256:874071,1024:875916}[n]//10**6
    print(n,t,py.bounds(),po.bounds())

# Compare the closed form with actual matrix propagation in full logical Hilbert space.
def ell(t,s,g,d):
    q=sin(d)**2/2;r=sqrt(1+g*g/4)
    ct=cos(t);st=sin(t)
    z=ct*cos(r*t)+st*sin(r*t)/r+1j*g*sin(r*t)/(2*r)*(ct*cos(2*d)+s*st*sin(2*d))
    return cmath.exp(1j*g*q*t)*(1+cmath.exp(-1j*g*t/2)*z)/2
def tensorpow(w,n):
    y=np.array([1.+0j])
    for i in range(n):y=np.kron(y,w)
    return y
def lift(A,n):
    return sum(np.kron(np.eye(4**k),np.kron(A,np.eye(4**(n-1-k)))) for k in range(n))
def direct(n,t,g,d):
    q=sin(d)**2/2
    J=lift(np.diag([1,1,-1,-1]),n)
    u=np.array([0,1,-1,0])/sqrt(2); M=lift(np.outer(u,u),n)
    I=np.eye(len(J))
    w=np.ones(2)/sqrt(2);v=np.exp(-1j*np.array([d,-d]))/sqrt(2)
    x=tensorpow(np.kron(w,v),n)
    by=[]
    for s in (1,-1):
        B=s*J+n*(1+g*q)*I
        A=s*J+n*I+g*M
        for H in [B,A]:assert np.linalg.eigvalsh(H).min()>-1e-9
        y=expm(-1j*t*B)@x;z=expm(-1j*t*A)@x
        assert abs(np.vdot(y,z)-ell(t,s,g,d)**n)<1e-10
        h=n*(1+g*q)
        assert abs(np.vdot(x,A@x)-h)<1e-10 and abs(np.vdot(x,B@x)-h)<1e-10
        var=sum(np.linalg.norm(C@x-h*x)**2 for C in (A,B))/2
        assert abs(var-n*(1+g*g*q*(1-q)/2))<1e-9
        by.append([np.vdot(x,np.linalg.matrix_power(C,k)@x) for C in (A,B) for k in range(1,6)])
    assert np.allclose(by[0],by[1],rtol=1e-10)
for n in (1,2,3):
    for g,d,t in [(5/6,atan(.5),3/8),(.07,.32,.03),(3,.37,.18)]:
        direct(n,t,g,d)
print("Direct matrix propagation and equality of charge moments passed")
q=.1;g=5/6; tau=3.; d=atan(.5)
for s in [1,-1]:
    lim=cmath.exp(tau**2*(-g*g*q*(1-q)/2+1j*s*g*sin(2*d)/4))
    for n in (10**4,10**5,10**6):
        assert abs(ell(tau/sqrt(n),s,g,d)**n-lim)<5/sqrt(n)
print("Limiting success",(1+exp(-9/32)*sin(1.5))/2)

# Optimize the limiting charge-time constant within the equalized family.
def optimum(target,d):
    q=sin(d)**2/2; A=q*(1-q)/2; B=sin(2*d)/4
    def data(y):
        h=np.log(sin(y)/target)
        g=B*h/(A*y)
        C=A*y*y/(B*B*h)+q*y/B
        return h,g,C
    def deriv_scaled(y):
        h=np.log(sin(y)/target)
        return A*(2*y*h-y*y*cos(y)/sin(y))+q*B*h*h
    y=brentq(deriv_scaled,np.arcsin(target),pi/2)
    h,g,C=data(y);tau=sqrt(y/(B*g))
    assert abs((1+q*g)*tau*tau-C)<1e-9
    assert abs(exp(-A*g*g*tau*tau)*sin(y)-target)<1e-10
    for z in np.linspace(np.arcsin(target)+1e-8,pi/2,500):assert data(z)[2]>=C-1e-8
    return g,tau,C
print("Target success, g, tau, mean-energy times T^2 for the equalized design")
for target in [.1,.5,.8,.9,.98,.998]:
    print((1+target)/2,*optimum(target,d))

# Matrix check of the relative commutator estimate with noncommuting K,D.
rng=np.random.default_rng(2727)
for n in range(2,5):
    J=lift(np.diag([1,1,-1,-1]),n)
    u=np.array([0,1,-1,0])/sqrt(2); M=lift(np.outer(u,u),n)
    x,U=np.linalg.eigh(M);m=np.rint(x).astype(int);j=U.T@J@U
    assert np.max(abs(j[np.abs(m[:,None]-m[None,:])>1]))<1e-10
    for k in range(n):
        assert np.linalg.norm(j[m==k+1,:][:,m==k],2)<=sqrt((k+1)*(n-k))+1e-10
    R=rng.normal(size=(2,2));K=R.T@R;R=rng.normal(size=(2,2));D=R.T@R
    A=np.kron(np.eye(len(M)),K)+np.kron((U*np.maximum(m,1))@U.T,D)
    L=2*sqrt(n-1);B=np.kron(J,np.eye(2));h,V=np.linalg.eigh(A)
    inv=(V*(h**(-.5)))@V.T
    assert np.linalg.norm(inv@(B@A-A@B)@inv,2)<L+1e-9
print("Clipped relative commutator checks passed")

# Bilateral energy lift compressed to a finite ladder. The overlap with the
# ideal finite-ladder vector is identical before and after compression.
def bank(n,wlen):
    d=atan(.5);t=3/sqrt(n);g=5/6
    M=lift(np.outer([0,1,-1,0],[0,1,-1,0])/2,n)
    J=lift(np.diag([1,1,-1,-1]),n);I=np.eye(len(M))
    y=tensorpow(np.kron(np.ones(2)/sqrt(2),np.exp(-1j*np.array([d,-d]))/sqrt(2)),n)
    theta=(np.arange(wlen)+1)*pi/(wlen+1)
    bank=np.sqrt(2/(wlen+1))*np.sin(theta)
    for s in (1,-1):
        B=n*(1+g/10)*I+s*J;A=n*I+s*J+g*M
        H=np.block([[B,0*I],[0*I,A]])
        V=np.kron(np.array([[1,-1j],[1,1j]])/sqrt(2),I)
        E,U=np.linalg.eigh(H)
        assert np.max(abs(E*12-np.rint(E*12)))<=1e-10
        k=np.rint(E*12).astype(int);Vc=U.conj().T@V@U
        psi=np.exp(-1j*t*E)*(U.conj().T@np.r_[y,y])/sqrt(2)
        fin=np.zeros((len(k),wlen),complex)
        for i in range(len(k)):
            for j in range(len(k)):
                delta=k[j]-k[i]
                assert k[i]+delta==k[j]
                if delta>=0:fin[i,delta:]+=Vc[i,j]*psi[j]*bank[:wlen-delta]
                else:fin[i,:delta]+=Vc[i,j]*psi[j]*bank[-delta:]
        goal=np.outer(Vc@psi,bank)
        err2=2-2*np.vdot(goal,fin).real
        estimated=pi*(np.linalg.norm((E-13*n/12)*psi)+np.linalg.norm((E-13*n/12)*(Vc@psi)))*12/(wlen+1)
        assert err2<=estimated**2+1e-11
for n in (1,2):
    for wlen in (128,512,1250):bank(n,wlen)
print("Finite positive readout ladder passed")

# Exact polynomial for a finite-ladder invariant readout at the selected cuts.
# The coefficients are 104 times those of ell_+, with z=exp(it/12).
def activepoly(n):
    a={0:(1,0)}
    b={-29:(-2,-4),-5:(22,4),-3:(28,4),1:(52,0),21:(4,-4)}
    for _ in range(n):
        aa={}
        for i,(u,v) in a.items():
            for j,(r,s) in b.items():
                x,y=aa.get(i+j,(0,0))
                aa[i+j]=(x+u*r-v*s,y+u*s+v*r)
        a=aa
    assert sum(x for x,y in a.values())==104**n and sum(y for x,y in a.values())==0
    return a
def finite_readout(n,wlen,t):
    poly=activepoly(n)
    x=[(j+1)*(wlen-j) for j in range(wlen)]
    den=2*104**n*sum(u*u for u in x)
    base=Iv(F(1,2)); final=Iv(F(1,2))
    for k,(_,v) in poly.items():
        h=abs(k)
        if h>=wlen:continue
        numerator=v*sum(u*z for u,z in zip(x,x[h:]))
        weight=Iv(F(numerator,den))
        base+=weight
        final+=weight*cpow(cis(t/12),h)[0]
    adjusted=Iv(F(1,2))+final-base
    return base,final,adjusted
r,f,p=finite_readout(64,512,F(3,8))
assert p.lo>SCALE*80318//100000 and r.lo>SCALE//2 and f.lo>SCALE//2
print('Invariant 512-level readout before, after, and after baseline nulling')
print(r.bounds(),f.bounds(),p.bounds())
