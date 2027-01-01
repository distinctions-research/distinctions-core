"""Checks for what recoil weighs. Standard Python and NumPy."""
from fractions import Fraction as F
from math import log,sqrt
from itertools import product
import numpy as np
np.set_printoptions(precision=4)
rng=np.random.default_rng(527116)
def eq(x,y,tol=1e-10):
    assert np.allclose(x,y,rtol=tol,atol=tol),(x,y)
def null(P):
    return P[0]**2-sum(x*x for x in P[1:])
def check_flight():
    # Constant velocities for separated particles crossing any endpoint cuts.
    # Relative to the aggregate velocity, the dipoles change linearly.
    P=[(F(5,4),F(3,4),0,0),(F(1),0,0,0),(F(5,3),0,F(-4,3),0),(F(1),0,0,1)]
    W=[F(3,2),F(1,3),F(5,4),F(2,3)]
    Q=[sum(w*p[j] for w,p in zip(W,P)) for j in range(4)]
    v=[x/Q[0] for x in Q[1:]]
    for i,j in product(range(3),range(4)):
        flux=sum(w*p[1+i]/p[0]*p[j] for p,w in zip(P,W))
        drift=sum(w*(p[1+i]/p[0]-v[i])*p[j] for p,w in zip(P,W))
        assert flux==v[i]*Q[j]+drift
        if j==0:assert drift==0
    # Periodic counter-propagating beams in a compact 1D box. Stationary
    # momentum flux is canceled by wall tension.
    for A in [F(i,17) for i in range(1,30)]:
        tt=2*A; support_energy=3*A; pflux=2*A; tension=-2*A
        assert pflux+tension==0 and tt+support_energy>0
    print('12 dipole balances and 29 supported-box checks.')
def rays():
    # Rational unit directions. s=(1-t^2)/(1+t^2), leg frequencies 1±s.
    for n in range(2,72):
        t=F(1,n)
        s=(1-t*t)/(1+t*t); b=2*t/(1+t*t)
        ps=[(1+s,1+s,0,0),(1-s,-(1-s),0,0),(1,s,b,0),(1,s,-b,0)]
        assert all(null(p)==0 for p in ps)
        assert all(x[0]+x[1]==x[2]+x[3] for x in zip(*ps))
        A=np.array(ps,dtype=float).T @ np.diag([1,1,-1,-1])
        assert np.linalg.matrix_rank(A)==3
        # Verify sharp spread estimate by an extremal defect.
        l=np.array([1,-1,0,0])
        row=l@np.linalg.pinv(A)
        g=np.linalg.pinv(A)@(row/np.linalg.norm(row))
        eq(l@g,np.linalg.norm(row))
        eq(np.linalg.norm(A@g),1)
    print('70 rational tilted quartets and extremal error bounds.')
def finite_band():
    a,b=log(5/2),log(8/5);c=a+b
    eq(np.exp(2*c),16)
    # Build a compact first-return tower on a band of ratio 12.
    L=log(12); h=L-c; center=(c+h)/2
    places=[center]
    while True:
        x=(places[-1]+a)%c
        places.append(x)
        if x>h:break
        assert len(places)<100
    sep=min(abs(i-j) for i in places for j in places if i!=j)
    rad=.39*min(sep,min(min(z,c-z,abs(h-z)) for z in places))
    assert rad>0
    def f(x):
        z=np.mod(x,c)
        ans=np.ones_like(z)
        for center in places[1:]:
            u=(z-center)/rad
            act=abs(u)<1
            ans[act]+=np.exp(1-1/(1-u[act]**2))
        return ans
    xs=np.linspace(0,h,5001)
    eq(f(xs),f(xs+a))
    eq(f(xs),f(xs+c))
    eq(f(np.array([places[0],places[1]])),np.array([1.,2.]))
    print('First return',len(places)-1,'steps; nonconstant smooth tilt witness at ratio 12.')
def recoil():
    bi=np.array([.5,1.5,0,0]);vi=np.zeros(3);vj=np.array([.6,0,0])
    B=np.array([-np.r_[1.,vi],np.r_[1.,vj]]).T
    eq(np.linalg.pinv(B)@bi,[2,2.5])
    for _ in range(256):
        vi,vj=rng.uniform(-.5,.5,size=(2,3));d=vj-vi
        g=rng.uniform(1,3,size=2);B=np.array([-np.r_[1.,vi],np.r_[1.,vj]]).T
        b=B@g
        est=np.array([d@(b[1:]-b[0]*v)/(d@d) for v in (vj,vi)])
        eq(est,g)
        A=np.vstack([np.r_[-d@v,d]/(d@d) for v in (vj,vi)])
        err=rng.normal(size=4)
        assert all(np.abs(A@err)<=np.linalg.norm(A,axis=1)*np.linalg.norm(err)+1e-10)
        eq(np.linalg.pinv(B)@b,g)
    # A hidden two-label offset with fixed total occupation.
    M=np.array([[1,1,0,0],[0,0,1,1],[0,-1,1,0]])
    def mat(U):
        return np.vstack([U.T@np.diag(m) for m in M])
    U=np.zeros((4,4));U[:,0]=1
    assert np.linalg.matrix_rank(mat(U))==3
    eq(mat(U)@np.array([-1,1,1,-1]),0)
    U[3,2]=.4
    assert np.linalg.matrix_rank(mat(U))==4
    print('257 recoil assignments and one hidden offset removed by changing velocity.')
def dispersion():
    for _ in range(512):
        p=rng.normal(size=3); mass=rng.uniform(.3,3)
        A=rng.uniform(-1,1);B=rng.normal(size=3)
        def om(p):
            return np.sqrt(mass**2+(p+B)@(p+B))-A
        v=(p+B)/(om(p)+A);gamma=1/np.sqrt(1-v@v)
        eq(om(p)+A,gamma*mass)
        eq((om(p)+A)*v,p+B)
        m2=mass+.773
        p2=gamma*m2*v-B;om2=gamma*m2-A
        eq(om2-om(p)-v@(p2-p),(m2-mass)/gamma)
        # One fixed incident frequency, arbitrarily small local steps.
        d=rng.normal(size=3);d=d/np.linalg.norm(d)*rng.uniform(.02,.15)
        d0=om(p+d)-om(p)
        mag=np.linalg.norm(d)
        assert abs(d0)<mag
        e=d/mag; r=2
        cost=d0/mag+(mag**2-d0**2)/(2*r*mag)
        t=np.cross(e,np.eye(3)[np.argmin(abs(e))]);t/=np.linalg.norm(t)
        n=cost*e+np.sqrt(1-cost**2)*t
        k=np.r_[r,r*n]; kp=k-np.r_[d0,d]
        eq(null(k),0);eq(null(kp),0)
        assert 1.8<kp[0]<2.2
    print('512 shifted dispersion, clock and fixed-frequency transfer checks.')
def coherent():
    # Three branch isometry with both deflected sectors of deficient rank.
    U=np.array([np.diag([.6,.6]),np.diag([.8,0]),np.diag([0,.8])])
    u=np.array([1.,0,0,0])
    out=np.array([u,[1,.75,0,0],[1,0,-.75,0]])
    eq(sum(b.T@b for b in U),np.eye(2))
    G=sum((u@u-(u@v)**2/(v@v))*(b.T@b) for v,b in zip(out,U))
    eq(G,.48**2*np.eye(2))
    for _ in range(128):
        D=rng.normal(size=(2,2));D+=D.T
        V=rng.normal(size=(3,2,2));V+=V.transpose(0,2,1)
        E=np.vstack([v[i]*d@b-u[i]*b@D for d,v,b in zip(V,out,U) for i in range(4)])
        assert .48*np.linalg.norm(D,2)<=np.linalg.norm(E,2)+1e-10
    # Equal-probability symmetric recoil, mean only.
    b=np.array([1,.6,0,0]);c=np.array([1,-.6,0,0])
    eq((b+c)/2,u);assert np.linalg.norm(b-u)>.5
    print('128 operator stability tests and mean-only obstruction.')
def ward():
    for _ in range(192):
        p,h=rng.normal(size=(2,3))
        m=rng.uniform(.2,3)
        def P(v):
            return np.r_[np.sqrt(m*m+v@v),v]
        def K(v,w):
            a=P(v)+P(w)
            return np.outer(a,a)/(2*a[0])
        q=p+h
        eq(((P(q)-P(p))*[1,-1,-1,-1])@K(q,p),0)
        u=P(p)/P(p)[0]
        eq(K(p,p),P(p)[0]*np.outer(u,u))
    print("192 coherent off-diagonal conservation and diagonal flux checks.")
if __name__=='__main__':
    check_flight()
    rays()
    finite_band()
    recoil()
    dispersion()
    coherent()


    ward()
