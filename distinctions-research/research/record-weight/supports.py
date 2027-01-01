"""Finite checks of the static support envelope, moment price and moving solutions."""
from fractions import Fraction as F
from itertools import permutations
from math import sqrt
import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

def cdiv(a,b,c):
    return 2*(a*b+b*c+c*a)-a*a-b*b-c*c

def ric(a,b,c):
    return [2*(i*i-(j-k)**2)/(a*b*c) for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]]

def symbolic():
    u,d=sp.symbols('u d')
    R=ric(u,u-d,sp.Integer(1))
    assert sp.factor(R[0]/R[2] - (2*u-1-d)/(1-d))==0
    q=4*R[2]/sum(R)
    assert sp.factor(q-4*(1-d*d)/(4*u-2*d-1-d*d))==0
    assert sp.factor(sp.diff(q,d)*(4*u-2*d-1-d*d)**2/8-(1-2*(2*u-1)*d+d*d))==0
    assert sp.factor(q.subs(d,u-1)-4*(2-u)/(4-u))==0
    a,b,c=sp.symbols('a b c', positive=True)
    A=[a,b,c];C=cdiv(a,b,c);R=ric(a,b,c)
    assert sp.factor(sum(R)-2*C/(a*b*c))==0
    gamma=[i*sp.diff(C,i)/C for i in A]
    for i in range(3):
        assert sp.factor(1-gamma[i]-R[i]/sum(R))==0
    H=sp.Matrix([[i*sp.diff(z,i) for i in A[:2]] for z in gamma[:2]])
    assert sp.factor(H.det()-4*a*b*c*(a+b-c)*(a+c-b)*(b+c-a)/C**3)==0
    # Maxwell equations with time-dependent scale, n along axis three.
    x,w,e,f,n=sp.symbols('x w e f n')
    Ep=-2*(x-w)*e+n*f
    Bp=-2*(x-w)*f-n*e
    assert sp.expand(e*Ep+f*Bp+(4*x-4*w)*(e*e+f*f)/2)==0
    # On the coupled potential, dH²/dx=2Hdot, after eliminating H².
    v,j,r,p,B,t=sp.symbols('v j r p B t')
    V=r-B-j
    Vx=-3*r-p+2*j
    assert sp.expand(-v+Vx/3+2*(v/2+V)/3+2*v/3+(r+p+2*B)/3)==0
    print('Symbolic ratio and derivative, log-curvature determinant, Maxwell dilution, drift identity passed')


    # Fully averaged normal equation, no pressure assumptions.
    A,B,t,C,Q,D,S=sp.symbols('A B t C Q D S',positive=True)
    # t=a^2, Q=<H^2>, D=energy slack, S=mean squared shear.
    load=t*t*(A*(C/t+3*Q-S/2)-B)-D
    crit=9*A*A/(4*B)
    assert sp.factor(crit+3*A*t*t*Q-load-B*(t-3*A/(2*B))**2
                     -A*t*(3-C)-A*t*t*S/2-D)==0
    load=sp.symbols('P',positive=True)
    rate=(load/t**2+B-3*A/t)/(3*A)
    assert sp.factor(rate-B/(3*A)*(1-crit/load)
                     -load/(3*A)*(1/t-3*A/(2*load))**2)==0
    print('Averaged normal identity and sharp minimum rate passed')

def static_checks():
    total=kin=dom=0
    for N in [7,14,25,40]:
        for i in range(N,3*N+1):
            for j in range(N,i+1):
                s=[F(N,i),F(N,j),F(1)]
                aa=[1/(x*x) for x in s]
                r=ric(*aa)
                if min(r)<=0:continue
                total+=1
                assert min(r)==r[2] and max(r)==r[0]
                u=aa[0]
                # The sum-price saturates the simultaneous extremal pressure estimates.
                # The DEMONSTRATED spectral regime in general ends at a speed triangle.
                p=[x/sum(s) for x in s]
                de=2/(1-p[0]+r[0]/r[2]*(1+p[2]))
                cap=2*(1+2*s[0])/((4*u-1)*(1+s[0]))
                assert de<=cap
                if i==j:assert de==cap
                dom+=1
                if 4*r[2]<sum(r):continue
                kin+=1
                assert u<=F(4,3)
                eta=(4*r[2]/sum(r)-1)/p[2]
                cap=(2+s[0])*(4-3*u)/(4-u)
                assert eta<=cap
                if j==N:assert eta==cap
    print('Rational positive-Ricci shapes',total,'dominant bounds',dom,'kinetic bounds',kin)

def saturation():
    I=np.eye(2)
    pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
    M=[np.kron(x,x) for x in pauli]
    assert all(np.allclose(x@y,y@x) for x,y in permutations(M,2))
    n=0
    for j in range(100,200):
        t=F(j,100); a=1/t;u=t*t
        for material in ['beam','field']:
            if material=='beam':
                if u>F(4,3):continue
                A=[u,F(1),F(1)]
                s=[a,F(1),F(1)]
                eta=(2+a)*(4-3*u)/(4-u)
                w=[1,0,0]
            else:
                A=[u,u,F(1)]
                s=[a,a,F(1)]
                eta=2*(1+2*a)/((4*u-1)*(1+a))
                w=[1,1,-1]
            R=ric(*A); rho=sum(R)/4
            P=[rho*(eta*vi/sum(s)+(1-eta)*wi) for vi,wi in zip(s,w)]
            assert sum(P)==rho and all(p+rho==r for p,r in zip(P,R))
            # Full four-by-four spectral and strain check
            H=sum(float(z)*X for z,X in zip(s,M))
            W,U=np.linalg.eigh(H)
            sign=(U*np.sign(W))@U.conj().T
            energy=np.abs(W).mean()
            assert np.isclose(energy,float(sum(s)/2))
            for k in range(3):
                assert np.isclose((sign@M[k]).trace()/4,.5)
            n+=1
    print('Static sharp points with one-pair spectral sign',n)

def entropy():
    prices=[]
    u=1.2;a=u**-.5
    bound=(2+a)*(4-3*u)/(4-u)
    for fraction in [0.,.25,.50,.75,.875,.9375,.96875,.984375,.9921875]:
        eta=bound*fraction
        m=((5*u-4)/(4-u)-eta*a/(2+a))/(1-eta)
        def shape(l,h=0):
            return quad(lambda z:z**h*np.exp(l*(z*z-1)),0,1,epsabs=1e-13)[0]
        l=brentq(lambda b:shape(b,2)/shape(b)-m,0,4/(1-m))
        assert abs(shape(l,2)/shape(l)-m)<1e-10
        D=l*(m-1)-np.log(shape(l))
        assert D>0
        particles=1-eta
        p=eta/(2+a)+particles*(1-m)/2
        assert abs(p-(4-3*u)/(4-u))<1e-12
        assert D>max(prices or [0.])
        prices.append(D)
    print('Support KL along kinetic envelope toward the beam',*[round(z,5) for z in prices])

# Independent shape example. a_0=alpha=1, radiation, matched beta.
P=np.array([[1,-1,0],[1,1,-2]]).T/[sqrt(2),sqrt(6)]

def dynamics(material,t):
    axis=0 if material=='beam' else 2
    A=np.array([t*t,1.,1.]) if material=='beam' else np.array([t*t,t*t,1.])
    A=A/np.prod(A)**(1/3)
    s=1/np.sqrt(A);ystar=-np.log(s);Ystar=P.T@ystar
    eta=((2+1/t)*(4-3*t*t)/(4-t*t) if axis==0 else
         2*(1+2/t)/((4*t*t-1)*(1+1/t)))
    assert 0<eta<1
    rc=cdiv(*A)/2
    lam=np.array([-1.,0,0]) if axis==0 else np.array([0.,0,2.])
    def potential(Z):
        x=Z[0];y=P@Z[1:]; a=np.exp(-2*x)
        ea=eta*rc*np.exp(-y)/s.sum()
        eb=(1-eta)*rc*np.exp(lam@(y-ystar))
        R=(ea.sum()+eb)*a*a
        W=a*(2*np.sum(np.exp(-2*y))-np.sum(np.exp(4*y)))
        grad=P.T@((-ea+lam*eb)*a*a+4*a*(np.exp(-2*y)+np.exp(4*y)))
        return rc+R-W,np.r_[-4*R+2*W,grad]
    zero=np.r_[0.,Ystar]
    e,G=potential(zero)
    assert abs(e)<1.e-12 and np.linalg.norm(G)<1.e-12
    D=np.eye(3)*1.e-5
    H=np.column_stack([(potential(zero+d)[1]-potential(zero-d)[1])/(2.e-5) for d in D])
    assert np.linalg.eigvalsh(H).min()>0
    assert np.allclose(H,H.T)
    ev=np.linalg.eigvals(np.diag([1/6,-1,-1])@H)
    assert np.max(abs(ev.imag))<1.e-9 and sum(ev.real>0)==1
    rng=np.random.default_rng(12731)
    gamma=np.array([1-r/sum(ric(*A)) for r in ric(*A)])
    for z in rng.normal(size=(350,3))*[1,1,1]:
        assert potential(z)[0]>0
        b=np.exp(2*P@z[1:])
        assert cdiv(*b)<cdiv(*A)*np.exp(gamma@np.log(b/A))
    def ode(t,Z):
        x,Y,H,V=Z[0],Z[1:3],Z[3],Z[4:]
        pot,G=potential(Z[:3])
        return np.r_[H,V,-np.sum(V*V)/2+G[0]/6,-3*H*V-G[1:]]
    z=zero+np.array([0,.021,-.033])
    data=np.r_[z,np.sqrt(potential(z)[0]/3),0,0]
    sol=solve_ivp(ode,[0.,5.],data,method='DOP853',rtol=1.e-11,atol=1.e-13)
    assert sol.success and sol.y[3,:].min()>0 and np.all(np.diff(sol.y[0,:])>0)
    resid=max(abs(3*H*H-(a*a+b*b)/2-potential([x,y,z])[0]) for x,y,z,H,a,b in sol.y.T)
    assert resid<1.e-8
    print(material,'speed ratio',t,'fraction',round(eta,5),'squared growth roots',np.sort(ev),
          'constraint err',round(resid,12))

if __name__=='__main__':
    symbolic()
    static_checks()
    saturation()
    entropy()
    for support,t in [('beam',1.10),('field',1.35)]:
        dynamics(support,t)
