"""Independent calculations for the order law and its conditional connection to clocks."""
import sympy as s
import numpy as np
from itertools import combinations
from math import sqrt
def order_information():
    p=s.Matrix([s.Rational(53,70),s.Rational(33,175),s.Rational(9,175),s.Rational(1,350)])
    J=s.Matrix.hstack(s.Matrix([-75,47,26,2])/55125,s.Matrix([30,-16,-13,-1])/7875)
    assert (s.ones(1,4)*J).is_zero_matrix
    C=s.zeros(4,3)
    for idx,edges in enumerate([[],[(0,1)],[(0,1),(0,2)],[(0,1),(0,2),(1,2)]]):
        for a,b in combinations(range(3),2):
            pending=int((a,b) not in edges)
            congestion=sum(max(0,sum(e[j]==i for e in edges)-1) for i in range(3) for j in range(2))
            C[idx,pending+congestion]+=s.Rational(1,3)
    charges=C*s.Matrix([0,1,2])
    mean=charges.dot(p)
    var=(C*s.Matrix([0,1,4])).dot(p)-mean**2
    assert mean==s.Rational(67,70) and var==s.Rational(397,4900)
    assert charges.T*J==s.Matrix([[-s.Rational(1,11025),0]])
    d=s.diag(*p)
    fit=(J.T*d.inv()*J).inv()*J.T*d.inv()
    assert fit*J==s.eye(2) and (fit*p).is_zero_matrix
    cov=fit*d*fit.T
    assert cov[0,0]==s.Rational(8583326325,2617)
    print("Flat count distribution",list(p.T*C),"noise SD coefficients",11025*sqrt(var),sqrt(cov[0,0]))
def register():
    # Ground-state perturbation, two-state formula and a rotor with regularized seams
    x,Delta,e=s.symbols('x Delta e',positive=True)
    F=(Delta+2*e-s.sqrt((Delta+2*e)**2-4*Delta*e*x))/2
    assert s.simplify(F.diff(e).subs(e,0)-x)==0
    assert s.simplify(F.diff(e,x).subs(e,0)-1)==0
    rng=np.random.default_rng(441)
    for _ in range(80):
        p=rng.uniform();a=np.array([np.sqrt(1-p),np.sqrt(p)])
        gap,price=rng.uniform(.1,3,size=2)
        H=gap*(np.eye(2)-np.outer(a,a))+np.diag([0,2*price])
        exact=(gap+2*price-np.sqrt((gap+2*price)**2-8*gap*price*p))/2
        assert abs(np.linalg.eigvalsh(H)[0]-exact)<1.e-13
        p0=rng.dirichlet([2.,3.,1.])
        angle=2*np.pi*np.arange(128)/128
        def wave(prob):
            cdf=np.r_[0,np.cumsum(prob)*2*np.pi]
            # Convolution of the service table with a positive Fejer kernel of degree 15
            out=prob[1]+2*prob[2]+angle*0
            for k in range(1,16):
                coeff=(np.exp(-1j*k*cdf[1])+np.exp(-1j*k*cdf[2])-2)/(2j*np.pi*k)
                out+=2*(1-k/16)*(coeff*np.exp(1j*k*angle)).real
            return out
        c=wave(p0)
        assert min(c)>=0 and max(c)<=2
        freq=1.3;I=10.
        predicted=freq*I+price*(p0[1]+2*p0[2])
        assert abs(np.mean((predicted-price*c)/freq)-I)<1.e-12
        h=1.e-5;d=np.array([-.2,.1,.1])
        assert abs((wave(p0+h*d)-wave(p0-h*d)).mean()/(2*h)-.3)<1.e-9
    print("80 rotor and finite flag spectra passed.")
def cosmology():
    kappa,P,a,alpha=s.symbols('kappa P a alpha',positive=True)
    phi=s.symbols('phi',real=True);origin=s.symbols('origin',real=True)
    y=s.sqrt(3)*kappa/P*s.sinh((origin-phi)/s.sqrt(3*alpha))
    assert s.trigsimp(y.diff(phi)**2/4-y**2/(12*alpha)-kappa**2/(4*alpha*P**2))==0
    rho=3*kappa**2/(2*a**2)+P**2/(2*a**6)
    pressure=-kappa**2/(2*a**2)+P**2/(2*a**6)
    assert s.simplify(a*rho.diff(a)+3*(rho+pressure))==0
    H2=rho/(6*alpha)
    assert s.simplify((a*H2.diff(a)+3*H2)*2*alpha+pressure)==0
    R=6*(a*H2.diff(a)/2+2*H2)
    assert s.simplify(R-(rho-3*pressure)/(2*alpha))==0
    sdot=s.symbols('sdot',real=True)
    for Z,w in [(s.diag(sdot,-sdot,0),4),(s.eye(3)*sdot,-12)]:
        assert s.diff(alpha*(s.trace(Z*Z)-s.trace(Z)**2),sdot,2)==w*alpha
    print("Scalar stress, conservation, internal time solution, shear and trace coefficients passed.")
if __name__=='__main__':order_information();register();cosmology()
