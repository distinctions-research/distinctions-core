"""Direct two-distance integration in R x constant-curvature three-space.
K means spatial curvature times tip duration squared. Truncate only *after* forming
the original intersection volume. Internal quantities omit factors of pi.
"""
import sympy as s
import numpy as np
from numpy.polynomial.legendre import leggauss
def series():
    K,t,r=s.symbols('K t r')
    u=s.Symbol('u')
    def poly(x):
        return s.Poly(s.expand(x),K)
    def trim(x):return sum(poly(x).nth(i)*K**i for i in range(3))
    def S(x):
        return sum((-K)**i*x**(2*i+1)/s.factorial(2*i+1) for i in range(4))
    def C(x):
        return sum((-K)**i*x**(2*i)/s.factorial(2*i) for i in range(4))
    # (S(r)-r C(u))/(K S(r))
    w=trim(s.cancel((S(r)-r*C(u))/(r*K))*(1+K*r**2/6+7*K**2*r**4/360))
    lens=s.integrate((t-u)*w,(u,r,t)).expand()
    assert s.expand(lens.subs(K,0)-(t**2-r**2)**2/24)==0
    V=lens.subs({t:1,r:0})
    def integrate(m):
        g=trim(4*S(r)**2*lens**m)
        # r <= t <= 1-r, r <= 1/2
        val=s.integrate(s.integrate(g,(t,r,1-r)),(r,0,s.Rational(1,2)))
        return s.series(val/V**(m+1),K,0,3).removeO().expand()
    P,Q=2*integrate(1),integrate(2)
    W=1-P+6*Q
    assert P.coeff(K)==s.Rational(2,525)
    assert Q.coeff(K)==s.Rational(2,3675)
    assert W.coeff(K)==-s.Rational(6,11025)
    print('V/pi=',V,'P=',P,'Q=',Q,'W=',W)
    return [float(W.coeff(K,i)) for i in range(3)]
def quadrature(K):
    nodes,weights=leggauss(40)
    x,w=(nodes+1)/2,weights/2
    r=x[:,None]/2
    t=r+(1-2*r)*x[None,:]
    a=np.sqrt(abs(K))
    C,S=(np.cos,np.sin) if K>0 else (np.cosh,np.sinh)
    Sr=S(a*r)/a
    density=2*w[:,None]*(1-2*r)*w[None,:]*Sr**2
    V=density.sum()
    # Positive quadrature in u from r to t for the partial diamond
    T=np.zeros_like(t)
    for xx,ww in zip(x,w):
        u=r+(t-r)*xx
        T+=ww*(t-r)*(t-u)*(1-r*C(a*u)/Sr)/K
    P=2*(density*T).sum()/V**2
    Q=(density*T*T).sum()/V**3
    return 1-P+6*Q
if __name__=='__main__':
    a,b,c=series()
    for k in (.2,.1,.05,.025):
        p,m=quadrature(k),quadrature(-k)
        observed=(p-m)/(2*k)
        print('K abs',k,'combined linear slope',observed,'quadratic',(p+m-2*a)/(2*k*k))
        assert abs(observed-b)<.0001*k*k
        assert abs((p+m-2*a)/(2*k*k)-c)<.0001*k*k
    assert abs(observed/b-1)<1.e-4
