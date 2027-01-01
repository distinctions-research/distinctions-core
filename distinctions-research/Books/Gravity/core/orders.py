"""Two curvature coefficients from independent integration in conformal charts."""
import sympy as s
from fractions import Fraction as F
from math import comb,factorial

def conformal(m,n):
    # Upper tip at +1/2, root q-W, remaining m points to the future of the root.
    # v=W0+|Wsp|, z=(W0-|Wsp|)/v, independent beta variables.
    a=m*n/2+1;b=n-1
    v=(m+1)*n/((m+1)*n+1);v2=(m+1)*n/((m+1)*n+2)
    z=a/(a+b);z2=a*(a+1)/((a+b)*(a+b+1))
    t=v*(1+z)/2;t2=v2*(1+2*z+z2)/4
    r2=v2*(1-2*z+z2)/4;tau=v2*z
    U=1/(2*(n+1)*(n+2));V=n/(4*(n+1)*(n+2))
    dt=s.Rational(1,4)-t+t2+m*(s.Rational(1,4)-t/2+t2/4-V*tau+(U+V)*t2)-(m+1)*U
    dr=r2+m*(r2/4+(n-1)*V*tau+(U+V)*r2)-(m+1)*(n-1)*V
    # Relative change n(a' dt + b' dr) for g=exp(2 a' t²+2 b' |x|²) eta
    return [s.factor(n*dt),s.factor(n*dr)]
def dimension():
    n=s.Symbol('n',positive=True)
    bp=-n**2/(12*(n+1)*(3*n+2))
    ap=-2*bp/(n+2)
    bq=-3*n**2/(32*(n+1)*(2*n+1))
    aq=-(5*n+4)*bq/((n+2)*(3*n+2))
    for m,A,B in [(1,ap,bp),(2,aq,bq)]:
        a,b=conformal(m,n)
        assert s.factor(a-2*(n-1)*(2*A-B))==0
        assert s.factor(b-2*(n-1)*(B-2*(n-1)*A))==0
    P=s.gamma(n+1)*s.gamma(n/2)/2/s.gamma(3*n/2)
    Q=s.gamma(n)*s.gamma(n+1)/(3*s.gamma(2*n))
    r=6*Q*bq/(P*bp)
    assert s.factor(s.combsimp(r.subs(n,n+2)/r)-3*(3*n+4)*(3*n+8)/(16*(2*n+3)*(2*n+5)))==0
    assert 1-P.subs(n,4)+6*Q.subs(n,4)==s.Rational(67,70)
    assert (-P*ap+6*Q*aq).subs(n,4)==-s.Rational(1,11025)
    for d in range(3,13):
        print('dimension',d,'ratio',s.simplify(r.subs(n,d)))
        assert (r.subs(n,d).simplify()==1)==(d==4)
    print('Conformal integrals in arbitrary n agree with the coefficients.')
def beta(a,b,k):return F(factorial(a+k-1)*factorial(a+b-1),factorial(a-1)*factorial(a+b+k-1))
def higher(m,d=4):
    # W=upper tip-root, inner null coordinate l.W=v*(B+(1-B)z) with B uniform
    # and z~Beta(2m+1,3). A future sample replaces l.W by Beta(2,2)*l.W.
    def W(k):
        return F((m+1)*4,4*(m+1)+k)*sum(beta(2*m+1,3,j) for j in range(k+1))/(k+1)
    def weight(k):return comb(d,k)*F(1,2)**(d-k)*(-1)**k
    base=sum(weight(k)*beta(2,2,k) for k in range(d+1))
    return sum(weight(k)*W(k)*(1+m*beta(2,2,k)) for k in range(d+1))-(m+1)*base
def tariffs():
    from itertools import product
    # Conditional expected charges for antichain, one relation, fork, chain.
    # Thirds on all but first because the primary pair can be any of three.
    sol=[]
    for a,b,c in product(range(7),repeat=3):
        if 90-16*a-13*b-c==0:
            sol.append((a,b,c,F(-225+47*a+26*b+2*c,3*55125)))
    print('All neutral profiles',sol)
    assert [r[:3] for r in sol]==[(2,4,6),(3,3,3),(4,2,0)]
    assert sol[0][-1]==-F(1,11025)
    for k in (2,4,6):
        delta=-higher(1,k)/10+6*higher(2,k)/105
        print('null conformal perturbation degree',k,'pair',higher(1,k),'fork',higher(2,k),'delta C',delta)
        if k==2:assert delta==0
        if k==4:assert delta!=0
if __name__=='__main__':dimension();tariffs()
