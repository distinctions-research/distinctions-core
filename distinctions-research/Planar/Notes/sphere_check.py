"""Exact arithmetic supporting the uniform-sphere extension in geometryRates.md.
Python 3.9+, standard library only. No files read or written. This verifies
finite scalar comparisons, not their analytic hypotheses or the theorem."""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute.")


def log_interval(n, terms=10):
    """2 atanh((n-1)/(n+1)) with geometric bound on the positive tail."""
    x = Q(n-1, n+1)
    p = sum(2*x**(2*i+1)/(2*i+1) for i in range(terms))
    return p, p+2*x**(2*terms+1)/((2*terms+1)*(1-x*x))


def transformed(f, a, b, d):
    """Coefficients of (1+s)^d f((a+bs)/(1+s)) in ascending powers of s.
    Recover by triangular forward differences/interpolation at 0,...,d.
    Only use when f is known a priori to be polynomial of degree <= d.
    """
    v = [Q(1+i)**d*f((Q(a)+b*i)/(1+i)) for i in range(d+1)]
    coefs = [Q(0)]*(d+1)
    basis = [Q(1)]
    for i in range(d+1):
        for j, x in enumerate(basis):
            coefs[j] += v[0]*x
        v = [u-w for u,w in zip(v[1:],v)]
        basis = [(x-i*y)/(i+1) for x,y in zip([Q(0)]+basis,basis+[Q(0)])]
    for j in range(d+1,2*d+4):
        assert sum(c*j**k for k,c in enumerate(coefs)) == (1+j)**d*f((Q(a)+b*j)/(1+j))
    return coefs


def main():
    l, L = log_interval(2)
    _, R = log_interval(3)
    assert Q('.693') < l < L < Q('.6932')
    assert R + 3*L < Q('3.18')
    assert R/l < Q('1.59') < 2-1/(5*l-1)
    print("Logarithm and base-case checks passed.")
    rows = [(7,13,60,14744,10995), (9,3,19,13887,10675),
            (11,1,8,13336,10512), (13,5,48,12955,10415)]
    for m,i,j,u,v in rows:
        A, B = Q(u,10000), Q(v,10000)
        assert A**j > (m-1)**i and B**(2*j) > Q(2*(m-1),m-2)**i
        val = Q(m-3,m-1)**2*A + 2*(m-3)*(Q(m-2,m-1)*B-1)
        assert val < 0
        print(f"m={m:2}: bound for 4 times excess {val}")
    gamma = Q(3,4)
    def poly(x):
        a,b = Q(1,24)+Q('2.18')*x, Q('.694')+Q('.306')*x
        P,T = 2*gamma-a,4*gamma*(1-x)-x*b
        return (-1+9*x*x)*P*T+2*(1-3*x)**2*a*T+4*(1-3*x)*(1-x)*b*P
    # transformed(f,0,1,d) returns sum_j c_j s^j (1+s)^(d-j).
    cs = []
    for i,y in enumerate(transformed(poly,0,1,5)):
        cs.append(y-sum(v*comb(5-j,i-j) for j,v in enumerate(cs)))
    assert all(c<u for c,u in zip(cs,[Q('-.076'),Q('2.74'),-32,101,0,0]))
    assert 32-Q(101,15) > 25 and Q('2.74')**2 < 4*25*Q('.076')
    print('Large-m comparison polynomial', *cs)
    def linear_part(m,t,y):
        return Q('.693')*(m-t)+Q('.113')*(m-4*t)*y
    def D(t,y,right):
        return 1-(Q('.16')-Q('.075')*y)*(1 if right else t)
    def bound(m,k,t,y,r):
        target = D(t,y,r==2)
        F = linear_part(m,t,y)-k*target
        return F-Q('.307') if r==0 else t*(F+Q('.1535')*target)-Q('.1535')
    for m,i,j,_,_ in rows+[(15,4,45,0,0)]:
        k=Q(j,i)
        assert Q('.693')*Q(6,5)*(m-Q(6,5)) > k
        mins = []
        for r,(a,b) in enumerate([(0,Q(3,8)),(Q(3,8),1),(1,Q(6,5))]):
            coefs = []
            for endpoint in (lambda t: 1,lambda t: 1-t if r<2 else Q(0)):
                coefs += transformed(lambda t: bound(m,k,t,endpoint(t),r),a,b,3)
            assert min(coefs)>Q('.008')
            mins.append(min(coefs))
        print(f"m={m:2}: minimum transformed coefficients",*mins)
    # Coefficient of m for m >= 15 at y=1-t is positive for all t.
    assert Q('.04925')**2 < 4*Q('.056')*Q('.05625')
    assert Q('.693')-gamma*Q('.84')>0 and Q('.806')>gamma
    assert Q('.693')*Q('1.2')>gamma
    e=lambda c: Q('.16')-Q('.075')*c*c
    poly=lambda c:e(c)*(1+(1+c)**2+Q('2.4')*(1+c))
    assert min(transformed(lambda c:1-poly(c),0,Q('0.64'),4))>0
    assert min(transformed(lambda c:1-poly(c),Q('0.64'),1,4))>0
    assert Q('.76')>Q('.87')**2
    assert Q('.24')/(1+Q('.87'))<Q('.13')
    assert Q('.96')>Q('.97')**2 and (Q('.97')-Q('.4'))**2 > Q('2.4')*Q('.13')
    print('Deletion and all scalar checks passed.')


if __name__ == '__main__':
    main()
