"""Exact local checks for Clock_dynamics.md. Python and SymPy only."""
from itertools import combinations
import sympy as sy

I = sy.eye(3)
zero = sy.zeros(3)
tr = sy.trace
pairs = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]


def unit(i, j):
    a = sy.zeros(3)
    a[i, j] = a[j, i] = 1
    return a


basis = [unit(*ij) for ij in pairs]


def vec(a):
    return sy.Matrix([a[i, j] for i, j in pairs])


def cross(a, b):
    return (a*b+b*a-tr(a)*b-tr(b)*a+(tr(a)*tr(b)-tr(a*b))*I)


def dot(a, b):
    return tr(a.T*b)


def symbol(t, s):
    # Variation of Ricci when the metric increment is f T with f=df=0.
    ric = (s*t + t*s - tr(s)*t - tr(t)*s)/2
    return ric - tr(ric)*I/2


def check_symbol_and_kernel():
    for a in basis:
        for b in basis:
            assert 2*symbol(a,b) == cross(a,b)
            assert (a+b).adjugate()-a.adjugate()-b.adjugate() == cross(a,b)
            for c in basis:
                assert dot(c, cross(a,b)) == dot(a, cross(b,c))
    mats = [sy.Matrix.hstack(*(vec(cross(a,b)) for a in basis)) for b in basis]
    assert mats[0].shape == (6, 6)
    assert (mats[0]+mats[1]+mats[2]).rank() == 6
    # Unknowns are the six columns of K, stacked. Compare pairs of columns.
    rows = []
    for i,j in combinations(range(6), 2):
        sub = sy.zeros(6,36)
        sub[:,6*i:6*i+6] = mats[j]
        sub[:,6*j:6*j+6] = -mats[i]
        rows.append(sub)
    a = sy.Matrix.vstack(*rows)
    null = a.nullspace()
    assert len(null) == 1
    assert null[0].reshape(6,6) == sy.eye(6)
    print('36 curvature symbols and 216 adjoint tests. Integrability kernel dimension 1.')


def check_legendre():
    Y = sy.Matrix([[1,3,2],[3,0,-1],[2,-1,5]])
    Z = sy.Matrix([[-1,4,2],[4,-2,1],[2,1,-5]])
    b = sy.Matrix([[1,5,3],[5,2,-1],[3,-1,1]])
    w = sy.diag(1,4,2)
    lam = sy.Integer(-3)
    t = sy.Symbol('t')
    def lag(k,x):
        return lam*dot(x,k)+dot(b,x+k.adjugate())+dot(w,k)
    def W(k,x):
        return lam*x+cross(b,k)+w
    def J(k,x):
        return lam*k+b
    X = Y+Z.adjugate()
    for s in basis:
        kt = Z+t*s
        xt = Y+kt.adjugate()
        assert lag(kt,X).diff(t).subs(t,0) == dot(W(Z,X),s)
        assert lag(Z,X+t*s).diff(t).subs(t,0) == dot(J(Z,X),s)
        assert W(kt,xt).diff(t).subs(t,0) == cross(J(Z,X),s)
        assert sy.expand(lag(kt,xt)-3*lam*kt.det()-2*dot(b,kt.adjugate())
                         -dot(lam*Y+w,kt)-dot(b,Y)) == 0
    # Geometric Legendre dual with α=-β/2 in three dimensions.
    alpha, curvature = sy.symbols('alpha curvature', nonzero=True)
    P = alpha*(Z-tr(Z)*I)
    T = dot(Z,Z)-tr(Z)**2
    assert sy.expand(-2*alpha*(-curvature/2+tr(Z.adjugate()))-alpha*(curvature+T)) == 0
    H = (dot(P,P)-tr(P)**2/2)/alpha-alpha*curvature
    assert sy.expand(2*dot(P,Z)-alpha*(curvature+T)-H) == 0
    assert (P-tr(P)*I/2)/alpha == Z
    print('Hessian transport identities and the Einstein Legendre dual verified.')


def check_cost_and_shift():
    u, x, v = sy.symbols('u x v', real=True)
    E = sy.sqrt((1+u**2)*(1+2*x))-1
    assert sy.simplify(E.diff(u)*E.diff(x)-u) == 0
    assert sy.simplify(E.diff(u,2)*E.diff(x)+E.diff(u,x)*E.diff(u)-1)==0
    W = 1-sy.sqrt(1-v**2+2*x)
    assert sy.simplify(W.diff(v)+v*W.diff(x)) == 0
    # The configuration readings give the same structure function
    # even with a nonquadratic energy and nonconstant sound speed.
    h = sy.Matrix([[5,1,-1],[1,4,0],[-1,0,6]])
    D = sy.Matrix([2,-1,4])
    Omega = sy.Matrix([1,3,2])
    d = h.inv()*D
    omega = h.inv()*Omega
    residual = (d*omega.T+omega*d.T)/2
    t = sy.Symbol('t')
    for T in basis:
        expr = (D.T*(h+t*T).inv()*Omega)[0]
        assert -expr.diff(t).subs(t,0) == dot(T,residual)
    print('Nonquadratic reference records and metric-momentum correction verified.')


if __name__ == '__main__':
    check_symbol_and_kernel()
    check_legendre()
    check_cost_and_shift()
