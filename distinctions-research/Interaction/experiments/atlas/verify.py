"""Checks for relay clocks and the stationary metric.
Run Python with assertions enabled. Dependencies are NumPy, SciPy and SymPy.
Physical formulas use c=1, signature (-+++) and time as coordinate zero.
All coordinate curvature checks use rational arithmetic.
"""
import itertools
from fractions import Fraction
import random
import numpy as np
from scipy.optimize import linprog
import sympy as sy

if not __debug__:
    raise SystemExit("Please enable assertions.")


def finite():
    """Exact tick ratios, graph synchronization and weighted projection tests."""
    rng = np.random.default_rng(126258)
    for trial in range(30):
        n = 3 + trial % 4
        # Include a spanning cycle, with random shortcuts.
        edges = [(i, j) for i in range(n) for j in range(i+1, n)
                 if j-i in (1, n-1) or rng.random() < .45]
        N = [Fraction(int(a), int(b)) for a, b in rng.integers(1, 14, (n, 2))]
        tau0 = [Fraction(int(a), 7) for a in rng.integers(-50, 50, n)]
        d = {}
        incidence = np.zeros((len(edges), n))
        s, skew = [], []
        for k, (i, j) in enumerate(edges):
            d[i, j], d[j, i] = [Fraction(int(a), 11) for a in rng.integers(1, 40, 2)]
            incidence[k, i] = -1.
            incidence[k, j] = 1.
            s.append(float((d[i, j]+d[j, i])/2))
            skew.append(float((d[i, j]-d[j, i])/2))
        s, skew = map(np.array, (s, skew))

        def arrival(i, j, t):
            return tau0[j]+N[j]*((t-tau0[i])/N[i]+d[i, j])

        def elapsed(path, t):
            t0 = t
            for i, j in zip(path, path[1:]):
                t = arrival(i, j, t)
            return t-t0

        for i, j in edges:
            assert elapsed([j, i, j], 3)/elapsed([i, j, i], -8) == N[j]/N[i]

        peak = Fraction(0)
        for m in range(2, n+1):
            for nodes in itertools.permutations(range(n), m):
                if nodes[0] != min(nodes):
                    continue
                path = nodes + (nodes[0],)
                if any((i, j) not in d for i, j in zip(path, path[1:])):
                    continue
                f = elapsed(path, Fraction(-2, 9))
                b = elapsed(path[::-1], Fraction(11, 13))
                assert f == elapsed(path, 7001)
                peak = max(peak, abs(f-b)/(f+b))
        # Optimize the gauged link asymmetry. The first origin is fixed at zero.
        matrix = np.vstack([np.column_stack([sign*incidence[:, 1:], -s])
                            for sign in (1., -1.)])
        opt = linprog([0.]*(n-1)+[1.], A_ub=matrix, b_ub=np.r_[-skew, skew],
                      bounds=[(None, None)]*n, method='highs')
        assert opt.success and abs(opt.fun-float(peak)) < 1.e-8
        weights = rng.uniform(.15, 3, len(edges))
        white = (np.sqrt(weights)[:, None]*incidence)[:, 1:]

        def project(y):
            potential = np.linalg.lstsq(white, np.sqrt(weights)*y, rcond=None)[0]
            return y-incidence[:, 1:]@potential
        projected = project(skew)
        assert np.linalg.norm(incidence.T@(projected*weights)) < 1.e-10
        assert np.linalg.norm(project(skew+incidence@rng.normal(size=n))-projected) < 1.e-10
        assert np.dot(weights, projected**2) <= peak**2*np.dot(weights, s**2) + 1.e-10
        current = project(rng.normal(size=len(edges)))
        pressure = current**2+rng.uniform(.0, 2, len(edges))
        left = np.sum(weights*(1+pressure-2*skew*current))
        right = np.sum(weights*(1-projected**2+pressure-current**2+(current-projected)**2))
        assert abs(left-right) < 1.e-10
    print("30 clock networks, all simple cycles, optimization and weighted projections passed")


def sample():
    """Independent cycle enumeration on a flat circle with closed shift, §4.1."""
    rng = np.random.default_rng(807172)
    for n in range(3, 8):
        turns = ((np.arange(n)[None, :] - np.arange(n)[:, None]) % n)/n
        for b in (.0, .27, .61, .93):
            directed = np.minimum((1+b)*turns, (1-b)*(1-turns))
            offsets = rng.normal(size=n)
            predicted = min(b, 1-2/n)
            for eps in (0., 1.e-4):
                table = (directed+offsets[None, :]-offsets[:, None]
                         +rng.uniform(-eps, eps, (n,n)))
                peak = 0.
                for length in range(2, n+1):
                    for C in itertools.permutations(range(n), length):
                        if min(C) != C[0]:
                            continue
                        pairs = tuple(zip(C, C[1:]+(C[0],)))
                        f = sum(table[i,j] for i,j in pairs)
                        r = sum(table[j,i] for i,j in pairs)
                        value = max(0., abs(f-r)-2*length*eps)/(f+r+2*length*eps)
                        peak = max(value,peak)
                # For symmetric spacing the nearest-neighbour cycle realizes
                # the maximal noiseless edge ratio. Its round trip per edge
                # is min(2/n,1-b). The following loss includes both margins.
                assert predicted-8*eps/min(2/n,1-b)-1.e-10 <= peak <= predicted+1.e-10
    print("40 asymmetric shortest-route tables, including noisy unsynchronized samples, passed")



def ricci(metric, first, second):
    """Ricci tensor by Christoffel symbols in a coordinate basis at one point.
    first[k][i,j]=partial_k g_ij, second[k][l][i,j]=partial_k partial_l g_ij.
    """
    dim = range(metric.rows)
    inverse = metric.inv()
    dinv = [-inverse*first[k]*inverse for k in dim]
    gamma = {}
    derivative = {}
    for i, j in itertools.product(dim, repeat=2):
        c = sy.Matrix([(first[i][j, l]+first[j][i, l]-first[l][i, j])/2 for l in dim])
        gcol = inverse*c
        for k in dim:
            gamma[k, i, j] = gcol[k, 0]
        for p in dim:
            dc = sy.Matrix([(second[p][i][j, l]+second[p][j][i, l]-second[p][l][i, j])/2
                            for l in dim])
            dg = dinv[p]*c + inverse*dc
            for k in dim:
                derivative[p, k, i, j] = dg[k, 0]
    r = sy.zeros(metric.rows)
    for i, j, k in itertools.product(dim, repeat=3):
        r[i, j] += derivative[k, k, i, j]-derivative[j, k, i, k]
        for l in dim:
            r[i, j] += gamma[k, k, l]*gamma[l, i, j]-gamma[k, j, l]*gamma[l, i, k]
    assert r == r.T
    return r, gamma


def block(h, b, u):
    """Return g, q and scalar q-conformal prefactor."""
    e = sy.Matrix([1, *(-b)])
    q = sy.diag(0, h)-e*e.T
    return q/u**2, e, q


def curvature():
    """Compare (9) to the coordinate calculation at unspecialized rational jets."""
    rng = random.Random(1323212)
    axes = range(3)
    def mat(n):
        return sy.Matrix(3, n, [sy.Rational(rng.randint(-5, 5), 3) for _ in range(3*n)])
    def sym():
        m = mat(3)
        return (m+m.T)/2
    for it in range(10):
        m = mat(3)
        h = sy.eye(3) + m.T*m
        dh = [sym() for _ in axes]
        d2h = [[sym() for _ in axes] for __ in axes]
        b = mat(1)/6
        db = [mat(1) for _ in axes]
        d2b = [[mat(1) for _ in axes] for __ in axes]
        u = sy.Rational(2+it, 4)
        du, d2u = mat(1), sym()
        for i in axes:
            for j in range(i):
                d2h[j][i] = d2h[i][j]
                d2b[j][i] = d2b[i][j]
        g, e, q = block(h, b, u)
        de = [sy.Matrix([0, *(-v)]) for v in db]
        dq = [sy.diag(0, dh[i])-de[i]*e.T-e*de[i].T for i in axes]
        dg = [sy.zeros(4)] + [dq[i]/u**2-2*du[i]*q/u**3 for i in axes]
        d2g = [[sy.zeros(4) for _ in range(4)] for __ in range(4)]
        for i, j in itertools.product(axes, repeat=2):
            d2e = sy.Matrix([0, *(-d2b[i][j])])
            d2q = (sy.diag(0, d2h[i][j])-d2e*e.T-de[i]*de[j].T-de[j]*de[i].T-e*d2e.T)
            d2g[i+1][j+1] = (d2q/u**2-2*(du[i]*dq[j]+du[j]*dq[i])/u**3
                             +q*(6*du[i]*du[j]/u**4-2*d2u[i, j]/u**3))
        ricg, _ = ricci(g, dg, d2g)
        rich, gamma = ricci(h, dh, d2h)
        adapted = sy.eye(4)
        adapted[0, 1:] = b.T
        actual = adapted.T*ricg*adapted
        hi = h.inv()
        assert (b.T*hi*b)[0] < 1
        omega = sy.Matrix(3, 3, lambda i, j: db[i][j]-db[j][i])
        r = (hi*omega*hi*omega.T).trace()/4
        hess = d2u.copy()
        div = sy.zeros(3, 1)
        for i, j, k in itertools.product(axes, repeat=3):
            hess[i, j] -= gamma[k, i, j]*du[k]
            val = d2b[j][i][k]-d2b[j][k][i]
            for l in axes:
                val -= gamma[l, j, i]*omega[l, k]+gamma[l, j, k]*omega[i, l]
            div[i] += hi[j, k]*val
        scal = (hi*hess).trace()/u-3*(du.T*hi*du)[0]/u**2
        expected = sy.zeros(4)
        expected[0, 0] = r-scal
        expected[1:, 0] = div/2-omega*hi*du/u
        expected[0, 1:] = expected[1:, 0].T
        expected[1:, 1:] = rich+omega*hi*omega.T/2+2*hess/u+scal*h
        assert actual == expected
    print("10 general stationary rational metric jets passed all 4 by 4 Ricci comparisons")


def hopf():
    """Rotating dust on S^3 in the chart x=sin(chi)^2, radius and 4*pi*G both 1."""
    x = sy.symbols("x", positive=True)
    for n in (0, 1, 5, 8, 9):
        speed = sy.Rational(n, 10)
        c = 1-speed**2
        N = sy.sqrt(c)
        gamma = sy.diag(1/(4*x*(1-x)), 1-x, x)
        K = sy.Matrix([0, 1, 1])
        k = gamma*K
        beta = speed*k/c
        h = gamma/c+speed**2*k*k.T/c**2
        g, _, _ = block(h, beta, 1/N)
        for v in (sy.Rational(2, 7), sy.Rational(3, 5)):
            M = g.subs(x, v)
            first = [sy.zeros(4) for _ in range(4)]
            second = [[sy.zeros(4) for _ in range(4)] for __ in range(4)]
            first[1] = g.diff(x).subs(x, v)
            second[1][1] = g.diff(x, 2).subs(x, v)
            result, _ = ricci(M, first, second)
            dust = sy.Matrix([1, *(-speed*K)])
            T = M*dust*dust.T*M
            assert (dust.T*M*dust)[0] == -1
            assert result == M + 2*(T-M*(M.inv()*T).trace()/2)
            rho = T[0, 0]/c
            assert (1-speed**2)*rho == 1
            bh = beta.subs(x, v)
            hh = h.subs(x, v)
            assert (bh.T*hh.inv()*bh)[0] == speed**2
            assert (bh.T*K)[0]/sy.sqrt((K.T*hh*K)[0]) == speed
    print("10 rotating dust metrics passed Einstein, density, circulation and equality checks")


if __name__ == "__main__":
    finite()
    sample()
    curvature()
    hopf()

