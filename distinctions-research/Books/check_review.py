"""Regression examples for the revised books. Requires Python 3.11 and NumPy."""
from fractions import Fraction as F
from itertools import product
from math import comb, cosh, exp, log, tanh

import numpy as np
from numpy.testing import assert_allclose as close


def signs():
    for row in product((-1, 1), repeat=4):
        pairs = sum(row[i]*row[j] for i in range(4) for j in range(i))
        assert 2*abs(sum(row)) == 3+pairs-np.prod(row)
    assert comb(100, 4) == 3921225 and 8 * 99 == 792
    # Capacity one. Only the first gain survives.
    for initial, expected in [([1], F(3, 4)), ([-1, 1], F(1, 2))]:
        yes = mass = 0
        for start, first, flip, port in product(initial, [-1, 1], [-1, 1], [-1, 1]):
            if start != first:
                continue
            weight = 3 if flip == 1 else 1
            report = first * flip * port
            mass += weight
            yes += weight * (report == port)
        assert F(yes, mass) == expected
    assert 3*(3**12-1)-24-1 == 1594295 and 3*12**2+12-1 == 443


def grouping():
    zero, one = np.eye(2)
    plus, minus = (zero+one)/np.sqrt(2), (zero-one)/np.sqrt(2)
    rows = [(zero, zero, zero), (one, plus, minus), (minus, one, plus), (plus, minus, one)]
    q = np.array([np.kron(a, np.kron(b, c)) for a, b, c in rows])
    close(q @ q.T, np.eye(4), atol=1e-14)
    joint = np.kron(zero, [0, 1, -1, 1])/np.sqrt(3)
    close(q @ joint, np.zeros(4), atol=1e-14)
    # Thus every strictly positive allowed epsilon gives negative expectation
    # on the joint-effect witness. The compactness argument is in the text.


def load_response():
    b = log(2)
    def rates(g, r, a, z):
        return [exp(-0.7*g*r-c*g*b+z*(c*a-g))/(2*cosh(b)) for c in (-1, 1)]
    def response(a, z):
        # Stationary mean from the summed rates, holding the record fixed
        # when forming the ratio, then summing both records.
        ratio = sum(rates(-1, 1, a, z))/sum(rates(1, 1, a, z)) * exp(-1.4)
        return (ratio-1)/(ratio+1)
    for g, r in product((-1, 1), repeat=2):
        assert rates(g, r, 1, 0) == rates(g, r, -1, 0)
    for a in (-1, 0, 1):
        derivative = (response(a, 1e-5)-response(a, -1e-5))/2e-5
        close(derivative, 1+a*tanh(b), atol=1e-9, rtol=0)
    assert (1+F(3, 5))/(1-F(3, 5)) == 4
    # Two finite advances in flat spacetime already differ at order three.
    s = 1e-3
    close(s*(1/cosh(s)-1)/s**3, -0.5, atol=1e-6, rtol=0)


def returns():
    n, r, labels = 100, 2, 2**50
    assert F(4*n*r*r*(labels-1), 2**n-r*(labels-1)) < F(143, 10**14)
    assert [2**m-1-(3*m*m-m-22) for m in (7, 8, 9)] == [9, 93, 299]
    U = np.roll(np.eye(3), 1, axis=0)
    V = U @ np.diag([1, 1, -1])
    x = np.eye(3)[0]
    for loss in (0, 0, 1):
        assert np.linalg.norm((U - V) @ x / 2)**2 == loss
        x = (U + V) @ x / 2
    assert np.linalg.norm(x) == 0


def receiver():
    def dag(x):
        return x.conj().T
    def norm2(x):
        return np.vdot(x, x).real
    def check_column(ops):
        close(sum(dag(a) @ a for a in ops), np.eye(2), atol=1e-14)
    zero, one = np.eye(2)
    bad = [np.outer(zero, v) for v in (zero, one)]
    check_column(bad)
    x = np.eye(2)/np.sqrt(2)
    close(norm2(sum(a @ x @ dag(a) for a in bad)), 2)
    close(norm2(sum(a @ x @ a for a in bad)), 0.5)
    # A replacement channel with a nonuniform full-rank fixed state.
    p = np.array([0.25, 0.75])
    root = np.diag(np.sqrt(p))
    rho = root @ root
    phase = np.exp(0.37j)
    W = np.array([[1, 1j], [1j, 1]])/np.sqrt(2)
    X = root @ W
    A = [np.sqrt(p[i])*np.outer(u, v) for i, u in enumerate((zero, one))
         for v in (zero, one)]
    B = [phase*dag(W) @ root @ dag(a) @ np.linalg.inv(root) @ W for a in A]
    check_column(A)
    check_column(B)
    close(sum(a @ rho @ dag(a) for a in A), rho, atol=1e-14)
    def K(y):
        return sum(a @ y @ b for a, b in zip(A, B))
    close(K(X), phase*X, atol=1e-14)
    for a, b in zip(A, B):
        close(a @ X, phase*X @ dag(b), atol=1e-14)
    # Test the exact finite projection identity and the selected ray.
    rng = np.random.default_rng(11)
    for _ in range(50):
        Y = rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2))
        Y /= np.sqrt(norm2(Y))
        lost = sum(norm2(a@Y-K(Y)@dag(b)) for a, b in zip(A, B))
        close(lost+norm2(K(Y)), 1, atol=1e-14)
        close(K(Y), phase*X*np.vdot(X, Y), atol=1e-14)
    for s in (0.01, 0.11, 0.42):
        kick = np.diag(np.exp(1j*np.array([-1, 1])*s*s))
        close(norm2(K(kick @ X)), abs(np.trace(rho @ kick))**2, atol=1e-14)
        close(1-norm2(K(kick @ X)), 4*p[0]*p[1]*np.sin(s*s)**2, atol=1e-14)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for test in (signs, grouping, load_response, returns, receiver):
        test()
        print("Passed", test.__name__)
