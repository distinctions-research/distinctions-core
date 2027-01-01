"""Finite checks for Independent handovers and the price of a live contact."""
from itertools import combinations, product
from math import ceil, comb, cos, exp, expm1, log1p, sin, sqrt
import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog


def subsets(indices, count):
    return list(map(frozenset, combinations(indices, count)))


def capacity(n, m, k, a, b):
    edges = [e for l in range(2, k + 1) for e in subsets(range(n + m), l)
             if min(e) < n <= max(e)]
    incidence = np.array([[i in e for e in edges] for i in range(n + m)], float)
    hit = np.array([[bool(s & e and t & e) for e in edges]
                    for s, t in product(a, b)], float)
    budget = np.column_stack([incidence, np.zeros(n + m)])
    tests = np.column_stack([-hit, np.ones(len(hit))])
    opt = linprog(np.r_[np.zeros(len(edges)), -1],
                  A_ub=np.vstack([budget, tests]),
                  b_ub=np.r_[np.ones(n + m), np.zeros(len(hit))],
                  bounds=(0, None), method="highs")
    assert opt.success
    weights = opt.x[:-1]
    assert np.max(incidence @ weights) <= 1 + 1e-8
    assert np.isclose(np.min(hit @ weights), -opt.fun)
    return -opt.fun


def lp_checks():
    for n, m, r, b in [(4, 5, 2, 3), (3, 4, 1, 2)]:
        v = capacity(n, m, 2, subsets(range(n), r), subsets(range(n, n + m), b))
        assert np.isclose(v, r * b / max(n, m))
    for n, r, k in product([3, 4], [1, 2], [2, 3, 4]):
        def hit(p):
            return 1 - comb(n - r, p) / comb(n, p)
        formula = max(2 * n * hit(p) * hit(q) / (p + q)
                      for p, q in product(range(1, n + 1), repeat=2)
                      if p + q <= k)
        lp = capacity(n, n, k, subsets(range(n), r), subsets(range(n, 2 * n), r))
        assert np.isclose(formula, lp)
    vals = [capacity(4, 4, k, [{0, 1}, {1, 2}, {2, 3}, {0, 3}],
                     [{4, 5}, {4, 6}, {5, 6, 7}]) for k in [2, 3, 4]]
    assert vals[0] <= vals[1] <= vals[2] <= 3 * vals[0] + 1e-8
    print("Overlapping families C2, C3, C4", vals)


def swaps():
    # Two qutrits each. Their partial swaps have unrelated speed profiles.
    eye = np.eye(9)
    swap = eye.reshape((3,) * 4).transpose(1, 0, 2, 3).reshape(9, 9)
    p = (eye - swap) / 2
    z = np.diag([0., 1., -1.])
    charge = np.kron(z, np.eye(3)) + np.kron(np.eye(3), z)
    h = np.kron(charge, charge) / 4
    rx = ry = 0.
    u = np.eye(81)
    for dt, vx, vy in [(0.31, 4., 0.), (0.2, 2., 1.), (0.67, 0., 3.)]:
        rx, ry = rx + dt * vx, ry + dt * vy
        u = expm(-1j * dt * (h + vx * np.kron(p, eye) + vy * np.kron(eye, p))) @ u
    assert np.allclose(u, np.kron(expm(-1j * rx * p), expm(-1j * ry * p))
                       @ expm(-1j * 1.18 * h))
    y = (eye[:, 3] + eye[:, 6]) / sqrt(2)
    d = []
    for i in (3, 6):
        psi = (u @ np.kron(eye[:, i], y)).reshape(9, 9)
        d.append(psi.T @ psi.conj())
    contrast = np.abs(np.linalg.eigvalsh(d[0] - d[1])).sum() / 2
    assert np.isclose(contrast, sin(1.18 / 2))
    print("Contrast during independent transfers", contrast)


def erasure():
    rng = np.random.default_rng(42)
    # Output order: branch flag, Alice, new Bob, departed environment.
    keep, lose = np.zeros((8, 4)), np.zeros((8, 4))
    for a, b in product(range(2), repeat=2):
        keep[4*a + 2*b, 2*a + b] = lose[4*a + b, 2*a + b] = 1
    for _ in range(30):
        x = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        h = (x + x.conj().T) / 2
        lam = rng.uniform(.07, 4)
        dt = 1e-4
        p = lam * dt
        u, w = expm(-1j * h * dt), expm(-1j * h / lam)
        true = np.vstack([sqrt(1-p) * keep, sqrt(p) * lose]) @ u
        sim = np.vstack([sqrt(1-p) * keep, sqrt(p) * lose @ w])
        cross = true.conj().T @ sim
        assert np.allclose(cross, u.conj().T @ ((1-p) * np.eye(4) + p * w))
        assert np.linalg.norm(cross - np.eye(4), 2) <= (
            .5 * np.linalg.norm(h, 2)**2 * (dt/lam + dt**2) + 1e-12)
        v = rng.normal(size=4) + 1j * rng.normal(size=4)
        v /= np.linalg.norm(v)
        old = v.reshape(2, 2)
        new = (sim @ v).reshape(2, 2, 2, 2).transpose(0, 1, 3, 2).reshape(8, 2)
        expected = (1-p) * old.T @ old.conj() + p * np.diag([1., 0.])
        assert np.allclose(new.T @ new.conj(), expected)
    print("Loss overlap and receiver independence checked on 30 random contacts")


def witnesses():
    print("N, alpha, beta, noisy witness, upper, independent ports")
    for power, (a, b) in product([6, 12, 18, 24], [(3, 0), (4, 0), (3, 3)]):
        n = 2**power
        r = 2**(power*a//6)
        lam = 2.**(-power*b//6)
        rate = r/n
        k = max(1, ceil(lam*r))
        lower = -expm1(k * log1p(-exp(-lam*r/k)*(1-abs(cos(rate*r/k)))))
        upper = min(1., r*r/n, r/(n-r+1)*sqrt(r/lam))
        single = -expm1(r * log1p(-exp(-lam)*(1-abs(cos(rate)))))
        assert max(lower, single) <= upper + 1e-9
        if (a, b) in [(4, 0), (3, 3)]:
            assert lower >= 1 - exp(-exp(-1)/4)
        print(f"{n}, {a}/6, {b}/6, {lower:.7f}, {upper:.7f}, {single:.7f}")


if __name__ == "__main__":
    lp_checks()
    swaps()
    erasure()
    witnesses()
