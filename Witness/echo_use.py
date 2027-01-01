"""Recursion LXVII. Finite checks of the static gate and averaged-operator proof.
Use Python 3, NumPy and SciPy. Setting OPENBLAS_NUM_THREADS=1 is recommended.
"""
from math import ceil, floor, pi, sqrt

import numpy as np
from numpy.linalg import eigh, norm
from scipy.special import j0
from scipy.stats import binom

try:
    from threadpoolctl import threadpool_limits
    _threads = threadpool_limits(limits=1, user_api="blas")
except ImportError:
    pass


def check(a, b, tol=1e-10):
    error = float(np.max(np.abs(np.array(a) - np.array(b))))
    assert error < tol, (error, tol)
    return error



def chart():
    """Actual ring profile. Sampled scaled constants, not interval bounds."""
    results = []
    for T in (32, 64, 128, 256, 512):
        F, b = 2*pi/T, T**3
        G = F*(1-1/b)

        def common(s):
            return j0(np.sin(F*s/2)/F)*j0(np.sin(G*s/2)/G)

        def a(s):
            return np.abs(np.sin(F*s/4)*common(s))

        s = np.linspace(0, T/4, 2001)
        y = np.linspace(0, 1.5*T, 20001)
        x = np.linspace(-1, 1, 1001)
        row = (T, T*np.max(a(s)), np.max((1+s)*np.abs(np.cos(F*s/4)*common(s))),
               np.max(a(y)*(1+np.abs(y-T))),
               T*T*np.max(np.abs(a(T+x)**2-j0(0.5*x)**4)))
        assert max(row[1:]) < 9
        results.append(row)
    print("Ring profile (T, T max preflight |a|, scaled |r|, scaled |a|, scaled peak error)")
    for row in results:
        print("%4d  %.6f  %.6f  %.6f  %.6f" % row)


def far_dates():
    """Check the binomial exponent at long waits using exact binomial tails."""
    for ell in (32, 64, 128, 256, 512):
        delta = ell**(-1/8)
        k = ceil(ell*(1+delta))
        n = floor(k*(1-j0(0.5*delta)**4)/2)
        # Test a mismatch rate close to, but below, the tracial rate.
        m = 0.5-3/ell**2
        log2p = binom.logcdf(n, k-1, m)/np.log(2.)
        assert log2p < -ell
        print("Tail check ell=%d k=%d n=%d log2(T p_{k-1})=%.5f" %
              (ell, k, n, ell+log2p))


# Two-mode Fock basis |00>, |01>, |10>, |11>. Real exchange between
# neighboring modes has no intervening Jordan-Wigner string.
eye = np.eye
kron = np.kron
hop = np.zeros((4, 4))
hop[1, 2] = hop[2, 1] = 1
Z = np.diag([-1., 1.])
src = kron(Z, eye(2))
dst = kron(eye(2), Z)
tag = (eye(4)+src)/4
data = kron(hop, eye(2))
swap = kron(eye(2), hop)
input_sign = kron(src, eye(2))
output_n = kron(eye(4), (eye(2)+Z)/2)


def timeseries(H, initial_diag, read_diag, dates):
    """Trace of a diagonal test against an evolved signed input."""
    e, U = eigh(H)
    rho = U.T @ (initial_diag[:, None]*U)
    obs = U.T @ (read_diag[:, None]*U)
    phases = np.exp(-1j*np.asarray(dates)[:, None]*e[None, :])
    return np.real(np.sum((phases @ (rho*obs))*phases.conj(), axis=1))


def count_operators(k):
    free, count, state = np.zeros((1, 1)), np.zeros(1), np.ones((1, 1))
    for _ in range(k):
        free = kron(free, eye(4)) + kron(eye(len(free)), hop)
        count = np.repeat(count, 4) + np.tile(np.diag((eye(4)-dst)/2), len(count))
        state = kron(state, tag)
    return free, count, state


def direct_gate(k, n, lam, dates):
    """Full interacting Fock evolution in one fixed reference sector."""
    free, count, rho = count_operators(k)
    H = (kron(free, eye(8)) + kron(eye(len(free)), data)
         + lam*kron(np.diag(count <= n), swap))
    return timeseries(H, np.diag(kron(rho, input_sign/4)),
                      np.tile(np.diag(output_n), len(free)), dates)


def reduced_gate(k, n, lam, dates):
    """Exact invariant-sector reduction. Active tags have one particle.
    All other tags stay matched. The active tags start in the permutation-
    symmetric space, with r mismatches. The matrix element for changing r
    counts the moves and divides by the normalized word multiplicities.
    """
    out = np.zeros(len(dates))
    for active in range(k+1):
        weight = binom.pmf(active, k, 0.5)
        if weight < 1e-15:
            continue
        d = active+1
        r = np.arange(active)
        t = np.sqrt((r+1)*(active-r))
        tag_h = np.diag(t, 1) + np.diag(t, -1)
        H = (kron(tag_h, eye(8)) + kron(eye(d), data)
             + lam*kron(np.diag(np.arange(d) <= n), swap))
        rho = np.zeros(8*d)
        rho[-8:] = np.diag(input_sign)/4
        out += weight*timeseries(H, rho, np.tile(np.diag(output_n), d), dates)
    return out


def gate_test():
    # The direct two-mode toy has T=pi/2, and m(T+x)=sin(x)^2/2.
    # This is a gate check. It is not the dispersive ring.
    T, delta = pi/2, 0.38
    dates = T*np.array([0., 0.4, 0.65, 1., 1.3, 1.5])
    lam = pi/(4*delta)
    for k, n in ((1, 0), (2, 0), (3, 1)):
        check(direct_gate(k, n, lam, dates), reduced_gate(k, n, lam, dates))
    check(direct_gate(2, 0, 0., dates), np.zeros(len(dates)))
    print("Small gate checks: full Fock and reduced evolution agree, deleted gate gives zero")
    print("Toy output occupation difference at s/T =", dates/T)
    for k in (8, 24, 48, 96):
        n = floor(k*np.sin(delta)**2/2)
        signal = reduced_gate(k, n, lam, dates)
        print("k=%2d n=%d" % (k, n), np.round(signal, 6))
        assert np.max(np.abs(signal)) <= 1+1e-10
    assert signal[-1] > 0.8 and abs(signal[1]) < 0.01


def evolve(e, U, X, t, integral=False):
    d = e[:, None]-e[None, :]
    phase = np.exp(-1j*d*t)
    if integral:
        phase = t*np.exp(-0.5j*d*t)*np.sinc(d*t/(2*pi))
    return U @ (phase*(U.T @ X @ U)) @ U.T


def dephasing_test():
    k = 3
    free, count, state = count_operators(k)
    P = np.diag(count <= 1)
    e, U = eigh(free)
    et, Ut = eigh(hop)
    for t in np.linspace(0, 1.57, 11):
        rho = evolve(e, U, state, t)
        single = evolve(et, Ut, tag, t)
        alpha = abs(np.sin(t))
        m = (1-alpha**2)/2
        dephased = (single+dst@single@dst)/2
        check(norm(single-dephased, ord="nuc"), alpha*sqrt(1-alpha**2))
        rd = kron(kron(dephased, dephased), dephased)
        check(np.trace(P@rho), binom.cdf(1, k, m))
        assert norm(P@(rho-rd), ord="nuc") <= k*alpha*sqrt(binom.cdf(1, k-1, m))+1e-11
    print("Dephasing and projection estimates: 11 dates")


def gram_test():
    """One tag with partial correlation. Exact full Fock evolution and
    Gauss quadrature independently audit the integrated Duhamel step.
    """
    eta, lam = 0.73, 1.32
    V = lam*kron((eye(4)+dst)/2, swap)
    H0 = kron(hop, eye(8))+kron(eye(4), data)
    H = H0+V
    e0, U0 = eigh(H0)
    e, U = eigh(H)
    X = kron(eye(4)+eta*src, input_sign)
    dim = len(H)
    L = pi/8
    WT = evolve(e0, U0, X, L, True)
    full = evolve(e, U, X, L, True)

    def projected_integral(t):
        c2 = t/2+np.sin(2*t)/4
        c4 = 3*t/8+np.sin(2*t)/4+np.sin(4*t)/32
        return kron(c2*eye(4)+eta*c4*src, input_sign)

    x, weights = np.polynomial.legendre.leggauss(20)
    s, weights = (1+x)*L/2, weights*L/2
    r2 = np.cos(s[:, None]-s[None, :])**2
    c = np.cos(s)**2
    p2 = c[:, None]*c[None, :]
    gram = r2+eta**2*r2**2-p2-eta**2*p2**2
    check(norm(WT-projected_integral(L))**2/dim, weights @ gram @ weights)
    approx = WT.copy()
    for t, weight in zip(s, weights):
        W = evolve(e0, U0, X, L-t, True)
        EW = projected_integral(L-t)
        check(V@EW-EW@V, 0)
        comm = V@(W-EW)-(W-EW)@V
        approx -= 1j*weight*evolve(e, U, comm, t)
    err = check(full, approx)
    print("Averaged projection Gram and integrated Duhamel, max residual %.3g" % err)


if __name__ == "__main__":
    chart()
    far_dates()
    gate_test()
    dephasing_test()
    gram_test()
    print("echo_use.py passed")

