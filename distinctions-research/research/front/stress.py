"""Numerical and integer checks for stress. Requires only NumPy."""
import math
from collections import Counter
from itertools import product

import numpy as np

X = np.array([[0., 1.], [1., 0.]])
Y = np.array([[0., -1j], [1j, 0.]])
Z = np.diag([1., -1.])
PAULI = X, Y, Z


def spectrum(L):
    """Exact multiplicities from adding total spins. Energies in units 1/r."""
    mult = Counter()
    for k in range(L//2 + 1):
        m = math.comb(L, k) - (math.comb(L, k-1) if k else 0)
        j2 = L-2*k
        mult[j2] += m*(j2 + 2)
        if j2:
            mult[-j2-2] += m*j2
    return mult


def quantile(mult, num, den):
    costs = Counter()
    for h, count in mult.items():
        costs[abs(h)] += count
    mass = 0
    for h in sorted(costs):
        mass += costs[h]
        if mass*den >= num*sum(costs.values()):
            return h
    raise ValueError("Invalid quantile")


def count_checks():
    for L in list(range(1, 101))+[200, 500, 1000, 2000]:
        m = spectrum(L)
        d = 2**(L+1)
        assert sum(m.values()) == d
        assert sum(h*k for h, k in m.items()) == 0
        assert sum(h*h*k for h, k in m.items()) == 3*L*d
        assert max(map(abs, m)) == L+2
        total = sum(abs(h)*k for h, k in m.items())
        assert total == 2*(2*L+(L%2))*math.comb(L, L//2)
        if L in (1, 10, 100, 1000, 2000):
            c = total/d
            q = quantile(m, 99, 100)
            # N=a=1 in the two different closure models
            full_radius = math.sqrt((L+2+c/3)/2)
            radiation_radius = math.sqrt(2*c/3)
            print(f"L={L:4d}  mean={c:8.3f}  q99={q:4d}  peak={L+2:4d}"
                  f"  stock radius={full_radius:7.3f}  payload radius={radiation_radius:7.3f}")


def spin_checks():
    """Pauli-level diagonalization, tracial slope, two hidden polarized responses."""
    for L in range(1, 6):
        d = 2**(L+1)
        h = np.zeros((d, d), complex)
        shear = np.zeros_like(h)
        for j in range(L):
            for p, s in zip(PAULI, (1., -1., 0.)):
                term = np.kron(p, np.kron(np.eye(2**j), np.kron(p, np.eye(2**(L-1-j)))))
                h += term
                shear += s*term
        e, v = np.linalg.eigh(h)
        assert np.max(abs(e-np.rint(e))) < 1e-12
        assert Counter(np.rint(e).astype(int)) == spectrum(L)
        signs = np.where(e < -0.5, -1., 1.)
        signed = (v*signs) @ v.conj().T
        assert abs(np.trace(signed @ shear)) < 1e-10
        for unit, val in ((np.array([1., 1.]), L), (np.array([1., 1j]), -L)):
            psi = np.array([1.])
            for _ in range(L+1):
                psi = np.kron(psi, unit/math.sqrt(2))
            assert np.linalg.norm(h@psi-L*psi) < 1e-12
            assert abs(np.vdot(psi, shear@psi)-val) < 1e-12
    print("Direct Pauli spectra and hidden polarized pressure checks for L=1,...,5")


def tuned_swap():
    """Explicit full signed Hamiltonian with repeated costs and zero sector."""
    L = 2
    m = spectrum(L)
    energies = np.array(list(m.elements()))
    peak = max(abs(energies))
    levels = sorted({peak, *(peak-abs(h) for h in energies)})
    basis = list(product((0, 1), (1, -1), range(len(energies)), levels))
    index = {b: i for i, b in enumerate(basis)}
    charges = np.array([on*s*energies[j] for on, s, j, r in basis])
    reserve = np.array([r for on, s, j, r in basis])
    K = charges+reserve
    src, dst = [], []
    for j, h in enumerate(energies):
        src.append(index[(0, 1, j, peak)])
        dst.append(index[(1, 1 if h >= 0 else -1, j, peak-abs(h))])
    n = len(basis)
    switch = np.arange(n)
    switch[src], switch[dst] = dst, src
    assert np.array_equal(switch[switch], np.arange(n))
    assert np.array_equal(K[switch], K)
    assert np.array_equal(charges[dst], abs(energies))
    assert np.array_equal(reserve[dst], peak-abs(energies))
    assert np.max(abs(charges[switch]-charges)) == peak
    assert np.max(abs(K[switch]-K)) == 0
    G = np.zeros((n, n))
    G[src, dst] = G[dst, src] = 1.
    g = 0.37
    vals, vecs = np.linalg.eigh(np.diag(K)+g*G)
    for t in (0., 0.42, np.pi/(2*g), np.pi/g):
        psi = (vecs*np.exp(-1j*vals*t)) @ vecs[src].conj().T
        excitation = np.mean(charges @ (abs(psi)**2))
        assert abs(excitation-math.sin(g*t)**2*np.mean(abs(energies))) < 1e-12
        assert np.max(abs((abs(psi)**2)[src, range(len(src))]-math.cos(g*t)**2)) < 1e-12
    print(f"Closed resonant transfer and inverse on {n} states, peak detuning {peak}")


def op(a):
    return np.linalg.norm(a, ord=2)


def commutator(a, b):
    return a@b-b@a


def detuning_test(rng):
    """Independent degenerate blocks and arbitrary off-block strain response."""
    for _ in range(30):
        levels = np.array([-1., -1., -1., 2., 2., 4., 4., 4.])
        n = len(levels)
        K = np.diag(levels)
        W = np.zeros_like(K, dtype=complex)
        for level in np.unique(levels):
            i = np.flatnonzero(levels == level)
            z = rng.normal(size=(len(i), len(i)))+1j*rng.normal(size=(len(i), len(i)))
            W[np.ix_(i, i)] = np.linalg.qr(z)[0]
        raw = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
        V = (raw+raw.conj().T)/(2*n)
        gaps = levels[:, None]-levels[None, :]
        D = np.where(gaps == 0., V, 0.)
        A = np.divide(-V, gaps, where=gaps != 0., out=np.zeros_like(V))
        assert op(A+A.conj().T) < 1e-13
        assert op(commutator(K, A)-(D-V)) < 1e-13
        lower = op(commutator(D, W))
        assert abs(lower-op(W.conj().T@D@W-D)) < 1e-13
        e, q = np.linalg.eigh(1j*A)
        eps = 1e-5
        R = (q*np.exp(-1j*eps*e))@q.conj().T
        tuned = R@W@R.conj().T
        actual = op(commutator(K+eps*V, tuned))/eps
        assert abs(actual-lower) < 1e-5
    print("30 first-order retunings attain the projected commutator bound to tolerance")


def two_charge_test(rng):
    """Degenerate energies with a second charge splitting some of the blocks."""
    E = np.array([0., 0., 0., 0., 2., 2.])
    q = np.array([1., 1., 2., 2., 2., 2.])
    DE = E[:, None]-E[None, :]
    Dq = q[:, None]-q[None, :]
    same = (DE == 0) & (Dq == 0)
    for _ in range(20):
        raw = rng.normal(size=(6, 6))+1j*rng.normal(size=(6, 6))
        a = (raw-raw.conj().T)*(~same)
        Kp = np.diag(rng.normal(size=6)) - DE*a
        Qp = np.diag(rng.normal(size=6)) - Dq*a
        assert op(DE*Qp-Dq*Kp) < 1e-13
        inferred = np.divide(-Kp, DE, out=np.zeros_like(Kp), where=DE != 0)
        np.divide(-Qp, Dq, out=inferred, where=(DE == 0) & (Dq != 0))
        assert op(inferred-a) < 1e-13
        assert op((~same)*(Kp+DE*inferred)) < 1e-13
        assert op((~same)*(Qp+Dq*inferred)) < 1e-13
    print("20 simultaneous two-charge block eliminations")


def resonance_coverage():
    for m in (1, 2, 7, 17):
        width, charge = 0.38, 23
        span = width*charge
        # Include cell edges for the worst-case test. Integrate by midpoints.
        offsets = span*np.arange(2*m+1)/(2*m)
        centers = offsets[1::2]
        distance = np.min(abs(offsets[:, None]-centers), axis=1)
        assert np.isclose(distance.max(), span/(2*m))
        for z in (0.05, 0.2, 0.8, 1., 1.2):
            eta = z*span/(2*m)
            assert np.isclose(min(1., (eta/distance.max())**2), min(1., z*z))
            d = span*(np.arange(50000)+0.5)/(2*m*50000)
            sin = np.minimum(1., eta/d)
            assert np.max(d*sin) <= eta + 1e-14
            success = np.mean(sin**2)
            assert np.isclose(success, 1.-max(0., 1.-z)**2, atol=1e-8)
    print("20 optimized finite-band coverage checks")


def continuum_checks(rng):
    # A spherical cavity in Euclidean space, and its constant-curvature variant.
    p, R = 1.7, 2.5
    tension = p*R/2
    V = 4*np.pi*R**3/3
    area = 4*np.pi*R**2
    assert np.isclose(p*V, tension*area*(2/3))
    assert np.isclose(tension*area, 3*p*V/2)
    for u in np.linspace(0.01, 1.53, 101):
        # Unit curvature radius. Integral of cos(rho) over the ball.
        weighted_V = 4*np.pi*math.sin(u)**3/3
        area = 4*np.pi*math.sin(u)**2
        tension = p*math.tan(u)/2
        assert np.isclose(3*p*weighted_V, 2*tension*math.cos(u)*area)
    for _ in range(1000):
        n = rng.normal(size=3)
        n /= np.linalg.norm(n)
        u = rng.uniform(0, np.pi/2)
        x = math.sin(u)*n
        m = np.eye(3)+(math.cos(u)-1)*np.outer(n, n)
        S = rng.normal(size=(3, 3))
        S = S+S.T
        S /= op(S)
        hess = m.T@S@m-np.dot(x, S@x)*np.eye(3)
        bound = 2*(1-math.cos(u))+math.sin(u)**2
        assert op(hess-S) <= bound+2e-15 and bound <= 2*u*u+2e-15
    # Test the integrated divergence along a closed projective line against
    # X(y)=A y-y(y^T A y), an odd tangent field on the unit sphere.
    t = np.arange(256)*np.pi/256
    y = np.column_stack((np.cos(t), np.sin(t), np.zeros((len(t), 2))))
    v = np.column_stack((-np.sin(t), np.cos(t), np.zeros((len(t), 2))))
    for _ in range(40):
        A = rng.normal(size=(4, 4))
        integrand = np.sum(v*(v@A.T), axis=1)-np.sum(y*(y@A.T), axis=1)
        assert abs(np.mean(integrand)) < 1e-13
    print("Wall tension, 1000 curved strain bounds and 40 winding stress checks")


if __name__ == "__main__":
    rng = np.random.default_rng(390041)
    count_checks()
    spin_checks()
    tuned_swap()
    detuning_test(rng)
    two_charge_test(rng)
    resonance_coverage()
    continuum_checks(rng)
