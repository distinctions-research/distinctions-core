"""Erased-site readout in a fixed autonomous qubit network.

Run with Python 3.10+, NumPy and SciPy. No inputs, downloads or output files.
All randomness is seeded. Floating point calculations illustrate the analytic
results. The phase tests check a sharp distinction between perfect access and
an initially perfect reading. The packing tests certify worst-case errors by
small Hermitian matrices on exact invariant sectors (up to numerical roundoff).

Each erasure is a single snapshot with known erased locations. The program
does not simulate a channel that attacks the same evolving input repeatedly.
"""
import os

# Avoid thread overhead for many narrow projections on dense eigenspaces.
if __name__ == "__main__":
    for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
                 "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        os.environ[name] = "1"

from itertools import combinations, product
from math import comb
import numpy as np
from scipy.linalg import eigh, eigvalsh, svd


def check_close(x, y, tol=2e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def add_pauli(H, coefficient, *term):
    """Add a signed Pauli string. Site 0 is the least significant bit."""
    source = np.arange(len(H))
    target = source.copy()
    phase = np.ones(len(H), dtype=np.complex128)
    for site, letter in term:
        sign = 1 - 2 * ((source >> site) & 1)
        if letter in "XY":
            target ^= 1 << site
        if letter in "ZY":
            phase *= sign
        if letter == "Y":
            phase *= 1j
    H[target, source] += coefficient * phase


def network(n, seed):
    """A connected chain with local fields and all adjacent two-site terms."""
    rng = np.random.default_rng(seed)
    H = np.zeros((1 << n, 1 << n), dtype=np.complex128)
    for i in range(n):
        for p in "XYZ":
            add_pauli(H, rng.normal(), (i, p))
    for i in range(n - 1):
        for p, q in product("XYZ", repeat=2):
            add_pauli(H, rng.normal(), (i, p), (i + 1, q))
    check_close(H, H.conj().T)
    H /= np.sqrt(3 * n + 9 * (n - 1))
    return H


def bipartition(V, n, erased):
    """Columns of V as an array (survivor, erased, column)."""
    assert V.ndim == 2 and len(V) == 1 << n
    assert len(set(erased)) == len(erased) and all(0 <= i < n for i in erased)
    omitted = [n - 1 - i for i in erased]
    kept = [i for i in range(n) if i not in omitted]
    A = V.reshape((2,) * n + (V.shape[1],)).transpose(kept + omitted + [n])
    return A.reshape(1 << len(kept), 1 << len(omitted), V.shape[1])


def gram(frequencies, duration):
    """Exact continuous-time Gram formula, up to floating point evaluation."""
    phi = (frequencies[None, :] - frequencies[:, None]) * (duration / 2)
    return np.exp(1j * phi) * np.sinc(phi / np.pi)


def helstrom(X, Y):
    """Equal-prior optimal error at each known phase on the retained sites."""
    rx = np.einsum("ikt,jkt->tij", X, X.conj())
    ry = np.einsum("ikt,jkt->tij", Y, Y.conj())
    return (1 - np.abs(np.linalg.eigvalsh(rx - ry)).sum(axis=1) / 2) / 2


def fourier_test():
    n, erased = 3, (0,)
    H = network(n, 6021)
    E, V = eigh(H)
    D = len(E)
    A = np.zeros_like(H)
    add_pauli(A, 1.0, (erased[0], "Z"))
    a = V.conj().T @ A @ V
    i, j = np.where(~np.eye(D, dtype=bool))
    frequencies = np.r_[0.0, E[i] - E[j]]
    delta = np.min(np.diff(np.sort(frequencies)))
    amin = np.abs(a[i, j]).min()
    assert delta > 1e-9 and amin > 1e-9
    T = 6 * np.pi / delta
    G = gram(frequencies, T)
    # An independent integral identity under bisection of the phase interval.
    half = gram(frequencies, T / 2)
    shift = np.exp(1j * frequencies * T / 2)
    check_close(G, (half + half * (shift.conj()[:, None] * shift[None, :])) / 2)
    gmin = eigvalsh(G)[0]
    assert gmin > 0
    # For x orthogonal to y, sum_i |x_i|^2 |y_i|^2 <= 1/2.
    # Helstrom error >= |<y(t)|A|x(t)>|^2/4 by contraction under partial trace.
    uniform_lower = gmin * amin**2 / 8

    rng = np.random.default_rng(233)
    times = np.r_[0.0, T * rng.random(8 * len(frequencies))]
    waves = np.exp(1j * np.outer(times, frequencies))
    discrete = waves.conj().T @ waves / len(times)
    dmin = eigvalsh(discrete)[0]
    assert dmin > 0
    phase = np.exp(-1j * np.outer(times, E))
    trials = []
    # A perfect initial bit from a surviving site. No passive code designer.
    trials.append((V.conj().T[:, 0], V.conj().T[:, 2]))
    # A pair saturating the diagonal mass bound, and the least visible pair.
    U = np.eye(D, dtype=np.complex128)
    trials.append(((U[:, 0] + U[:, 1]) / np.sqrt(2),
                   (U[:, 0] - U[:, 1]) / np.sqrt(2)))
    p = np.argmin(np.abs(a[i, j]))
    trials.append((U[:, j[p]], U[:, i[p]]))
    for _ in range(6):
        Q, _ = np.linalg.qr(rng.normal(size=(D, 2)) + 1j * rng.normal(size=(D, 2)))
        trials.append((Q[:, 0], Q[:, 1]))
    for number, (x, y) in enumerate(trials):
        check_close(np.vdot(x, y), 0.0)
        overlap_mass = np.sum(np.abs(y.conj() * x)**2)
        assert overlap_mass <= 0.5 + 1e-12
        coeff = np.r_[np.sum(y.conj() * a.diagonal() * x),
                      y[i].conj() * a[i, j] * x[j]]
        X, Y = V @ (phase * x).T, V @ (phase * y).T
        signal = np.sum(Y.conj() * (A @ X), axis=0)
        check_close(signal, waves @ coeff)
        continuous_sq = np.vdot(coeff, G @ coeff).real
        assert continuous_sq / 4 >= uniform_lower - 1e-12
        check_close(np.vdot(coeff, discrete @ coeff), np.mean(np.abs(signal)**2))
        errors = helstrom(bipartition(X, n, erased), bipartition(Y, n, erased))
        assert np.min(errors - np.abs(signal)**2 / 4) >= -1e-11
        assert errors.mean() >= dmin * amin**2 / 8 - 1e-11
        if number == 0:
            check_close(errors[0], 0.0)
            assert errors.max() > 1e-5
            initial_bit_error = errors.mean()
    # A translated internal handle cannot be a nonzero affine function of G.
    C = 1j * (H @ A - A @ H)
    check_close((V.conj().T @ C @ V).diagonal(), 0)
    fit = np.linalg.lstsq(np.c_[H.ravel(), np.eye(D).ravel()], C.ravel(), rcond=None)[0]
    check_close(fit, 0.0)
    assert np.linalg.norm(C) > 1e-2
    print(f"Fourier test n={n}, erased={erased}, frequencies={len(frequencies)}, "
          f"min spacing={delta:.7g}, min |Aij|={amin:.7g}")
    print(f"  T={T:.7g}, Gram min={gmin:.7g}, uniform interval mean error "
          f">= {uniform_lower:.7g} for orthogonal inputs")
    print(f"  Initially perfect bit, sampled phase-aware mean error={initial_bit_error:.7g}, "
          f"{len(times)} phases, {len(trials)} orthogonal-pair tests passed.")
    print(f"  i[G,A] has Frobenius norm {np.linalg.norm(C):.7g} "
          "and zero least-squares projection onto span(I,G).")

    # Distinct gaps alone do not suffice. A connected diagonal three-qubit
    # network preserves computational words exactly, with no hidden decoder.
    H0 = np.zeros_like(H)
    terms = [((i0, "Z"),) for i0 in range(n)]
    terms += [((a0, "Z"), (b0, "Z")) for a0, b0 in combinations(range(n), 2)]
    for k, term in enumerate(terms):
        add_pauli(H0, 5**k, *term)
    e = H0.diagonal().real
    assert len(set(e[i] - e[j])) == D * (D - 1)
    for E0 in combinations(range(n), 1):
        words = bipartition(U[:, [0, -1]], n, E0)
        check_close(helstrom(words[:, :, :1], words[:, :, 1:]), 0.0)
    print("  Diagonal control has distinct gaps and a perfect bit after any one erasure.")



def compression(U, parts):
    """Compression of (UU†) tensor identity to the r selected energy lines."""
    R, d, r = parts.shape
    a = (U.conj().T @ parts.reshape(R, d * r)).reshape(-1, r)
    return a.conj().T @ a


def new_columns(old, parts):
    """An orthonormal basis of the new reduced support after projection."""
    X = parts.reshape(len(parts), -1)
    if old.shape[1]:
        for _ in range(2):
            X = X - old @ (old.conj().T @ X)
    U, singular, _ = svd(X, full_matrices=False)
    return U[:, singular > 1e-12]


def pack(V, r, L, k, seed):
    """Choose L disjoint groups of r energy eigenvectors.

    The score on an unused eigenline is the sum, over all known erasures E,
    of its weight in earlier reduced supports. After j groups each support
    has rank at most r*j*2**k. Tensoring by identity on the omitted sites
    multiplies that trace by another 2**k. Taking r lowest scores among
    D-r*j unused lines costs at most r**2*j*comb(n,k)*4**k/(D-r*j).
    This covers the trace of every one of the next compressed error maps.
    """
    D = len(V)
    n = D.bit_length() - 1
    assert D == 1 << n and V.shape == (D, D)
    assert 1 <= k < n and 2 <= r and 2 <= L and r * L <= D
    sets = list(combinations(range(n), k))
    R, d = D >> k, 1 << k
    have = {E: np.empty((R, 0), complex) for E in sets}
    decoder = {E: [] for E in sets}
    cost = np.zeros(D)
    # A fixed, seeded tie order handles the initially empty support.
    remaining = np.random.default_rng(seed).permutation(D)
    groups = []
    for j in range(L):
        indices = np.argsort(cost[remaining], kind="stable")
        labels = remaining[indices[:r]]
        bound = r * r * j * comb(n, k) * 4**k / (D - r * j)
        assert cost[labels].sum() <= bound + 1e-10
        remaining = remaining[indices[r:]]
        groups.append(labels)
        actual = np.zeros(r)
        additions = np.zeros(D)
        for E in sets:
            X = bipartition(V[:, labels], n, E)
            old = have[E]
            leakage = compression(old, X)
            actual += leakage.diagonal().real
            assert eigvalsh(leakage)[-1] <= bound + 1e-10
            U = new_columns(old, X)
            have[E] = np.column_stack((old, U))
            decoder[E].append(U)
            # Sum over all energy lines in the entire space for the trace check.
            if U.shape[1]:
                Y = bipartition(V, n, E)
                coeff = (U.conj().T @ Y.reshape(R, d * D)).reshape(-1, D)
                additions += np.sum(np.abs(coeff)**2, axis=0)
        check_close(actual, cost[labels])
        cost += additions
        exact_trace = sum(d * have[E].shape[1] for E in sets)
        check_close(cost.sum(), exact_trace)
        assert exact_trace <= r * (j + 1) * len(sets) * d**2
        print(f"  label {j}: selected lines={labels.tolist()}, "
              f"sum of leakage traces={actual.sum():.8g}, bound={bound:.8g}")
    assert len(np.unique(np.concatenate(groups))) == r * L
    for W in have.values():
        check_close(W.conj().T @ W, np.eye(W.shape[1]))
    return groups, decoder


def readout(n, E, bases, states):
    """Fixed readout. All previously unused dimensions go to label zero."""
    X = bipartition(states, n, E)
    R, d, m = X.shape
    out = np.zeros((len(bases), m))
    for j, U in enumerate(bases):
        amp = (U.conj().T @ X.reshape(R, d * m)).reshape(-1, m)
        out[j] = np.sum(np.abs(amp)**2, axis=0)
    out[0] += 1.0 - out.sum(axis=0)
    assert out.min() > -2e-10 and out.max() < 1.0 + 2e-10
    return out


def verify_code(Energies, V, groups, decoder):
    """Check the same readout at every phase and every eigenline superposition.

    In one group, the error of a coefficient vector c is c* R c with R
    the compressed wrong-label effect. Evolution conjugates R by a diagonal
    unitary, preserving its largest eigenvalue. Sampled trajectories below
    test the implementation, and that eigenvalue gives the uniform result.
    """
    D, r = len(V), len(groups[0])
    n = D.bit_length() - 1
    k = len(next(iter(decoder)))
    L = len(groups)
    bound = r * r * (L - 1) * comb(n, k) * 4**k / (D - r * (L - 1))
    worst = np.zeros((L, len(decoder)))
    observed = np.zeros_like(worst)
    rng = np.random.default_rng(409)
    for j, selected in enumerate(groups):
        basis, energies = V[:, selected], Energies[selected]
        energies = energies - energies.min()
        spread = np.ptp(energies)
        assert spread > 1e-10
        # This superposition evolves to an orthogonal one after pi / spread.
        endpoints = np.zeros(r, complex)
        endpoints[[energies.argmin(), energies.argmax()]] = 1 / np.sqrt(2)
        timed = np.pi * np.array([0, 0.1, 0.4, 1, 3.5, 13.3, 109.97]) / spread
        phases = np.exp(-1j * np.outer(energies, timed))
        random_coeff = rng.normal(size=r) + 1j * rng.normal(size=r)
        random_coeff /= np.linalg.norm(random_coeff)
        samples = np.hstack([x[:, None] * phases for x in
                            (endpoints, np.ones(r) / np.sqrt(r), random_coeff)])
        check_close(np.vdot(samples[:, 0], samples[:, 3]), 0.0)
        states = basis @ samples
        for eidx, (E, bases) in enumerate(decoder.items()):
            X = bipartition(basis, n, E)
            effects = np.array([compression(U, X) for U in bases])
            # Newer decoding spaces should be orthogonal to this entire input.
            check_close(effects[j + 1:], 0)
            check_close(effects.sum(axis=0), np.eye(r))
            error = np.eye(r) - effects[j]
            if j == 0:
                error = effects[1:].sum(axis=0)
            check_close(error, effects[:j].sum(axis=0))
            values, coeffs = eigh(error)
            assert values[0] > -2e-10
            worst[j, eidx] = max(0.0, values[-1])
            # The maximizing vector is queried directly. Conjugating it by
            # the inverse evolution gives the same maximum at any other time.
            worst_vector = basis @ coeffs[:, -1:]
            response = readout(n, E, bases, np.hstack((states, worst_vector)))
            check_close(1 - response[j, -1], values[-1])
            observed[j, eidx] = np.max(1 - response[j, :-1])
            predicted = np.sum(samples.conj() * (error @ samples), axis=0)
            check_close(predicted, 1 - response[j, :-1])
    assert np.all(observed <= worst + 2e-10)
    assert worst.max() <= bound + 2e-10
    loc = np.unravel_index(worst.argmax(), worst.shape)
    print(f"  Worst instantaneous error over every input, time and known erasure "
          f"= {worst.max():.9g}, bound={bound:.9g}")
    print(f"  Maximizer label={loc[0]}, erased={list(decoder)[loc[1]]}, "
          f"max over {L * len(decoder) * samples.shape[1]} evolving queries "
          f"= {observed.max():.9g}")


def packing_tests():
    n = 9
    H = network(n, 8441)
    E, V = eigh(H, driver="evd")
    check_close(H @ V, V * E)
    check_close(V.conj().T @ V, np.eye(len(E)))
    for r, L in [(2, 3), (3, 2)]:
        print(f"Greedy invariant packing n={n}, r={r}, L={L}, "
              f"one known erasure, all {n} sites tested")
        groups, decoder = pack(V, r, L, 1, 125 + r)
        verify_code(E, V, groups, decoder)


if __name__ == "__main__":
    assert __debug__, "Run without -O to retain the checks"
    fourier_test()
    packing_tests()

