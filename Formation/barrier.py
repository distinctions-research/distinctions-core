"""Recursion LXVIII. Finite audits for the active energy obstruction.

The fixed-charge propagation keeps all table and matter amplitudes.
It evaluates records by contracting the exact D-conjugated mixed input,
including a separate contraction with the target record observable.
"""
from itertools import combinations, product

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply

try:
    from threadpoolctl import threadpool_limits
    _threads = threadpool_limits(limits=1, user_api="blas")
except ImportError:
    pass

C, A = 39/40, 1/8
X = np.array([[0., 1.], [1., 0.]])
Y = np.array([[0., -1j], [1j, 0.]])
Z = np.diag([1., -1.])
I = np.eye(2)
RECORD = (I+C*X+A*Y)/2


def close(x, y, tol=5e-10):
    assert np.max(np.abs(np.asarray(x)-np.asarray(y))) < tol, (x, y)


def edges(n, k):
    s, r = divmod(k, n-1)
    f = [((i+s+int(i+r >= n)) % n) for i in range(1, n)]
    # Cell order is B0,W0,B1,W1,... throughout. Cross e_i has label 2i+1.
    return ([(2*i, 2*((i+j) % n)+1) for i in range(n) for j in (0, 1)]
            + [(2*i, 2*j+1) for i, j in enumerate(f, 1)])


def incidence(n, k):
    a = np.zeros((n, n))
    for x, y in edges(n, k):
        a[x//2, y//2] += 1
    return a


def geometry_test():
    tables = 0
    # A two-step triangular move is a difference of honeycomb ports.
    tri = [(0, 0), (1, 0), (0, 1)]
    two = {(a-c, b-d) for a, b in tri for c, d in tri}
    assert len({(a+c, b+d) for a, b in two for c, d in two}) == 19
    for n in range(3, 26):
        ds = []
        for k in range(n*(n-1)):
            a = incidence(n, k)
            d = int(np.sum(a == 2))
            ds.append(d)
            close(np.sum(a*a), 3*n-1+2*d)
            assert np.linalg.svd(a, compute_uv=False).sum() <= np.sqrt(n*(3*n-1+2*d))+1e-10
            if d:
                for x, y in edges(n, k):
                    assert ((y//2-x//2) % n) in (0, 1, 2, n-1)
                for side in (a, a.T):
                    adjacent = side @ side.T
                    assert np.max(np.sum((adjacent @ adjacent) > 0, axis=1)) <= 17
            tables += 1
        assert np.max(np.abs(np.diff(ds+[ds[0]]))) <= 1
    print("Incidence, spectral capacity, duplicate steps and radius-four counts:", tables, "tables")


def config(n):
    words = [sum(1 << i for i in idx) for idx in combinations(range(2*n), n)]
    addr = {z: i for i, z in enumerate(words)}
    # One charge per cell, with basis |B>,|W>.
    seed = [addr[sum(1 << (2*i+a) for i, a in enumerate(bits))]
            for bits in product((0, 1), repeat=n)]
    return words, addr, seed


def sector(n, kap):
    words, addr, seed = config(n)
    L, g = n*(n-1), len(words)
    rows, cols, vals = [], [], []
    masks, dup, occupation = [], [], []
    for k in range(L):
        bonds = edges(n, k)
        dup += [np.sum(incidence(n, k) == 2)]*g
        for j, z in enumerate(words):
            p = g*k+j
            mask = 0
            for label, (x, y) in enumerate(bonds):
                nx, ny = (z >> x) & 1, (z >> y) & 1
                # White particle-hole transformation. The original signs
                # differ exactly for equal transformed occupations.
                mask |= int(nx == ny) << label
                if nx == ny:
                    continue
                lo, hi = sorted((x, y))
                phase = (-1)**((z >> (lo+1)) & ((1 << (hi-lo-1))-1)).bit_count()
                to = g*k+addr[z ^ (1 << x) ^ (1 << y)]
                rows.append(to)
                cols.append(p)
                vals.append(1j*(ny-nx)*phase)
            for d in (1, -1):
                rows.append(((k+d) % L)*g+j)
                cols.append(p)
                vals.append(kap)
            masks.append(mask)
            occupation.append((z >> 2) & 1)
    H = coo_matrix((vals, (rows, cols)), shape=(L*g, L*g)).tocsr()
    assert (H-H.getH()).nnz == 0
    return H, np.array(masks), np.array(dup), np.array(occupation), np.array(seed)


def physical_inputs(n, masks, seed, message):
    rho = np.ones((1, 1))
    for i in range(n):
        sign = message if i == 1 else 1
        rho = np.kron(rho, (I+sign*(A*X-C*Y))/2)
    d = len(seed)
    # Blocks of D rho D after tracing all record registers. The second
    # block inserts Z on e_1 before the trace. Each factor is computed
    # in its own 2x2 physical register, including the imaginary entries.
    reduced = np.zeros((2, d, d), dtype=complex)
    site = 3
    operators = (I, X)
    for j, x in enumerate(masks[seed]):
        for l, y in enumerate(masks[seed]):
            extra = int((x ^ y) & ~(1 << site)).bit_count()
            factors = operators[(x >> site) & 1] @ RECORD @ operators[(y >> site) & 1]
            reduced[:, j, l] = (rho[j, l]*C**extra
                               * np.array([np.trace(factors), np.trace(factors @ Z)]))
    close(np.trace(reduced[0]), 1.)
    close(np.trace(reduced[1]), 0.)
    for r in reduced:
        close(r, r.conj().T)
    return reduced, 1.-2*((masks >> site) & 1)


def observe(U, rho, diagonal):
    return np.einsum('ij,ij,i->', U @ rho, U.conj(), diagonal).real


def test_mixed(n, kap):
    H, masks, dup, occupation, seed = sector(n, kap)
    seed_map = np.zeros((H.shape[0], len(seed)), dtype=complex)
    seed_map[seed, np.arange(len(seed))] = 1.
    velocity = -1j*(H @ seed_map)
    tstar = A*C**2/(288+48*kap)
    propagated = expm_multiply(-1j*tstar*H, seed_map, traceA=0.)
    longer = expm_multiply(-0.04j*H, seed_map, traceA=0.)
    signs, bumps = [], []
    for sign in (1, -1):
        (rho, tagged), flag = physical_inputs(n, masks, seed, sign)
        initial_energy = np.trace(H[seed][:, seed].toarray() @ rho)
        close(initial_energy, C**3*(2*n-1-2*(1-sign)))
        signed = [(rho, occupation, 2*sign*A*C**2),
                  (tagged, flag, 4*(sign+1)*A*C**2)]
        for block, observable, expected in signed:
            derivative = 2*np.einsum('ij,ij,i->', velocity @ block,
                                      seed_map.conj(), observable).real
            close(derivative, expected)
        close(observe(seed_map, tagged, flag), 0.)
        close(observe(seed_map, rho, occupation), 0.5)
        signs.append(observe(propagated, tagged, flag))
        bumps.append(observe(longer, tagged, flag))
        close(observe(longer, rho, np.ones(len(masks))), 1.)
        assert abs(observe(propagated, rho, occupation)-0.5) >= A*C**2*tstar/2
    assert signs[0]-signs[1] >= 4*A*C**2*tstar
    print(f"N={n} D={H.shape[0]} record gap at certified t* {signs[0]-signs[1]:.8g}"
          f" and at 0.04 {bumps[0]-bumps[1]:.8g}")
    return H, dup


def test_spectral():
    n, kap = 4, 0.12
    H, dup = test_mixed(n, kap)
    full = H.toarray()
    eigen, vectors = np.linalg.eigh(full)
    cut = 1.82*n
    hi = vectors[:, eigen >= cut]
    assert hi.shape[1] > 0
    # Finite one-step version, sharper Frobenius coefficient at d=0.
    lim = np.sqrt(n*(3*n-1))+2*kap
    assert lim < cut
    leak = np.linalg.norm(hi[dup == 0, :], 2)
    upper = 2*kap*np.linalg.norm(hi[dup <= 1, :], 2)/(cut-lim)
    assert leak <= upper+1e-10
    print(f"High eigenspace rank {hi.shape[1]}, d=0 leakage norm {leak:.8g},"
          f" one-step upper bound {upper:.8g}")


if __name__ == "__main__":
    assert C**3*(2-4/256) > 1.839 > 1.82 > np.sqrt(3.2)
    geometry_test()
    test_mixed(3, 0.4)
    test_spectral()
    test_mixed(5, 0.4)
    print("barrier.py passed")

