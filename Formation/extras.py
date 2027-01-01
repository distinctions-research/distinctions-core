"""Small-cycle audits accompanying audit.md and window.md.
They test the finite identities. No limiting exponent is fitted here.
"""
from itertools import combinations

import numpy as np
from numpy.linalg import eigh, norm, svd

try:
    from threadpoolctl import threadpool_limits
    _threads = threadpool_limits(limits=1, user_api="blas")
except ImportError:
    pass


def close(x, y, tol=1e-10):
    assert np.max(abs(np.asarray(x)-np.asarray(y))) < tol


def model(n, q, lam):
    g = n*(n-1)
    occ = [sum(1 << i for i in c) for c in combinations(range(2*n), q)]
    idx = {a: i for i, a in enumerate(occ)}
    d = len(occ)
    blocks = np.zeros((g, d, d), complex)
    for k in range(g):
        s, r = divmod(k, n-1)
        for i in range(n):
            # Order B_0,...,B_{N-1}, W_0,...,W_{N-1}.
            for w in [i, i+1]+([i+s+(i+r >= n)] if i else []):
                j = n+w % n
                for x, z in enumerate(occ):
                    if (z >> j) & 1 and not (z >> i) & 1:
                        y = idx[z ^ (1 << j) ^ (1 << i)]
                        parity = ((z >> (i+1)) & ((1 << (j-i-1))-1)).bit_count()
                        blocks[k, y, x] += 1j*lam*(-1)**parity
                        blocks[k, x, y] -= 1j*lam*(-1)**parity
    W = diagonal(blocks)
    S = np.roll(np.eye(g*d), d, axis=0)
    return S, W, blocks


def diagonal(blocks):
    k, d, _ = blocks.shape
    return np.einsum("ab,acd->acbd", np.eye(k), blocks).reshape(k*d, k*d)


def comm(A, B):
    return A @ B - B @ A


def shift_Q(Z, j, d):
    return np.roll(Z, (-j*d, j*d), axis=(0, 1))


def normalized_norm(Z, p):
    return np.mean(svd(Z, compute_uv=False)**p)**(1/p)


def window_test(n, q, lam, m):
    S, W, blocks = model(n, q, lam)
    d = blocks.shape[1]
    H = W+S+S.T
    p = int(2*np.ceil(np.log(n*(n-1))))
    mean = diagonal(sum(np.roll(blocks, -j, axis=0) for j in range(m))/m)
    C = W-mean
    B = sum((1-j/m)*shift_Q(C, j, d) for j in range(m))
    F = sum(shift_Q(comm(W, S), j, d) for j in range(1, m+1))/m
    G = sum(shift_Q(comm(mean, S), j, d) for j in range(1, m+1))/m
    WB = comm(W, B)
    residual = comm(H, S+B)-comm(mean, S)-F+G-WB
    close(residual, 0)
    assert normalized_norm(B, p) <= 2*lam*m**1.5*np.sqrt(p)
    for Z in (F, G, comm(mean, S)):
        assert normalized_norm(Z, p) <= 2*lam*np.sqrt(p/m)
    assert normalized_norm(WB, p) <= 40*lam**2*m**2*p
    print("Centered shift n=%d q=%d m=%d p=%d max entry error %.3g" %
          (n, q, m, p, np.max(abs(residual))))


def audit_test():
    n, lam, delta = 6, 0.07, 0.12
    S, W, blocks = model(n, 1, lam)
    D = S+S.T
    H = D+W
    V = 1j*(S.T-S)
    d = 2*n
    cells = np.tile(np.arange(n), 2)
    table = np.arange(len(blocks))[:, None]
    rel = (cells+table) % n
    a = 2
    increments = (np.arange(n) == a)-1/n
    f = np.r_[0., np.cumsum(increments[:-1])]
    ca = f[rel].ravel()
    B = (ca[:, None]*V+V*ca[None, :])/2
    G = (rel == a)-1/n
    color = np.tile(np.repeat([True, False], n), len(blocks))
    close(B*color[:, None], B*color[None, :])
    e, U = eigh(H)
    nu = 2-delta
    # A bounded filter and its first powers. The jump estimate is algebraic
    # and uses the exact off-diagonal norm at this size.
    cutoff = np.clip((2-2*delta-abs(e))/delta, 0, 1)
    filters = [(U*((e/nu)**j*cutoff)) @ U.conj().T for j in range(4)]
    for j in range(3):
        close(H @ filters[j], nu*filters[j+1])
    z = np.zeros(len(H), complex)
    z[2:5] = np.sqrt(0.5)*np.sin(np.arange(1, 4)*np.pi/4)
    step = np.exp(-1j*e*np.pi/(6*lam))
    loss = 0.
    maxerr = 0.
    for i in range(1, 9):
        z = U @ (step*(U.conj().T @ z))
        kept = color if i % 2 == 0 else ~color
        x = z*kept
        bad = norm(z-x)
        loss += bad**2
        for filt in filters:
            y = filt @ z
            w = filt @ x
            jump = abs(np.vdot(y, B @ y)-np.vdot(w, B @ w))
            offdiag = norm(filt[np.ix_(kept, ~kept)], 2)
            assert jump <= 2*bad**2 + 8*offdiag*bad+1e-12
            # Direct verification of the S2 identity at the pre-test vector.
            u = y.reshape(-1, d)
            hi = np.roll(u, -1, axis=0)
            lo = np.roll(u, 1, axis=0)
            Glo = np.roll(G, 1, axis=0)
            rhs = (2*(np.vdot(hi, G*hi)+np.vdot(lo, Glo*lo))
                   -np.vdot(G*hi+Glo*lo, hi+lo).real)
            lhs = np.vdot(y, 1j*(D @ (B @ y)-B @ (D @ y)))
            maxerr = max(maxerr, abs(lhs-rhs))
        z = x
        close(loss+norm(z)**2, 1.)
    close(maxerr, 0.)
    print("Four filters, eight successive inspections, finite S2 max residual %.3g" % maxerr)


if __name__ == "__main__":
    for args in ((4, 2, .11, 2), (5, 1, .2, 3), (6, 1, .14, 4)):
        window_test(*args)
    audit_test()
    print("extras.py passed")

