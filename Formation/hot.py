"""Checks for What an active gas does to the vacancy. Python 3 and NumPy."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
from itertools import combinations
from math import comb, factorial, pi
import numpy as np

HOP, H = 0.7, 1.1


def check(actual, expected):
    np.testing.assert_allclose(actual, expected, atol=2e-10, rtol=2e-10)


class Sector:
    def __init__(self, d, q):
        self.basis = [sum(1 << j for j in occ) for occ in combinations(range(d), q)]
        self.idx = {b: i for i, b in enumerate(self.basis)}
        self.size = len(self.basis)
        self.cache = {}

    def skew(self, a, b):
        """Exterior lift of the real plane generator, with all Fermi signs."""
        if (a, b) not in self.cache:
            assert a < b
            out = np.zeros((self.size, self.size))
            for i, w in enumerate(self.basis):
                if (w >> b) & 1 and not (w >> a) & 1:
                    parity = (w & ((1 << b) - (2 << a))).bit_count() % 2
                    j = self.idx[w ^ (1 << a) ^ (1 << b)]
                    out[j, i] = 1 - 2 * parity
            self.cache[a, b] = out - out.T
        return self.cache[a, b]


def matter(N, sector, k):
    s, r = divmod(k, N - 1)
    out = np.zeros((sector.size, sector.size))
    for i in range(N):
        for j in [i, (i + 1) % N]:
            out += sector.skew(i, N + j)
        if i:
            out += sector.skew(i, N + (i + s + int(i+r >= N)) % N)
    return (1j * H) * out


def joint(N, sector):
    L, d = N * (N - 1), sector.size
    out = np.zeros((L*d, L*d), complex)
    for k in range(L):
        l = (k + 1) % L
        u, v = slice(k*d, (k+1)*d), slice(l*d, (l+1)*d)
        out[u, u] = matter(N, sector, k)
        out[u, v] = out[v, u] = HOP * np.eye(d)
    check(out, out.conj().T)
    return out


def kernel_checks():
    for N in (3, 4, 5):
        dims, stable = [], []
        for q in range(2*N + 1):
            sec = Sector(2*N, q)
            d = sec.size
            lap = [matter(N, sec, k) for k in range(N)]
            gram = np.zeros((d, d), complex)
            for i in range(N-1):
                delta = lap[i+1] - lap[i]
                gram += delta @ delta
            a = np.linalg.eigvalsh(gram)
            dims.append(int(np.sum(a < 1e-8)))
            b = np.linalg.eigvalsh(gram + lap[0] @ gram @ lap[0])
            stable.append(int(np.sum(b < 1e-8)))
            pq = 2*q*(2*N-q) / (2*N*(2*N-1))
            for n in range(1, N):
                tr = sum(np.linalg.norm(lap[i]-lap[j])**2
                         for i, j in combinations(range(n+1), 2))
                check(tr/(d*(n+1)**2*(n+2)), H**2*pq*n/(3*(n+1)))
        assert dims == [1, 2, 1] + [0]*(2*N-5) + [1, 2, 1]
        assert stable == [1] + [0]*(2*N-1) + [1]
        print("N", N, "lap kernel", dims, "stable", stable)


def probability_series(K, n, init):
    """Coefficients of P_n divided by (kappa*t)^(2n)/(n!)^2 through degree 4."""
    d = len(init)
    v = np.zeros((len(K), init.shape[1]), complex)
    v[:d] = init
    amp = []
    for m in range(n+5):
        block = v[n*d:(n+1)*d]
        if m < n:
            check(block, 0)
        else:
            amp.append(block * factorial(n) / ((-1j*HOP)**n))
        v = K @ v * (-1j / (m+1))
    return np.array([sum(np.vdot(amp[j], amp[r-j]) for j in range(r+1)).real
                     for r in range(5)])


def quadratic_variance(vectors):
    n = len(vectors)-1
    terms = [(i, j, vectors[j]*(0.5 if i == j else 1.0))
             for j in range(n+1) for i in range(j+1)]

    def moment(*indices):
        f = np.bincount(indices)
        u = factorial(n)/factorial(n+len(indices))
        for a in f:
            u *= factorial(int(a))
        return u

    avg = sum(v * moment(i,j) for i,j,v in terms)
    second = sum(np.vdot(v, w) * moment(i,j,k,l)
                 for i,j,v in terms for k,l,w in terms)
    return (second - np.vdot(avg, avg)).real


def series_checks():
    for N in (3, 4):
        sec = Sector(2*N, 1)
        K = joint(N, sec)
        Kfree = joint(N, Sector(2*N, 0))
        n = N-1
        free = probability_series(Kfree, n, np.ones((1,1)))
        mixed = np.eye(2*N) / np.sqrt(2*N)
        loss = free - probability_series(K, n, mixed)
        check(loss[:3], [0, 0, H*H*n/(3*N*(n+1))])
        lap = [matter(N, sec, k) for k in range(N)]
        for psi in (np.eye(2*N)[:, [0]],
                    np.r_[np.zeros(N), np.ones(N)/np.sqrt(N)][:,None]):
            loss = free - probability_series(K, n, psi)
            var = quadratic_variance([J @ lap[0] @ psi for J in lap])
            check(loss, [0, 0, 0, 0, var])
            assert var > 1e-6
            print("N", N, "normalized spectator quartic", round(var, 9))


def block_checks():
    for l in range(1, 5):
        eigen = []
        for q in range(2*l+2):
            sec = Sector(2*l+1, q)
            G = np.zeros((sec.size, sec.size))
            for i in range(l):
                x = sec.skew(i,l+i+1) - sec.skew(i,l+i)
                G += x.T @ x / 2
            eigen.extend(np.linalg.eigvalsh(G))
        eigen.sort()
        check(eigen[:4], 0)
        assert eigen[4] >= 1/(2*(1+2*pi)**2*l**4)
        print("block length", l, "gap", round(eigen[4], 9))
    for N in range(3, 21):
        for filling in range(1, N):
            # Equal occupations within each cell. An unequal pair of
            # white endpoints gives mismatch probability one half.
            p = np.mean([0.5 * ((i < filling) != ((i+1)%N < filling))
                         for i in range(N)])
            check(p, 1/N)


def typicality_check():
    N, q, t = 3, 3, 1.7
    K = joint(N, Sector(2*N, q))
    d = comb(2*N, q)
    val, vec = np.linalg.eigh(K)
    V = vec @ (np.exp(-1j*t*val)[:,None] * vec[:d,:].conj().T)
    M = [v.conj().T @ v for v in V.reshape(-1,d,d)]
    check(sum(M), np.eye(d))
    var = sum(((np.trace(E @ E) - np.trace(E)**2/d)/(d*(d+1))).real for E in M)
    assert 0 < var <= 1/(d+1)
    print("summed pure-state variance", round(var, 9), "bound", round(1/(d+1),9))



def two_period_checks():
    transitions = 0
    for N in range(3, 36):
        # One signed traversal of every assignment.
        L = N*(N-1)
        for k in range(-L//2,L//2):
            s, r = divmod(k, N-1)
            i = N-r-1
            old = (i+s+int(i+r >= N)) % N
            sn, rn = divmod(k+1, N-1)
            new = (i+sn+int(i+rn >= N)) % N
            assert (k+i) % (N-1) == 0
            assert (k+old) % N == N-1 and (k+new) % N == 0
            transitions += 1
    print("two-period transitions", transitions)


if __name__ == "__main__":
    kernel_checks()
    series_checks()
    block_checks()
    typicality_check()
    two_period_checks()
    print("active gas checks passed")
