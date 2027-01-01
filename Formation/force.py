"""Finite-cycle checks of the trace argument. Python 3.10+, NumPy and SciPy."""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
from itertools import combinations
from math import prod, sqrt, pi
import numpy as np
from scipy import sparse as sp


def check(x, y, tol=2e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def le(x, y):
    assert x <= y + 2e-9 * (1 + abs(y)), (x, y)


def pairing(r):
    return prod(range(1, 2*r, 2))


def generate(N):
    """Generate the physical table orbit by moving the predecessor."""
    claim = [None] + list(range(1, N))
    hole = 0
    out, event = [], []
    while True:
        out.append(tuple(claim))
        old = (hole - 1) % N
        i = claim.index(old)
        event.append(i)
        assert (len(out)-1+i) % (N-1) == 0
        claim[i], hole = hole, old
        if tuple(claim) == out[0]:
            break
        assert len(out) < N*(N-1)
    assert len(set(out)) == N*(N-1)
    return out, event


def paired_words(N, m, r):
    """Brute count of trace paths surviving the black sign test."""
    _, edits = generate(N)
    L = len(edits)
    def extend(k, s, parity):
        if parity.bit_count() > 2*r - s:
            return 0, 0
        if s == 2*r:
            return 1, int(k == 0)
        total, closed = 0, 0
        for j in range(1, m+1):
            if s % 2:
                target, event = k+2*j-1, k+j-1
            else:
                target, event = k+1-2*j, k-j
            a,b = extend(target % L, s+1, parity ^ (1 << edits[event % L]))
            total, closed = total+a, closed+b
        return total, closed
    even, closed = extend(0, 0, 0)
    # Another starting k merely rotates the black names and translates the path.
    bound = pairing(r) * m**r
    assert closed <= even <= bound
    return even, closed, bound


def exterior(N, q, tables, lam):
    """Independent exterior lift by moving occupied labels."""
    basis = list(combinations(range(2*N), q))
    index = {b:i for i,b in enumerate(basis)}
    d = len(basis)
    def edge(i,j):
        j += N
        rows, cols, vals = [], [], []
        for n, occ in enumerate(basis):
            if j in occ and i not in occ:
                new = tuple(sorted((set(occ) - {j}) | {i}))
                rows.append(index[new])
                cols.append(n)
                vals.append((-1)**sum(i < k < j for k in occ))
        temp = sp.csr_matrix((vals, (rows,cols)), shape=(d,d))
        return 1j*lam*(temp - temp.T)
    links = [[edge(i,j) for j in range(N)] for i in range(N)]
    permanent = sum(links[i][i]+links[i][(i+1)%N] for i in range(N))
    local = [permanent + sum(links[i][table[i]] for i in range(1,N))
             for table in tables]
    L = len(local)
    shift = sp.csr_matrix((np.ones(L), ((np.arange(L)+1)%L, np.arange(L))),
                          shape=(L,L))
    return d, sp.kron(shift, sp.eye(d), format='csr'), sp.block_diag(local, format='csr')


def comm(A, B):
    return A @ B - B @ A


def tau_moment(C, r):
    G = C.conj().T @ C
    P = G.copy()
    for _ in range(r-1):
        P = P @ G
    z = np.mean(P.diagonal())
    le(abs(z.imag), 1e-11)
    return max(z.real, 0.)**(1/(2*r))


def identity_checks(N, q, m, lam):
    tables, _ = generate(N)
    d,S,W = exterior(N,q,tables,lam)
    D = S + S.T
    H = D + W
    Z, Y = W, comm(W,S)
    B = 0*W
    remainder = 0*W
    for j in range(m):
        B += (1-j/m)*Z
        Z = S.T @ Z @ S.T
        Y = S.T @ Y @ S.T
        remainder += Y/m
    diff = comm(H,S+B) - remainder - comm(W,B)
    check(sp.linalg.norm(diff), 0.)
    delta = comm(W,S)
    bound_step = sqrt(2)*lam
    for r in (1,2,3,4):
        wbound = 3*lam*sqrt(N)*pairing(r)**(1/(2*r))
        ratio = tau_moment(remainder,r)/(bound_step*pairing(r)**(1/(2*r))/sqrt(m))
        le(ratio, 1.)
        le(tau_moment(delta,r), bound_step)
        le(tau_moment(W,r), wbound)
        le(tau_moment(B,r), (m+1)/2 * wbound)
        c = tau_moment(comm(W,B),r)
        le(c, 2*bound_step*wbound*sum(j*(1-j/m) for j in range(m)))
        # Stronger variant using Holder with 2p on both factors.
        le(c, 2*sqrt(2)*3*lam**2*sqrt(N)*pairing(2*r)**(1/(2*r))
             * sum(sqrt(j)*(1-j/m) for j in range(m)))
    return d,S,W,H,B,remainder,ratio


def evolution_check(N,q,m,lam,t,frequency):
    d,S,W,H,B,F,_ = identity_checks(N,q,m,lam)
    L = N*(N-1)
    vals, vec = np.linalg.eigh(H.toarray())
    U = (vec*np.exp(-1j*t*vals)) @ vec.conj().T
    err_s = U.conj().T @ (S @ U) - S.toarray()
    a = 2*pi*frequency/L
    z = np.repeat(np.exp(1j*a*np.arange(L)),d)
    V = (1j*(S.T-S)).toarray()
    speeds, modes = np.linalg.eigh(V)
    approx = z[:,None]*((modes*np.exp(1j*a*t*speeds)) @ modes.conj().T)
    exact = U.conj().T @ (z[:,None]*U)
    err_phase = exact - approx
    ideal = np.exp(2j*a*t*np.sin(2*pi*np.arange(L)/L)).mean()
    check(np.diag(approx)[:d], ideal)
    word_error = np.abs(np.diag(exact)[:d]-ideal).mean()
    # Also evaluate with an explicit sum over output probabilities.
    prob = (abs(U[:,:d])**2).reshape(L,d,d).sum(axis=(1,2))/d
    check(prob.sum(), 1.)
    check(np.dot(z[::d],prob), np.diag(exact)[:d].mean())
    for r in (1,2,4):
        p = 2*r
        shift_bound = 2*tau_moment(B,r) + t*(tau_moment(F,r)+tau_moment(comm(W,B),r))
        le(tau_moment(err_s,r), shift_bound)
        err_p = tau_moment(err_phase,r)
        le(err_p, t*(2*abs(a)*shift_bound+a**2))
        le(word_error, L**(1/p)*err_p)
    return float(word_error)


if __name__ == "__main__":
    for N,m,r in [(4,2,3),(6,4,3),(7,5,4),(8,6,3)]:
        print("paths (N,m,r)", (N,m,r), "even, closed, pairing bound", paired_words(N,m,r))
    ntests = 0
    for N in (3,4,5):
        qs = list(range(2*N+1)) if N <= 4 else [1,2,8,9]
        for q in qs:
            for m in range(1,N-1):
                identity_checks(N,q,m,.37)
                ntests += 1
    print("identity and moment cases", ntests)
    for setup in [(3,3,1,.05,1.1,1),(4,2,2,.1,2.5,-1),(4,1,2,.04,1.,1)]:
        print("orbit and sector", setup[:2], "mean absolute word phase error",
              round(evolution_check(*setup),10))
    powers = [-96+18+50,104-96-9,104-192+36+50]
    assert powers == [-28,-1,-2]
    print("D1 exponents ignoring log factors", [x/100 for x in powers])
    print("finite force and transport checks passed")
