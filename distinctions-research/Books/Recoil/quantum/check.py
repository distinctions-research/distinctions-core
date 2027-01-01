"""Finite numerical checks for the quantum machine appendix.

Run with python check.py. Dependencies are NumPy and SciPy.
"""
import numpy as np
from numpy.linalg import eigvalsh, norm
from scipy.linalg import expm, block_diag

rng = np.random.default_rng(329470)
I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1., -1.]).astype(complex)
star = lambda a: a.conj().T


def close(a, b, tol=2e-11):
    assert np.max(np.abs(a-b)) <= tol, (a, b)


def ad(u, b):
    return u @ b @ star(u)


def entropy(rho):
    e = eigvalsh(rho)
    assert min(e) >= -1e-11
    close(sum(e), 1)
    pos = e[e > 1e-14]
    return -sum(pos*np.log(pos))


def purify(rho):
    e, v = np.linalg.eigh(rho)
    vec = (v * np.sqrt(np.maximum(e, 0))).T.reshape(-1)
    return np.outer(vec, vec.conj())


def channel(rank):
    a = rng.standard_normal((rank*2, 2)) + 1j*rng.standard_normal((rank*2, 2))
    q, _ = np.linalg.qr(a)
    return list(q.reshape(rank, 2, 2))


def apply(kraus, rho):
    return sum(ad(k if len(rho) == 2 else np.kron(I, k), rho) for k in kraus)


def trace_distance(a, b):
    return np.abs(eigvalsh(a-b)).sum()/2


def finite_budget(unitary):
    states = [I/2 if unitary else np.diag([0.78, 0.22]).astype(complex)]
    sequence = []
    for j in range(7):
        p = rng.uniform(.15, .85)
        b0, b1 = channel(1 if unitary else 2), channel(1 if unitary else 3)
        phi = [np.sqrt(p)*k for k in b0] + [np.sqrt(1-p)*k for k in b1]
        sequence.append((p, b0, b1, phi))
        states.append(apply(phi, states[-1]))
    dsum = chisum = 0.
    for j, (p, b0, b1, _) in enumerate(sequence):
        sig = states[j]
        def later(rho):
            for _, _, _, phi in sequence[j+1:]:
                rho = apply(phi, rho)
            return rho
        def pair(rho):
            return (later(apply(b0, rho)), later(apply(b1, rho)))
        a, b = pair(purify(sig))
        mean = p*a+(1-p)*b
        if j == 0:
            start_information = entropy(sig) + entropy(states[-1]) - entropy(mean)
        chi = entropy(mean) - p*entropy(a) - (1-p)*entropy(b)
        chisum += chi
        assert chi >= 2*p*(1-p)*trace_distance(a, b)**2-1e-11
        tau = (I+.8*Y)/2
        ev, vec = np.linalg.eigh(sig)
        root_inv = (vec / np.sqrt(ev)) @ star(vec)
        c = eigvalsh(root_inv @ tau @ root_inv)[-1]
        dsum += p*(1-p)*trace_distance(*pair(purify(tau)))**2/c
        full = purify(states[j+1])
        i_after = entropy(states[j+1])+entropy(states[-1])-entropy(later(full))
        i_before = entropy(sig)+entropy(states[-1])-entropy(mean)
        assert chi <= i_after-i_before+1e-10
        if unitary:
            close(chi, i_after-i_before)
    budget = 2*entropy(states[-1])-start_information
    assert 2*dsum <= chisum+1e-10 and chisum <= budget+1e-10
    if unitary:
        close(chisum, budget)
    print("§2", "unitary" if unitary else "nonstationary",
          "weighted trace bound, information, budget", np.round([2*dsum, chisum, budget], 7))


def qubit():
    T = 16
    errors = []
    for s in (0.25, 0.125, 0.0625, 0.03125):
        p, q = expm(-.5j*s*X), expm(-.5j*s*Y)
        u, v = p@q, q@p
        bases = [(X+Y)/np.sqrt(2), (X-Y)/np.sqrt(2), Z]
        m = np.array([[np.trace(a@(ad(u, b)+ad(v, b)))/4
                       for b in bases] for a in bases])
        c, t = np.cos(s), np.sin(s)
        r = c + t*t/2
        h = t*(1+c)/np.sqrt(2)
        target = np.array([[r, 0, 0], [0, c-t*t/2, h], [0, -h, c*c]])
        close(m, target)
        close(np.linalg.det(m[1:, 1:]), r)
        n = round(T/s**4)
        d = norm(np.linalg.matrix_power(m.real, n)[:, 2])
        errors.append(abs(d-np.exp(-T/16)))
        assert abs(d/r**(n/2)-1) < s**3
    assert max(np.diff(errors)) < 0 and errors[-1] < .0002
    print("§6 measured errors from exp(-1)", np.round(errors, 8))


def matrix_unit(d, a, b):
    z = np.zeros((d, d), dtype=complex)
    z[a, b] = 1
    return z


def gate_pair(edges, lam=.18, step=.22):
    m = 1+max(max(a, b) for a, b, _ in edges)
    hopping = sum(np.kron(matrix_unit(m, w, v), u) for v, w, u in edges)
    a = expm(lam*step*(hopping-star(hopping)))
    b = np.kron(np.diag(np.exp(1j*step*2.**np.arange(m))), I)
    return a, b


def kernel_size(a, b):
    # Test (6) directly. Stack commutators in the column-major convention.
    u, v = a@b, b@a
    w = v@star(u)
    d = len(w)
    one = np.eye(d)
    rows = []
    for _ in range(24):
        rows.append(np.kron(one, w)-np.kron(w.T, one))
        w = ad(u, w)
    ev = np.linalg.svd(np.vstack(rows), compute_uv=False)
    assert min(abs(np.log10(np.maximum(ev, 1e-16))+9)) > .8
    return int(np.sum(ev < 1e-9))


def five_stage(a, b):
    one = np.eye(len(a))
    jumps = []
    for i, j, gate in [(0, 1, b), (1, 2, a), (2, 0, one),
                       (0, 3, a), (3, 4, b), (4, 0, one)]:
        e = np.kron(matrix_unit(5, j, i), gate)
        jumps.extend([np.sqrt(3)*e, star(e)])
    return jumps


def dissipate(jumps, rho):
    return sum(ad(j, rho)-.5*(star(j)@j@rho+rho@star(j)@j) for j in jumps)


def graph():
    tree = [(0, 1, I), (1, 2, I), (2, 3, I)]
    one_loop = tree + [(2, 0, expm(.51j*Z))]
    two_loops = one_loop + [(3, 1, expm(.64j*X))]
    dims = [kernel_size(*gate_pair(e)) for e in [tree, one_loop, two_loops]]
    assert dims == [4, 2, 1]
    print("§7 retained algebra dimensions, tree and one and two loops", dims)
    controls = [I, expm(.5j*X), expm(.25j*Y), expm(-.3j*Z)]
    g = block_diag(*controls)
    graph0 = tree + [(2, 0, I), (3, 1, I)]
    gauged = [(v, w, controls[w]@star(controls[v])) for v, w, _ in graph0]
    a, b = gate_pair(graph0)
    c, d = gate_pair(gauged)
    close(c, ad(g, a))
    close(d, ad(g, b))
    assert kernel_size(c, d) == 4
    jj0, jj = five_stage(a, b), five_stage(c, d)
    big_g = np.kron(np.eye(5), g)
    for k, l in zip(jj0, jj):
        close(l, ad(big_g, k))
    rho = (I+.7*Z)/2
    stationary = ad(big_g, np.kron(np.eye(20)/20, rho))
    close(dissipate(jj, stationary), 0.)
    close(dissipate(jj, np.eye(40)/40), 0.)
    z1 = np.trace(Z@ad(controls[1], rho)).real
    close(z1, .7*np.cos(1))
    assert abs(z1-.7) > .3
    print("§§8–9 stationary lab Z at labels 0 and 1", .7, round(z1, 7))
    ks = []
    pi = np.array([.1, .2, .3, .4])
    for v, w, u in gauged:
        j = np.kron(matrix_unit(4, w, v), u)
        ks.extend([j/np.sqrt(pi[v]), star(j)/np.sqrt(pi[w])])
    close(dissipate(ks, ad(g, np.kron(np.diag(pi), rho))), 0.)
    print("§10 local jump invariant state checked")


def canonical_latch():
    """Compose the two shears explicitly and check the analytic identities."""
    import sympy as sp
    t, P, a, p, b, q, s, offset = sp.symbols("T P a p b q s offset", real=True)
    n = sp.exp(P)
    C = P**2/2+offset
    init = sp.Matrix([t, P, a, p, b, q])
    form = sp.diag(*([sp.Matrix([[0, 1], [-1, 0]])]*3))

    def write(z, h):
        return sp.Matrix([z[0]+h*z[3]*n.diff(P), P, z[2]+h*n, z[3], z[4], z[5]])

    def use(z):
        return sp.Matrix([z[0]+s*z[2]*C.diff(P), P, z[2], z[3]-s*C, z[4], z[5]])

    def release(z):
        return sp.Matrix([z[0], P, z[2]+z[4], z[5], z[2], z[3]-z[5]])

    middle = use(write(init, 1))
    early = write(release(middle), -1)
    late = release(write(middle, -1))
    for z in [early, late]:
        j = z.jacobian(init)
        assert (j*form*j.T-form).applyfunc(sp.simplify) == sp.zeros(6)
        assert z[5] == p-q-s*C
    gap = (late[0]-early[0]).expand()
    assert sp.expand(gap+n.diff(P)*late[5]) == 0
    assert gap.diff(p) == -n.diff(P)
    assert sp.expand(late[5]**2 - (p-q)**2 + 2*s*C*(p-q) - s**2*C**2) == 0
    mu, y, v = sp.symbols("mu y v")
    poly = sp.Poly((C.subs({P: mu+y, offset: -mu**2/2}))**2, y)
    moments = [1, 0, v, 0, 3*v**2]
    assert sum(poly.nth(i)*m for i, m in enumerate(moments)) == mu**2*v+3*v**2/4
    print("§11 canonical latch, calibrated excess and Gaussian moments checked")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions to run these checks.")
    finite_budget(False)
    finite_budget(True)
    qubit()
    graph()
    canonical_latch()
