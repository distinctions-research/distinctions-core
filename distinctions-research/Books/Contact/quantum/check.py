"""Finite numerical checks for the single-machine no-work appendix."""
import numpy as np
from numpy.linalg import eigh, norm
from scipy.linalg import expm, null_space, schur
from scipy.integrate import quad_vec

rng = np.random.default_rng(290104)
I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.diag([1., -1.]).astype(complex)
tr = np.trace
star = lambda a: a.conj().T
comm = lambda a, b: a @ b - b @ a
ad = lambda u, a: u @ a @ star(u)
expect = lambda a, rho: tr(a@rho).real


def same(a, b, tol=2.e-10):
    assert np.max(np.abs(a-b)) < tol, (a, b)


def hermitian(d):
    a = rng.standard_normal((d, d))+1j*rng.standard_normal((d, d))
    return (a+star(a))/2


def invisible_energy():
    checks = 0
    for dim in [2, 3, 5]:
        for step in [.04, .13, .62, 1.3]:
            g, c = hermitian(dim), hermitian(dim)
            u, v = expm(-1j*step*(g+c)), expm(-1j*step*(g-c))
            w = star(u)@v
            delta = g-(ad(star(u), g)+ad(star(v), g))/2
            cp = ad(star(u), c)
            same(delta, (cp-ad(star(w), cp))/2)
            same(tr(g@delta), (norm(comm(g, u))**2+norm(comm(g, v))**2)/4)
            _, basis = schur(w, output='complex')
            same(np.diag(ad(star(basis), delta)), 0.)
            _, states = eigh(delta)
            psi = states[:, -1]
            rho = np.outer(psi, psi.conj())
            pinched = ad(basis, np.diag(np.diag(ad(star(basis), rho))))
            same(tr(w@rho), tr(w@pinched))
            same(tr(delta@pinched), 0.)
            assert expect(delta, rho) > 1.e-7
            if max(np.ptp(eigh(g+t*c)[0]) for t in (-1, 1))*step <= np.pi:
                assert 2*(step/np.pi)**2 * norm(comm(g, c))**2 <= expect(delta, g)
            checks += 1
    same(expm(-1j*np.pi/np.sqrt(2)*(X+Z)), -I)
    print("§§2–4 complementary witness and loss identity checked on", checks, "channels")


def timer_instrument():
    # Controller labels (j,0), (j,1) correspond to flag 0, (j,2) to flag 1.
    a2 = np.array([1/3, 1/3, 1/6])
    c2 = a2[::-1]
    k = .5+1j/3
    t = k/np.sqrt(a2*c2).sum()
    a, b, c = np.zeros((3, 9), dtype=complex)
    a[::3] = np.sqrt(a2)
    c[::3], c[1::3] = t.conjugate()*np.sqrt(c2), np.sqrt(1-abs(t)**2)*np.sqrt(c2)
    b[5] = np.sqrt(1/6)
    same(np.vdot(c, a), k)
    ladder = np.arange(9)//3
    energy = np.r_[ladder, ladder+1]
    controller = np.zeros(9, complex)
    controller[::3] = 1/np.sqrt(3)
    init = np.kron(I, controller[:, None])
    desired = np.block([[a[:, None], b[:, None]], [b[:, None], c[:, None]]])
    unitary = np.zeros((18, 18), complex)
    for level in range(4):
        ids = np.where(energy == level)[0]
        p, q = init[ids], desired[ids]
        same(star(p)@p, star(q)@q)
        cols = np.where(np.linalg.norm(p, axis=0) > 1e-8)[0]
        def complete(x):
            y = np.sqrt(3)*x[:, cols]
            return np.column_stack([y, null_space(star(y))])
        unitary[np.ix_(ids, ids)] = complete(q) @ star(complete(p))
    same(star(unitary)@unitary, np.eye(18))
    same(comm(unitary, np.diag(energy)), 0.)
    same(unitary@init, desired)
    v = (unitary@init).reshape(2, 9, 2)
    for ij in range(4):
        a0 = np.eye(4, dtype=complex)[ij].reshape(2, 2)
        def integrand(t):
            s = np.sin(t/np.sqrt(2))/np.sqrt(2)
            k0 = np.cos(t/np.sqrt(2))*I+1j*s*Z
            return np.exp(-t)*np.stack([ad(k0, a0), ad(-1j*s*X, a0)])
        avg, err = quad_vec(integrand, 0., np.inf, epsabs=1.e-12, epsrel=1.e-12)
        assert err < 1.e-10
        got = np.zeros_like(avg)
        for j in range(9):
            got[int(j%3 == 2)] += ad(v[:, j, :], a0)
        same(got, avg)
    print("§5 energy-conserving 18-dimensional unitary reproduces both averaged flags")



def log_density(a):
    ev, u = eigh(a)
    assert min(ev) > 0
    return ad(u, np.diag(np.log(ev)))


def generator(ham, rates, damper=0., gamma=None):
    d = len(ham[0])
    eye = np.eye(d)
    blocks = []
    for j, h in enumerate(ham):
        row = [rates[i, j]*np.eye(d*d, dtype=complex) for i in range(3)]
        row[j] -= 1j*(np.kron(h, eye)-np.kron(eye, h.T)) + sum(rates[j])*np.eye(d*d)
        if j == 0 and damper:
            row[0] += damper*(np.outer(gamma.ravel(), eye.ravel())-np.eye(d*d))
        blocks.append(row)
    return np.block(blocks)


def thermal():
    beta = .86
    damping = .73
    b = Z
    gamma = expm(-beta*b)
    gamma /= tr(gamma)
    rates = np.array([[0., .47, .57], [.69, 0., 0.], [.65, 0., 0.]])
    for d in [.3*Z, X]:
        hs = [b, b+d, b-d]
        l = generator(hs, rates, damping, gamma)
        ss = null_space(l)
        assert ss.shape == (12, 1)
        blocks = ss[:, 0].reshape(3, 2, 2)
        blocks /= tr(sum(blocks))
        probs = np.array([tr(z).real for z in blocks])
        sig = [x/p for x, p in zip(blocks, probs)]
        power = mixing = 0.
        for i, j in zip(*np.where(rates > 0)):
            flux = probs[i]*rates[i, j]
            power += flux*expect(hs[j]-hs[i], sig[i])
            mixing += flux*expect(log_density(sig[i])-log_density(sig[j]), sig[i])
        idle_dr = -1j*comm(b, sig[0]) + damping*(gamma-sig[0])
        heat = probs[0]*expect(b, idle_dr)
        idle = -probs[0]*expect(log_density(sig[0])-log_density(gamma), idle_dr)
        same(power+heat, 0.)
        same(beta*power, mixing+idle)
        # On trace-zero matrices the reset generator's inverse is bounded
        # by integrating its exponentially damped unitary motion.
        k_inv_bound = 1/damping
        m = min(probs[1:]*rates[1:, 0])
        bound = min(rates[i, 0]+np.ptp(eigh(hs[i])[0])*(1+k_inv_bound*sum(rates[0]))
                    for i in (1, 2))
        gap = m*norm(comm(d, gamma), ord='nuc')**2/(2*bound**2)
        assert beta*power >= gap-1e-10
        if norm(comm(d, b)) < 1.e-8:
            same(power, 0.)
        else:
            assert power > .001
        print("§6 beta times power, entropy production, lower bound",
              np.round([beta*power, mixing+idle, gap], 7))


def isolated():
    # Level 2 is a spectator. Levels 0 and 1 see a transverse contact.
    b = np.diag([1., -1., 3.])
    d = np.zeros((3, 3), dtype=complex)
    d[:2, :2] = X
    rates = np.array([[0., 1., 1.], [1., 0., 0.], [1., 0., 0.]])
    l = generator([b, b+d, b-d], rates)
    step = expm(210.*l)
    for pop in [[1., 0., 0.], [0., 1., 0.], [.7, .1, .2]]:
        initial = np.zeros((3, 3, 3))
        initial[0] = np.diag(pop)
        got = (step@initial.ravel()).reshape(3, 3, 3)
        target = np.diag([(1-pop[2])/2]*2+[pop[2]])/3
        same(got, target, 1.e-8)
    beta = .73
    joint = np.kron(I, Z)+np.kron(X, X)
    state = expm(-beta*joint)
    state /= tr(state)
    live = np.trace(state.reshape(2, 2, 2, 2), axis1=0, axis2=2)
    bias = np.tanh(beta*np.sqrt(2))/np.sqrt(2)
    same(live, (I-bias*Z)/2)
    same(expect(np.kron(X, X), state), -bias)
    print("§§7–8 lost energy contrast, protected spectator and global Gibbs state checked")



def pointer():
    # Compare live marginals for the permanent pointer and the telegraph,
    # including a pair of states retaining contrast only in joint parity.
    kappa = 1.4
    h = np.kron(I, Z)+np.kron(X, X)
    detector = np.kron(Z, I)
    four = np.eye(4)
    generator_p = (-1j*(np.kron(h, four)-np.kron(four, h.T))
                   + kappa/2*(np.kron(detector, detector.T)-np.eye(16)))
    a = [-1j*(np.kron(s, I)-np.kron(I, s.T)) for s in [Z+X, Z-X]]
    loss = kappa/2*four
    generator_t = np.block([[a[0]-loss, loss], [loss, a[1]-loss]])
    parity = np.kron(Z, Z)
    for time in [.13, .83, 2.7, 140.]:
        for s in (-1, 1):
            live = (I+s*Z)/2
            rho = np.kron((I+Z)/2, live)
            out_p = (expm(time*generator_p)@rho.ravel()).reshape(4, 4)
            out_t = (expm(time*generator_t)@np.stack([live/2]*2).ravel()).reshape(2, 2, 2)
            reduced = np.trace(out_p.reshape(2, 2, 2, 2), axis1=0, axis2=2)
            same(sum(out_t), reduced)
            same(expect(parity, out_p), s)
            if time > 100:
                same(reduced, I/2, 1.e-7)
    # The minimum squared commutator for B=Z,D=X is 4 on traceless matrices.
    resolvent = sum(kappa*np.linalg.inv(kappa*four-li) for li in a)/2
    v = null_space(I.reshape(1, 4))
    assert norm(resolvent@v, 2)**2 <= 1-4/(kappa**2+8)+1.e-12
    print("§7 permanent pointer, telegraph, parity and resolvent bound checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the checks.")
    invisible_energy()
    timer_instrument()
    thermal()
    isolated()

    pointer()
