"""Expanded stationary solve and order tests for Mechanical.md. Run python switch.py."""

from collections import defaultdict
from itertools import product
from math import cosh, exp, log, sinh, tanh, atanh

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve

PM = (-1, 1)
beta = 1.3
d, j, br, b = map(log, (2, 5/4, 3, 5/2))
J = j / beta
lam0, lam1, kappa, R, M = .7, .45, .85, 9, 32
near = lambda x, y: np.testing.assert_allclose(x, y, atol=2e-10, rtol=1e-9)


def counts(a, rho, c):
    """Exact small integer numbers of physical paths."""
    out = {}
    for h, sig in product(PM, repeat=2):
        n = M * (1 + a*c*h) * (1 + rho*h*sig) / 4
        assert n >= 0 and n == int(n)
        out[h, sig] = int(n)
    assert sum(out.values()) == M
    return out


def charge(g):
    return (1 - g) / 2


def error_signs(w):
    g, z, r0, r1 = w
    return (g*r0, g*z*r1)


def solve(a, rho, e, coherent):
    """Generate the full connected graph of one sector, with distinct paths."""
    t = beta * e / 2
    f = (lambda sig: -1) if coherent else (lambda sig: sig)
    W = [w for w in product(PM, repeat=4) if not coherent or w[0]*w[1] == 1]
    ix = {w: i for i, w in enumerate(W)}
    nw = len(W)
    energies = [-J * sum(error_signs(w)) + e*charge(w[0]) for w in W]
    geoms = [w[0] for w in W]
    events = []
    signature = defaultdict(float)

    def connect(i, l, forward, reverse, work, kind):
        if forward == reverse == 0:
            return
        assert forward > 0 and reverse > 0
        near(log(forward/reverse), beta*(work+energies[i]-energies[l]))
        events.append((i, l, forward, work, kind))
        events.append((l, i, reverse, -work, kind))

    for i, w in enumerate(W):
        g, z, r0, r1 = w
        for s, lam in enumerate((lam0, lam1*charge(g))):
            x = error_signs(w)[s]
            if x == -1:
                continue
            target = list(w)
            target[2+s] *= -1
            l = ix[tuple(target)]
            mu = lam * sinh(d-j) / sinh(br-d+j)
            connect(i, l, lam*exp(-j), lam*exp(j), 0., 'P'+str(s))
            connect(i, l, mu*exp(-(j+br)), mu*exp(j+br), -2*br/beta, 'R'+str(s))

    for i, w in enumerate(W):
        g, z, r0, r1 = w
        if g != 1:
            continue
        for c in PM:
            for (h, sig), count in counts(a, rho, c).items():
                v = (-g, f(sig)*z, r0, f(sig)*r1)
                assert np.array_equal(error_signs(v), -np.array(error_signs(w)))
                for _ in range(count):
                    m = len(energies)
                    energies.append(log(M*R*cosh(b)/kappa)/beta+e*charge(h))
                    geoms.append(h)
                    for source, dest in ((w, v), (v, w)):
                        G = source[0]
                        S = sum(error_signs(source))
                        rate = kappa/(M*cosh(b)) * exp(-d*S-c*G*b+t*(h-G))
                        work = -((d-j)*S+c*G*b)/beta
                        connect(ix[source], m, rate, R, work, 'G')
                        # Endpoint, chemical mark, energies, work and exits
                        # define the observable excursion when h,sig are hidden.
                        key = (source, dest, c, energies[m], work, R)
                        signature[key] += rate

    size = len(energies)
    assert size == nw*(M+1)
    rows, cols, vals = [], [], []
    for i, l, rate, _, _ in events:
        rows.extend((i, i))
        cols.extend((i, l))
        vals.extend((-rate, rate))
    Q = coo_matrix((vals, (rows, cols)), shape=(size, size)).tocsr()
    near(np.asarray(Q.sum(axis=1)).ravel(), np.zeros(size))
    system = Q.T.tolil()
    system[-1, :] = np.ones(size)
    rhs = np.zeros(size)
    rhs[-1] = 1.
    pi = spsolve(system.tocsc(), rhs)
    assert np.min(pi) > 0
    near(pi @ Q, np.zeros(size))
    near(np.sum(pi), 1.)

    mass = np.sum(pi[:nw])
    xlaw = defaultdict(float)
    for w, weight in zip(W, pi[:nw]/mass):
        xlaw[w[0], *error_signs(w)] += weight
    u = a*tanh(b)
    H = t + atanh(u*tanh(t))
    attempts = 0.
    for (g, x0, x1), prob in xlaw.items():
        near(prob, exp(g*H+d*(x0+x1))/(2*cosh(H)*(2*cosh(d))**2))
        k = kappa*exp(-d*(x0+x1)-t*g)*(cosh(t)-u*g*sinh(t))
        attempts += 2*k*prob
    near(mass, 1/(1+attempts/(2*R)))
    well_mean = (pi[:nw] @ geoms[:nw]) / mass
    full_mean = pi @ geoms
    mid_mean = (1-u*u)*tanh(t)/(1-u*u*tanh(t)**2)
    near(well_mean, tanh(H))
    near(full_mean, mass*tanh(H)+(1-mass)*mid_mean)

    power, marked = defaultdict(float), defaultdict(float)
    geometry_attempts, mark_ch = 0., 0.
    for i, l, rate, work, kind in events:
        flux = pi[i]*rate/mass
        power[kind] += flux*work
        if kind == 'P0':
            marked[geoms[i]] += flux
        if kind == 'G' and i < nw:
            geometry_attempts += flux
            # Recover c from measured entry work, independently of path labels.
            c = -(beta*work+(d-j)*sum(error_signs(W[i])))/(geoms[i]*b)
            mark_ch += c*geoms[l]*flux
    near(geometry_attempts, attempts)
    near((marked[1]-marked[-1])/sum(marked.values()), well_mean)
    near(sum(marked.values()), lam0*cosh(d-j)/cosh(d))
    prefactor = 2*br*sinh(d-j)/(beta*cosh(d))
    near(power['R0'], prefactor*lam0)
    near(power['R1'], prefactor*lam1*(1-well_mean)/2)
    if e == 0:
        if coherent:
            frequency_check(Q, pi, geoms, nw, events, a)
        near(mark_ch/attempts, a)
        near(power['G'], 2*b*kappa*tanh(b)/(beta*cosh(d)**2))
    return np.array([well_mean, full_mean]), signature


def check_contrasts(a, rho, n, coherent):
    """Enumerate successful tracks. Retain the whole sequence of chemical marks."""
    # Each input is a point mass on its z sign. Rates at zero charge make c
    # independent of the recorder path conditional on the current g.
    laws = {((), z): np.array([float(z == 1), float(z == -1)]) for z in PM}
    g = 1
    for k in range(1, n+1):
        new = defaultdict(lambda: np.zeros(2))
        for (transcript, z), masses in laws.items():
            for c in PM:
                for (h, sig), count in counts(a, rho, c).items():
                    p = exp(-c*g*b)*count/(2*cosh(b)*M)
                    z1 = -z if coherent else sig*z
                    new[transcript+(c,), z1] += p*masses
        laws = new
        g = -g
        near(sum(laws.values()), np.ones(2))
        tv = sum(abs(pair[0]-pair[1]) for pair in laws.values())/2
        near(tv, 1. if coherent else abs(rho*a)**k)



def frequency_check(Q, pi, geoms, nw, events, a):
    """Independent checks of Proposition 3 by exact lumping and linearization."""
    g = np.asarray(geoms)
    bvec = np.zeros(len(pi))
    # Derivative of row-law drift with respect to incremental charge at zero.
    for i, l, rate, _, _ in events:
        if i < nw <= l:
            dflux = beta*(g[l]-g[i])*pi[i]*rate/2
            bvec[i] -= dflux
            bvec[l] += dflux

    def lump(keep_sign):
        # Keep every well. Identify paths having the same endpoints,
        # and optionally the same intermediate link sign.
        groups = {}
        labels = list(range(nw))
        for l in range(nw, len(pi)):
            row = Q.getrow(l)
            key = (tuple(row.indices[row.indices < nw]), g[l] if keep_sign else 0)
            labels.append(groups.setdefault(key, nw+len(groups)))
        P = np.eye(nw+len(groups))[labels]
        reps = P.argmax(axis=0)
        small = (Q@P)[reps]
        near(Q@P, P@small)
        return small, pi@P, bvec@P, g[reps]

    collapsed, weights, _, Y = lump(False)
    Y[nw:] = 0
    sqrtpi = np.sqrt(weights)
    sym = sqrtpi[:, None]*collapsed/sqrtpi[None, :]
    near(sym, sym.T)
    rates, U = np.linalg.eigh(-sym)
    squares = ((sqrtpi*Y)@U)**2
    near(squares[0], 0.)
    A0 = kappa/cosh(d)**2
    ratio = A0/R
    Bs = 2*A0/(1+ratio)
    near(squares@rates, Bs)
    near(np.sum(squares), 1/(1+ratio))

    raw, w, bsmall, output = lump(True)
    near(w@raw, np.zeros(len(w)))
    near(w@output, 0.)
    # Tangent coordinates are the first n−1 probabilities.
    matrix = raw[:-1,:-1].T-raw[-1,:-1,None]
    obs = output[:-1]-output[-1]
    n = len(obs)
    u = a*tanh(b)
    for s in (0., 1., 1j, .3+1.8j, 7j):
        direct = obs @ np.linalg.solve(s*np.eye(n)-matrix, bsmall[:-1])
        well = beta*(1+u)*np.sum(squares[1:]*rates[1:]/(s+rates[1:]))/2
        chi = (1+u*s/(s+2*R))*well + beta*(1-u*u)*Bs/(2*(s+2*R))
        near(direct, chi)
    for mass in (.03, 1., 30.):
        Jac = np.zeros((n+2,n+2))
        Jac[:n,:n] = matrix
        Jac[:n,n] = bsmall[:-1]
        Jac[n,n+1] = 1.
        Jac[n+1,:n] = obs/(2*mass)
        Jac[n+1,n] = -beta/(4*mass)
        eig = np.linalg.eigvals(Jac)
        if u < 0:
            assert eig.real.max() < -1.e-9, eig.real.max()
        if u > 0:
            assert np.any((eig.real>1.e-9)&(np.abs(eig.imag)<1.e-9)), eig


def main():
    q = kappa/(R*cosh(d)**2)
    eps = 1e-4
    signature0 = None
    print('a         well slope     full slope     (each checked at three link rigidities)')
    for a in (-.75, 0., .75):
        u = a*tanh(b)
        for rho in (0., .5, 1.):
            for coherent in (True, False):
                check_contrasts(a, rho, 8, coherent)
            solve(a, rho, 0., False)
            solve(a, rho, .61, False)
            _, signature = solve(a, rho, 0., True)
            if signature0 is None:
                signature0 = signature
            assert signature0.keys() == signature.keys()
            near(list(signature0.values()), [signature[k] for k in signature0])
            solve(a, rho, .61, True)
            delta = (solve(a, rho, eps, True)[0]-solve(a, rho, -eps, True)[0])/(2*eps)
            predicted = beta/2*np.array([1+u, (1+u+q*(1-u*u))/(1+q)])
            np.testing.assert_allclose(delta, predicted, atol=2e-8, rtol=1e-8)
        print(f'{a:+.2f}     {delta[0]:.8f}     {delta[1]:.8f}')
    print('PASS. 54 full solves. Local heat law, occupancy, power, marks, unloaded')
    print('excursions, order tests through eight returns, susceptibility, lag and spring stability agree.')


if __name__ == '__main__':
    main()
