"""Finite exact checks for Field_audit.md. Run with Python 3 and SymPy."""
from itertools import product, permutations
import sympy as s


def canonical(q, p, qout, pout):
    """Check pullback of the canonical 2-form by a symbolic transformation."""
    n = len(q)
    assert len(p) == len(qout) == len(pout) == n
    J = s.zeros(2 * n)
    J[:n, n:] = s.eye(n)
    J[n:, :n] = -s.eye(n)
    derivative = s.Matrix([*qout, *pout]).jacobian([*q, *p])
    assert (derivative.T * J * derivative - J).applyfunc(s.expand) == s.zeros(2 * n)


def latch():
    a0, a1, a2, a3 = s.symbols("a0:4")
    l0, l1, l2, l3 = s.symbols("l0:4")
    w, pw = s.symbols("w1:4"), s.symbols("p1:4")
    a, l = (a1, a2, a3), (l1, l2, l3)
    dot = sum(u * v for u, v in zip(w, l))
    qout = [a0, *(a[i] - w[i] * a0 for i in range(3)), *w]
    pout = [l0 + dot, *l, *(pw[i] + a0 * l[i] for i in range(3))]
    canonical([a0, *a, *w], [l0, *l, *pw], qout, pout)
    # Release the primed lapse momentum and invert the shear.
    pout[0] = 0
    assert pout[0] - dot == -dot
    assert all(pout[4 + i] - a0 * pout[1 + i] == pw[i] for i in range(3))
    B, m = s.symbols("B m")
    canonical([a0, B], [l0, m], [a0 + B, a0], [m, l0 - m])
    print("Latch shear, conjugate back-action and release are symplectic with their sinks.")


def sensitivity():
    # Non-orthogonal rod chart and tilted clock.
    R = s.Matrix([[2, 1, 0], [1, -2, 1], [0, 2, 1]])
    r0 = s.Matrix([[2, -3, 4]])
    t = r0 * R.inv()
    e = s.Matrix(s.symbols("e0:4"))
    mu, eta = s.symbols("mu eta", positive=True)
    G = s.diag(*s.symbols("G0:4", positive=True))
    vel = e[0] - (t * e[1:, :])[0]
    M = e.row_join(r0.col_join(R))
    c = s.Matrix([eta / vel]).col_join(-eta / vel * R.inv() * e[1:, :])
    assert (M * c - s.Matrix([eta, 0, 0, 0])).applyfunc(s.cancel) == s.zeros(4, 1)
    Dc = c.jacobian(e) * G / mu
    assert (M * Dc + c[0] * G / mu).applyfunc(s.cancel) == s.zeros(4)
    coeff = s.Matrix([[1]]).row_join(-t)
    kappa = eta * (coeff * G * coeff.T)[0] / vel**2
    assert s.cancel((coeff * Dc[0, :].T)[0] + kappa / mu) == 0
    H, D = s.Symbol("H"), s.Matrix(s.symbols("D0:3"))
    d0 = -kappa * H / mu
    d = -kappa / mu * (s.ones(3, 1) * H + R.inv().T * D)
    recovered = -(R.T * (d - s.ones(3, 1) * d0)) / kappa
    assert (recovered - D / mu).applyfunc(s.cancel) == s.zeros(3, 1)
    print("Clock rate matrix, full feedback derivative, relational slope and charge inverse verified.")


def command_jets():
    x = s.Matrix(s.symbols("x0:3"))
    R = s.Matrix([[3, -2, 1], [1, 2, -2], [2, -1, 1]])
    assert R.det()
    y = R * x + s.Matrix([1, 3, -4])
    zero = {v: 0 for v in x}
    polys = [*y, *(y[i] * y[j] for i in range(3) for j in range(i, 3))]
    lapse_sq = 2 + x[0] - 3 * x[1] + x[2]**2
    jets = []
    for p in polys:
        covector = lapse_sq * s.Matrix([p]).jacobian(x).T
        S = covector.jacobian(x)
        S = (S + S.T) / 2
        jets.append(s.Matrix([*covector, *(S[i, j] for i in range(3)
                                            for j in range(i, 3))]).subs(zero))
    assert s.Matrix.hstack(*jets).rank() == 9
    eta = s.prod(1 + x[i]**2 for i in range(3))
    log_grad = s.Matrix([s.log(eta)]).jacobian(x)
    offsets = [s.zeros(3, 1), *(s.eye(3)[:, i] for i in range(3))]
    rows = [s.Matrix([[1]]).row_join(log_grad.subs(dict(zip(x, u)))) for u in offsets]
    assert s.Matrix.vstack(*rows).rank() == 4
    print("Finite command catalog spans nine jets. Four offsets span the affine log-gradient space.")


def current():
    # f(phi) R^(4) and a free scalar in the canonical convention of Section 5.
    # Check generic independent spatial jets of f, f', f'', Z and v by the chain rule.
    f, df, ddf, v = s.symbols("f df ddf v")
    q = s.Matrix(s.symbols("q0:3"))
    dv = s.Matrix(s.symbols("dv0:3"))
    I = s.eye(3)

    def sym(prefix):
        a, b, c, d, e, g = s.symbols(prefix + "0:6")
        return s.Matrix([[a, b, c], [b, d, e], [c, e, g]])

    Z = sym("Z")
    dZ = [sym(f"w{i}_") for i in range(3)]
    B, A, K = 2*f*I, 2*df*I, 2*Z
    dB = [2*df*q[i]*I for i in range(3)]
    dA = [2*ddf*q[i]*I for i in range(3)]
    dK = [2*d for d in dZ]
    Cq = (4*ddf + 1)*q
    # Legendre variables P=f(Z−tr(Z) I)−f'v I, p=v−2 f' tr(Z).
    dP = [df*q[b]*(Z - Z.trace()*I) + f*(dZ[b] - dZ[b].trace()*I)
          - (ddf*q[b]*v + df*dv[b])*I for b in range(3)]
    p = v - 2*df*Z.trace()
    perms = [(i, a, c, s.LeviCivita(i, a, c)) for i, a, c in permutations(range(3))]
    J = s.zeros(3, 1)
    for (i, a, c, sign_i), (j, b, d, sign_j) in product(perms, repeat=2):
        J[a] += sign_i * sign_j * (B[c, d]*dK[b][i, j] - K[i, j]*dB[b][c, d])/2
    divergence = lambda dM: s.Matrix([sum(dM[b][a, b] for b in range(3)) for a in range(3)])
    J += v*Cq + A*dv - v*divergence(dA) - A*K*q + (A*K).trace()*q/2
    assert (J + 2*divergence(dP) - p*q).applyfunc(s.expand) == s.zeros(3, 1)
    print("Scalar Hessian and connection terms reproduce the momentum current for symbolic f(phi) R.")


def finite_currents():
    # jet index represents the derivative direction, then a symmetric pair.
    jets = [(b, i, j) for b in range(3) for i in range(3) for j in range(i, 3)]
    L = s.zeros(3, len(jets))
    for a in range(3):
        for b in range(3):
            L[a, jets.index((b, min(a, b), max(a, b)))] = -2
    assert L.rank() == 3 and len(L.nullspace()) == 15
    right = L.T * (L * L.T).inv()
    shift = s.Matrix([2, -1, 6])
    x0 = -right * shift
    points = [x0, *(x0 + u for u in L.nullspace()),
              *(x0 - 5 * right[:, i] for i in range(3))]
    V = s.Matrix.hstack(*(x.col_join(s.ones(1, 1)) for x in points))
    assert V.rank() == 19
    gamma = s.Rational(3, 2)
    targets = s.Matrix.hstack(*(gamma * (L*x + shift) for x in points))
    assert targets * V.inv() == gamma * L.row_join(shift)
    print("Nineteen local tests recover the current on the full 18-dimensional momentum derivative fiber.")


def cubic():
    a, b, t, y = s.symbols("a b t y", nonzero=True, real=True)
    u = a*t
    pulse = (a*y + b - a*t*s.sinh(u)) / s.cosh(u)
    t_m1 = pulse*s.sinh(u)/a + t*s.cosh(u)
    t_1m = t + (b + a*y)*s.tanh(u)/a
    residual = s.trigsimp(t_m1 - t_1m - t*(1/s.cosh(u) - 1))
    assert residual == 0
    assert s.simplify(s.diff(t_m1 - t_1m, t, 3).subs(t, 0)/6 + a*a/2) == 0
    print("Exact flat-spacetime two-order discrepancy starts at the signed cubic coefficient.")


if __name__ == "__main__":
    latch()
    sensitivity()
    command_jets()
    current()
    finite_currents()
    cubic()
