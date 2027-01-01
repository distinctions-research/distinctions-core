"""Symbolic and finite exact checks for Locality.md. Requires Python 3 and SymPy."""
from itertools import combinations, product
import sympy as s


def gain():
    # Each individual principal matrix has a longitudinal kernel.
    vectors = [s.Matrix(r) for r in [(1, 2, 3), (1, 0, 0), (0, 2, 1), (0, 1, 2)]]
    principal = [s.eye(3) - r*r.T/r.dot(r) for r in vectors]
    assert all(A.rank() == 2 for A in principal)
    momenta = [2, -1, 4, 3]
    tests, edge = [], []
    for i, j in combinations(range(4), 2):
        ci, cj = momenta[j], -momenta[i]
        assert momenta[i]*ci + momenta[j]*cj == 0
        tests.append(ci*ci*principal[i] + cj*cj*principal[j])
        edge.append([int(a in (i, j)) for a in range(4)])
    assert s.Matrix.vstack(*tests).rank() == 3
    assert s.Matrix(edge).rank() == 4
    # First derivative coefficient of commutation with a varying gain.
    x = s.symbols("x0:3")
    f, lam = [s.Function(name)(*x) for name in ["f", "gain"]]
    M = s.Matrix([[2, 1, 0], [1, 4, 2], [0, 2, 3]]) * (1 + x[0]**2 + x[2]**2)
    def elliptic(w):
        return -sum(s.diff(M[i, j]*s.diff(w, x[j]), x[i])
                    for i, j in product(range(3), repeat=2))
    residual = elliptic(lam*f) - lam*elliptic(f) - f*elliptic(lam)
    grad = lambda v: s.Matrix([s.diff(v, t) for t in x])
    assert s.expand(residual + 2*(grad(f).T*M*grad(lam))[0]) == 0
    print("Gain test succeeds even with singular individual reference symbols.")


def curvature():
    # Recover all 21 entries of a symmetric bilinear form on symmetric 3x3 tensors.
    pairs = [(i, j) for i in range(3) for j in range(i, 3)]
    basis = []
    for i, j in pairs:
        E = s.zeros(3)
        E[i, j] = E[j, i] = 1
        basis.append(E)
    rows = []
    for arr in product((-1, 0, 1), repeat=3):
        if not any(arr):
            continue
        n = s.Matrix(arr)
        A = s.Matrix([[sum(s.LeviCivita(i, j, k)*n[j] for j in range(3))
                       for k in range(3)] for i in range(3)])
        images = [A*E*A.T/2 for E in basis]
        assert all(B*n == s.zeros(3, 1) for B in images)
        coords = s.Matrix([[B[i, j] for i, j in pairs] for B in images])
        assert coords.rank() == 3
        for u in coords.rowspace():
            rows.append([u[i]*u[j] for i in range(6) for j in range(i, 6)])
        for u, v in combinations(coords.rowspace(), 2):
            rows.append([u[i]*v[j] + v[i]*u[j] for i in range(6) for j in range(i, 6)])
    assert s.Matrix(rows).rank() == 21
    print("Metric curvature symbol tests span all 21 second-derivative coefficients.")


def volume():
    R = s.Matrix([[1, 1, 0], [0, 2, 1], [0, 0, 1]])
    grad_a = s.Matrix([1, -1, 0])
    assert (R[0, :] * grad_a)[0] == 0
    assert R.det()*R.inv()[:, 0].dot(grad_a) == 2
    # A marker-dependent weight, varied along with the rods, hides the same term.
    x = s.symbols("x0:3")
    y = s.Matrix([x[0] + x[1]**2, x[1] + x[2]**2, x[2] + x[0]**2])
    grad_y = y.jacobian(x)
    F = 1 + y[0]*y[1] + y[2]**2
    dF = s.Matrix([y[1], y[0], 2*y[2]])
    cof = grad_y.cofactor_matrix()
    for a in range(3):
        term = sum(s.diff(F*cof[a, i], x[i]) for i in range(3))
        assert s.expand(grad_y.det()*dF[a] - term) == 0
    print("A transverse profile detects the marker Jacobian. A moving pullback can conceal it.")


def pressure():
    x, a, ax, axx, lam, u, ux, uxx, f, fx, fxx = s.symbols("x a ax axx lam u ux uxx f fx fxx")
    N = s.exp(lam*a)
    def total(F):
        return (s.diff(F, x) + s.diff(F, a)*ax + s.diff(F, ax)*axx
                + s.diff(F, u)*ux + s.diff(F, ux)*uxx
                + s.diff(F, f)*fx + s.diff(F, fx)*fxx)
    def euler(F, q, qx, qxx):
        return s.diff(F, q) - total(s.diff(F, qx)) + total(total(s.diff(F, qxx)))
    null = total(total(u**3))
    assert euler(null, u, ux, uxx) == 0
    assert s.expand(euler(f*null, u, ux, uxx) - 3*u*u*fxx) == 0
    native = N*(ux**2 + ax**2)/2
    grad = euler(native, a, ax, axx)
    assert s.expand(grad - lam*native + total(N*ax)) == 0
    assert s.expand(f*grad + total(f*N*ax) - lam*f*native - fx*N*ax) == 0
    print("Scalar Hessian ambiguity and material handle flux identities verified.")


def cosmology():
    S, ell, B, k = s.symbols("S ell B k", positive=True)
    rho = ell**2/(2*S**6) + 3*k**2/(2*S**2)
    pressure = ell**2/(2*S**6) - k**2/(2*S**2)
    speed = B*s.sqrt(ell**2/S**4 + 3*k**2)
    assert s.simplify(s.diff(rho, S) + 3*(rho + pressure)/S) == 0
    assert s.simplify((speed/S)**2 - 2*B**2*rho) == 0
    for sign in (-1, 1):
        handle = -sign*s.asinh(ell/(s.sqrt(3)*k*S**2))/(2*B)
        assert s.simplify(s.diff(handle, S)*speed - sign*ell/S**3) == 0
    print("Winding-rod cosmology and both clock orientations satisfy the exact relational equations.")


if __name__ == "__main__":
    gain()
    curvature()
    volume()
    pressure()
    cosmology()
