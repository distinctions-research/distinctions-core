"""Replay of the one-pulse timing estimates in Sections 22-23.

Run: python pulse.py (Python 3.10+, NumPy, SciPy, and sibling access.py).
Two equal-sized energy groups, no known timing, a fixed two-outcome decoder
per erased set. Spectral operator norms maximize over all coefficients of each
group, also covering any initial free evolution. Floating point replay, without
directed rounding. The mesh error envelope follows from a separate analytic
estimate in mesh_slack below. It is not an exact numerical certificate.
"""
import os
if __name__ == "__main__":
    for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
                 "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        os.environ[name] = "1"

from itertools import combinations
from math import comb, factorial
import numpy as np
from scipy.linalg import eigh

if __package__:
    from .access import network, bipartition, new_columns, check_close
else:
    from access import network, bipartition, new_columns, check_close


def grid_weights(d, T, mesh):
    angle = (np.arange(d) + 0.5) * np.pi / d
    nodes = (1 + np.cos(angle)) * T / 2
    h = np.arange(1, d)
    x = np.arccos(np.clip(2 * mesh / T - 1, -1, 1))
    W = (1 + 2 * np.cos(np.outer(x, h)) @ np.cos(np.outer(h, angle))) / d
    for k in range(d):
        check_close(W @ nodes**k, mesh**k)
    tensor = np.einsum("ia,jb->ijab", W, W).reshape(len(mesh)**2, d*d)
    # The exact l2 maximum is 2-1/d at the endpoints of the tensor grid.
    check_close(np.linalg.norm(tensor, axis=1).max(), 2 - 1/d)
    assert np.abs(tensor).sum(axis=1).max() <= 2*d + 1e-12
    return nodes, tensor


def family(E, V, F, W, times, labels):
    """U(y,v) times columns of V. V and W diagonalize G and G+C."""
    # Output order matches the tensor weights. Columns belonging to one
    # grid node share its input basis, including in a degenerate eigenspace.
    Z = W.conj().T @ V[:, labels]
    free = np.exp(-1j * np.outer(times, E))
    pulse = np.exp(-1j * np.outer(times, F))
    middle = (V.conj().T @ W) @ (pulse[:, :, None] * Z)
    both = free[:, None, :, None] * middle[None, :, :, :]
    return V @ both.reshape(len(times)**2, len(E), len(labels))


def split(Y, n, erased):
    m, D, r = Y.shape
    return bipartition(Y.transpose(1, 0, 2).reshape(D, m*r), n, erased)


def reject(Y, n, erased, Q, label):
    """Decoder Q denotes label 1. Its orthogonal complement denotes 0."""
    m, _, r = Y.shape
    split_Y = split(Y, n, erased)
    R, b, _ = split_Y.shape
    raw = split_Y.reshape(R, -1)
    A = Q.conj().T @ raw
    if label == 1:
        A = raw - Q @ A
    return A.reshape(-1, b, m, r).transpose(2, 0, 1, 3).reshape(m, -1, r)


def gram(A):
    return A.conj().swapaxes(-1, -2) @ A


def top(B):
    return np.maximum(0.0, np.linalg.eigvalsh(B)[..., -1])


def mesh_slack(E, F, step):
    """Uniform extra error over the maximum on an equally spaced square mesh.

    The error form R=V_j^* U^* P U V_j uses a fixed orthogonal projection P.
    In either time variable its second derivative is a compression of a
    conjugated double commutator. Center the corresponding Hamiltonian H and
    replace P by P-I/2 inside the commutators to bound it by
    4 * radius(H)^2 / 2. Linear interpolation error is at most step^2/8
    times this bound, by testing scalar quadratic forms on every unit vector.
    Two convex interpolations add the errors. The largest eigenvalue of the
    bilinear interpolant is no greater than the largest mesh eigenvalue.
    """
    return step**2 * sum((np.ptp(e)/2)**2 for e in (E, F)) / 4


def run(n, k, d, T, r=2, mesh_size=21):
    D = 1 << n
    G = network(n, 358)
    C = 0.6 * network(n, 802)
    E, V = eigh(G, driver="evd")
    F, W = eigh(G+C, driver="evd")
    scale = max(np.abs(E).max(), np.abs(F).max())
    E, F = E / scale, F / scale
    M = T * max(np.abs(E).max(), np.abs(F).max())
    z = M**d / factorial(d)
    error = (1 + 2*d) * (2*z + z*z)
    # A tighter analytic remainder from the monic Chebyshev product.
    # For any real linear functional of norm one, the scalar interpolation
    # remainder is bounded by ||H||^d/d! times max prod|t-t_j| = 2(T/4)^d.
    # Taking the supremum proves the operator estimate. The tensor interpolant
    # factors into independent interpolants even for noncommuting generators.
    u, v = [2*(T*np.abs(e).max()/4)**d / factorial(d) for e in (E, F)]
    tight = u + v + u*v
    analytic = r*r*d**4*comb(n, k)*4**k / (D-r)
    raw_bound = (error + 2*np.sqrt(analytic))**2
    mesh = np.linspace(0, T, mesh_size)
    nodes, weights = grid_weights(d, T, mesh)
    all_grid = family(E, V, F, W, nodes, np.arange(D))
    # Verify full operator interpolation at one endpoint and one interior
    # point before restricting to the much smaller energy sectors.
    for i, j in ((0, mesh_size - 1), (mesh_size // 4, mesh_size // 3)):
        U = (V * np.exp(-1j*mesh[i]*E)) @ V.conj().T
        B = (W * np.exp(-1j*mesh[j]*F)) @ W.conj().T
        fit = weights[i*mesh_size + j] @ all_grid.reshape(d*d, -1)
        diff = U @ B @ V - fit.reshape(D, D)
        assert np.sqrt(top(gram(diff))) <= min(error, tight) + 1e-10
    erased_sets = list(combinations(range(n), k))
    first = np.random.default_rng(471).permutation(D)[:r]
    older = {}
    score = np.zeros(D)
    for S in erased_sets:
        X = split(all_grid[:, :, first], n, S)
        Q = new_columns(np.empty((len(X), 0), complex), X)
        assert Q.shape[1] <= r*d*d*2**k
        older[S] = Q
        overlap = reject(all_grid, n, S, Q, 0)
        score += np.sum(np.abs(overlap)**2, axis=(0, 1))
    check_close(score.sum(), d*d*2**k*sum(Q.shape[1] for Q in older.values()))
    score[first] = np.inf
    second = np.argsort(score, kind="stable")[:r]
    assert score[second].sum() <= analytic + 1e-10
    decode = {}
    for S, old in older.items():
        # Closely spaced grid times can be ill conditioned. Reorthogonalize
        # the *normalized* increment once more against the previous support.
        U = new_columns(old, split(all_grid[:, :, second], n, S))
        decode[S] = new_columns(old, U[:, :, None])

    largest = leak = observed_residual = 0.0
    for label, lines in enumerate((first, second)):
        grid = all_grid[:, :, lines]
        live = family(E, V, F, W, mesh, lines)
        approx = (weights @ grid.reshape(d*d, -1)).reshape(live.shape)
        residual = np.sqrt(top(gram(live-approx)))
        observed_residual = max(observed_residual, residual.max())
        assert residual.max() <= min(error, tight) + 1e-10
        for S, Q in decode.items():
            check_close(Q.conj().T @ Q, np.eye(Q.shape[1]))
            check_close(older[S].conj().T @ Q, 0.0)
            grid_rejections = reject(grid, n, S, Q, label)
            grid_errors = gram(grid_rejections)
            if label:
                check_close(grid_errors, gram(reject(grid, n, S, older[S], 0)))
            else:
                check_close(grid_errors, 0.0)
            # Actual leakage is the largest eigenvalue of the SUM of grid
            # error forms, retaining correlations within the r-dimensional group.
            leakage = float(top(grid_errors.sum(axis=0)))
            assert leakage <= analytic + 1e-10
            leak = max(leak, leakage)
            exact = top(gram(reject(live, n, S, Q, label)))
            largest = max(largest, exact.max())
            # Pointwise inequality for all input vectors at each sampled (y,v).
            rhs = residual + np.linalg.norm(weights, axis=1)*np.sqrt(leakage)
            assert np.all(np.sqrt(exact) <= rhs + 1e-9)

    bracket = min(1.0, largest + mesh_slack(E, F, mesh[1]))
    posterior = min(1.0, (error + 2*np.sqrt(leak))**2)
    refined = min(1.0, (tight + (2-1/d)*np.sqrt(leak))**2)
    assert largest <= min(raw_bound, posterior, refined) + 1e-10
    print(f"n={n}, k={k}, r={r}, L=2, d={d}, M={M:.5g}, mesh={mesh_size}^2")
    print(f"  labels {first.tolist()}, {second.tolist()}, "
          f"worst summed grid leakage={leak:.9g}")
    print(f"  max sampled interpolation residual on groups={observed_residual:.9g}, "
          f"paper remainder={error:.9g}, monic remainder={tight:.9g}")
    print(f"  paper prior={min(1, raw_bound):.9g}"
          + (" (vacuous at this size)" if raw_bound >= 1 else ""))
    print(f"  actual leakage + paper remainder={posterior:.9g}, "
          f"actual leakage + monic remainder={refined:.9g}")
    print(f"  max error, sampled lower to analytic mesh upper: "
          f"[{largest:.9g}, {bracket:.9g}] (no roundoff allowance)")


if __name__ == "__main__":
    assert __debug__, "Run without -O to retain the checks"
    for degree_count in (1, 2, 3, 5, 9):
        grid_weights(degree_count, 1.0, np.linspace(0, 1, 33))
    print("Grid reproduction and sharp weight maximum checked for d=1,2,3,5,9.")
    run(n=9, k=0, d=2, T=0.15)
    run(n=9, k=1, d=2, T=0.10)
    run(n=8, k=1, d=3, T=0.55)

