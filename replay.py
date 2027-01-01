#!/usr/bin/env python3
"""Numerical checks for the headline paper. Requires Python 3, NumPy and SciPy.

Run python3 replay.py from the release root. Pass --verbose for computed
values on stderr. The stdout transcript is compared in memory with the
shipped reference after checking the underlying numbers and inequalities.
"""
import argparse
from difflib import unified_diff
from itertools import product
from math import pi, sqrt
from pathlib import Path
import sys

import numpy as np
from scipy import sparse
from scipy.linalg import eigh_tridiagonal, expm
from scipy.sparse.linalg import expm_multiply
from scipy.special import jv


def check(condition, detail):
    # These checks stay enabled under python -O.
    if not condition:
        raise ArithmeticError(detail)


def close(actual, expected, tolerance=2e-11):
    difference = np.max(np.abs(np.asarray(actual) - expected))
    check(np.isfinite(difference) and difference <= tolerance,
          f"absolute error {difference} exceeds {tolerance}")


def witness(report):
    """Encode two bits by a coherent common flip, then undo each flip locally."""
    basis = np.eye(4)
    for tagged in (False, True):
        env = 2 if tagged else 1
        # Columns are logical inputs. Rows hold displays, two receipts and tag.
        encode = np.zeros((4, 4, env, 4))
        for source, flip in product(range(4), range(2)):
            encode[source ^ (3*flip), 3*flip, flip if tagged else 0, source] = 1/sqrt(2)
        signs = (-1.)**np.array([[x >> 1, x % 2] for x in range(4)])
        branches = []
        for side in (0, 1):
            z = signs[:, side]
            branches.append(encode * z[:, None, None, None] * z)
            close((encode * encode * z[:, None, None, None]).sum(axis=(0, 1, 2)), 0.)
        close(branches[0], branches[1])
        corrected = np.zeros_like(encode)
        for flip in (0, 1):
            branch = (encode + (-1)**flip * branches[0])/2
            for word, receipt in product(range(4), repeat=2):
                corrected[word ^ receipt, receipt] += branch[word, receipt]
            columns = branch.reshape(-1, 4)
            close(columns.T @ columns, basis/2)
        residue = corrected[0, :, :, 0]
        close(corrected, residue[None, :, :, None] * basis[:, None, None, :])
        local_pair = residue @ residue.T
        close(np.trace(local_pair @ local_pair), .5 if tagged else 1.)
    report("T4  Common flips give two fair, agreeing receipts with and without a tag.")


def table(N, k):
    shift, r = divmod(k, N-1)
    return (None,) + tuple((i + shift + int(i >= N-r)) % N for i in range(1, N))


def formation(report):
    """Walk from the initial assignment using only the physical vacant slot."""
    for N in range(3, 25):
        slots = list(range(N))  # 0 labels the vacancy
        seen = set()
        for k in range(N*(N-1)):
            state = tuple(slots)
            check(state not in seen, "premature return")
            seen.add(state)
            hole = slots.index(0)
            check(hole == -k % N, "vacancy displacement")
            check(table(N, k) == (None,) + tuple(slots.index(i) for i in range(1, N)),
                  "closed assignment formula")
            slots[hole], slots[hole-1] = slots[hole-1], slots[hole]
        check(slots == list(range(N)), "assignment period")

    # Fourier projectors onto j and -j. Self-paired modes occur only once.
    for N in range(3, 13):
        L = N*(N-1)
        x = np.arange(L)
        mean = np.zeros(L)
        for j in range(1 + L//2):
            amplitude = sum(np.exp(2j*pi*a*x/L) for a in {j, (-j) % L}) / L
            mean += abs(amplitude)**2
        close(mean, (1.-2/L+(2*x % L == 0))/L)
    report("T2  Local vacancy moves close after N(N-1) steps. Cycle time averages agree.")

    # Check both moving seams and both orientations by reading actual contacts.
    N, r, R = 311, 100, 3
    certified = 0
    for s in (-12, 12):
        f = table(N, (N-1)*s+r)
        inv = {j: i for i, j in enumerate(f) if i}
        for i in range(N):
            margin = min((sign*(i-x)) % N for x in (0, N-r) for sign in (-1, 1))
            if margin <= (R+3)*(abs(s)+2):
                continue
            b = s + int(i >= N-r)
            seen = {}
            for u, v in product(range(-R-1, R+2), repeat=2):
                x = (i+u+b*v) % N
                check(x not in seen, "collision inside certified chart")
                seen[x] = (u, v)
                check(f[x] == (x+b) % N and inv[x] == (x-b) % N, "chart adjacency")
            certified += 1
    check(certified > 0, "empty sample of charts")
    report("T2  Positive and negative displacements give injective contact charts.",
           f"{certified} certified roots")


def sheet(n, duration):
    """Column launched on black at (0,0), in the real skew convention."""
    phase = np.exp(-2j*pi*np.arange(n)/n)
    F = 1 + phase[:, None] + phase[None, :]
    theta = duration * np.abs(F)
    black = np.fft.ifft2(np.cos(theta))
    white = np.fft.ifft2(-duration * F * np.sinc(theta/pi))
    column = np.stack((black, white))
    close(column.imag, 0.)
    close(np.sum(abs(column)**2), 1.)
    return column.real


def fields(report):
    # Cross-check the Fourier convention against real-space adjacency.
    n = 6
    K = np.zeros((2*n*n, 2*n*n))
    for i, j in product(range(n), repeat=2):
        for di, dj in ((0, 0), (1, 0), (0, 1)):
            K[i*n+j, n*n+(i+di) % n*n+(j+dj) % n] = 1.
    K -= K.T.copy()
    h = 1/8
    for J in (h, 2*h):
        t = 2.3
        A, B = (expm(t*strength*K) for strength in (J+h, J-h))
        close(A[:, 0], sheet(n, (J+h)*t).ravel())
        close(A @ B.T, expm(2*t*h*K))
        check((np.linalg.norm(B[1:, 0]) < 1e-12) == (J == h), "moving column")
    # Differentiate the three physical unit bonds at each zero. The ratio
    # is direction-independent in the developed plane, before multiplying
    # by the strength of either field.
    bonds = np.array([[1, 0], [-.5, sqrt(3)/2], [-.5, -sqrt(3)/2]])
    for valley in (-1, 1):
        centre = np.array([0., valley*4*pi/(3*sqrt(3))])
        phases = np.exp(1j*(bonds @ centre))
        close(phases.sum(), 0.)
        gradient = 1j*phases @ bonds
        close(np.outer(gradient.conj(), gradient).real, 2.25*np.eye(2))
    report("T3  Two choices of exchange give one covariance and different responses.")
    report("T3  Both band zeros give the squared speed factor 9/4 in unit bond lengths.")

    # At this cutoff a qualifying complement is wholly inside one torus copy.
    n, t, J = 512, 128, 7/8
    x = np.arange(n) - n//2
    x = np.fft.ifftshift(x)
    i, j = x[:, None], x[None, :]

    def black_distance(a, b):
        return abs(a) + abs(b) + abs(a+b)

    d = black_distance(i, j)
    white = 1 + np.minimum(d, np.minimum(black_distance(i-1, j), black_distance(i, j-1)))
    exterior = np.stack((d, white)) >= t
    p, q = (sheet(n, strength*t)[exterior]**2 for strength in (J+h, J-h))
    joint = (1 + sqrt(p.sum()*q.sum()))/2
    separate = (1 + sqrt(np.sum(p*q)))/2
    close(joint, .909906463, 1e-9)
    close(separate, .501188679, 1e-9)
    check(separate < .5012, "singleton bound")
    report("T3  At 128 hops joint success is about 90.99%, singletons at most 50.12%.",
           f"joint {joint:.11f}, singleton ceiling {separate:.11f}")


def collection(report):
    """Calibrated two-layer return in the ideal linear patch, trace background."""
    b, P, V0, g = 2048, 832256, 16, .25
    F, G = b*V0/P, (b-1)*V0/P
    delay = 2*pi/F
    r = 128
    x = np.arange(-r, r+1)
    midpoint = 1.
    arrival = 1.
    for slope in (F, G):
        # Two independent computations. Bessel probabilities use the infinite
        # line. A sufficiently long finite tridiagonal chain checks truncation.
        values, vectors = eigh_tridiagonal(slope*x, np.full(2*r, g))
        for t in (delay/2, delay):
            z = 4*g*np.sin(slope*t/2)/slope
            p = jv(x, z)**2
            amplitude = vectors @ (vectors[r] * np.exp(-1j*t*values))
            close(abs(amplitude)**2, p)
            close(p.sum(), 1.)
            if t == delay:
                arrival *= p[r]
            else:
                midpoint *= sqrt(np.sum(p*p))
    # Include the layer transfer angle F t/4 at each of the two dates.
    angle = F*delay/8
    midpoint *= np.hypot(np.sin(angle)**2, np.cos(angle)**2)
    arrival *= np.sin(2*angle)**2
    separate, target = (1+midpoint)/2, (1+arrival)/2
    close(separate, .51031251, 1e-8)
    close(target, .9996203, 1e-7)
    check(separate < .51032, "midpoint ceiling")
    report("T3  Midpoint modes give at most 51.032%. The return gives about 99.962%.",
           f"delay {delay:.8f}, midpoint ceiling {separate:.11f}, target {target:.11f}")


def receivers(report):
    """Compare the partition law to parity pinching in a 16-dimensional Fock space."""
    I = np.eye(2)
    X = np.array([[0, 1], [1, 0]])
    Y = np.array([[0, -1j], [1j, 0]])
    Z = np.diag([1, -1])

    def field(i, local):
        a = np.ones((1, 1))
        for j in range(4):
            a = np.kron(a, Z if j < i else local if j == i else I)
        return a

    a, b = [[field(i, local) for i in range(4)] for local in (X, Y)]
    local_sign = [-1j*x@y for x, y in zip(a, b)]
    edges = [(0, 2), (0, 3), (1, 3)]
    K = np.zeros((4, 4))
    for i, j in edges:
        K[i, j], K[j, i] = 1, -1
    for t, c, d in ((.8, 1, .75), (2.4, 1, -.75), (1., 1, 0)):
        H = sum(.5j*(c*a[i] @ a[j] + d*b[i] @ b[j]) for i, j in edges)
        U = expm(-1j*t*H)
        L = U @ local_sign[0] @ U.conj().T
        u, v = (expm(t*g*K)[:, 0] for g in (c, d))
        for blocks in [((0, 1, 2, 3),), ((0,), (1, 2), (3,)),
                       ((0, 3), (1, 2)), ((0,), (1,), (2,), (3,))]:
            pinched = L.copy()
            weights = []
            for block in blocks:
                parity = np.prod([local_sign[i].diagonal() for i in block], axis=0)
                pinched[parity[:, None] != parity[None, :]] = 0.
                subset = list(block)
                weights.append(np.linalg.norm(u[subset])*np.linalg.norm(v[subset]))
            signs = np.array(list(product((-1, 1), repeat=len(blocks))))
            bias = np.mean(abs(signs @ weights))
            close(bias, np.mean(abs(np.linalg.eigvalsh(pinched))))
            check(bias**2 <= np.dot(weights, weights)+1e-12, "second moment bound")
    report("T3  Local parity projections reproduce the signed-sum readout formula.")


def continuation(report):
    """Test the deficit on effects of varying rank, then enumerate the finite lift."""
    for d in range(1, 11):
        I = np.eye(d)
        Q = np.zeros((d, d), dtype=complex)
        for j in range(0, d-1, 2):
            Q[j, j+1], Q[j+1, j] = 1j, -1j
        for scale in (0., .375, 1.):
            B = scale*Q + (1-scale)*np.diag(np.linspace(-1., 1., d))
            plus, minus = (I+B)/2, (I-B)/2
            p = np.trace(plus.conj() @ minus + minus.conj() @ plus).real/d
            deficit = np.trace(I-B@B).real/d + 2*np.linalg.norm(B.real)**2/d
            close(2*(1-p), deficit)
            bound = 2*(1-p) - (d % 2)/d
            check(np.linalg.norm(B-Q)**2/d <= bound + 1e-12, "stability bound")
            if scale == 1.:
                close(p, 1 - (d % 2)/(2*d))
    report("T1  Exit effects verify the deficit, stability bound and odd-dimensional ceiling.")

    # z mod 6 identifies a signed report. Suppressing idle updates gives a cycle.
    for z in range(6):
        c = z % 3
        active, idle = set(), set()
        for a in range(3):
            next_z, = [w for w in range(6) if (w+z) % 2 and (w+c+a) % 3 == 0]
            (idle if a == c else active).add((next_z-z) % 6)
        check(active == {1, 5} and idle == {3}, "report adjacency")

    words = np.array([z for z in product(range(6), repeat=4) if sum(z) % 2 == 0])
    check(len(words) == 648, "visible words")
    shifted = words.copy()
    shifted[:, 0] += 6
    lifts = np.vstack((words, shifted))

    def key(rows):
        # L4 modulo 6 L4. Preserve the parity of the discarded quotient.
        keys = np.column_stack((rows % 6, np.sum(rows//6, axis=1) % 2))
        return [tuple(row) for row in keys]

    def turn(rows, direction):
        x, y = rows[:, :2], rows[:, 2:]
        rot = direction*(x-y)[:, ::-1] * np.array([-1, 1])
        doubled = np.column_stack((x+y+rot, x+y-rot))
        check(not np.any(doubled % 2), "quarter-turn integrality")
        return doubled//2

    steps = np.array([r for r in product((-1, 0, 1), repeat=4) if sum(x*x for x in r) == 2])
    domain = set(key(lifts))
    check(len(domain) == 1296 and len(steps) == 24, "history and step counts")
    for sign in (-1, 1):
        image = turn(lifts, sign)
        check(set(key(image)) == domain, "bijection on histories")
        close(turn(image, sign), lifts[:, [2, 3, 0, 1]], 0.)
        close(turn(image, -sign), lifts, 0.)
        close((image[648:] - image[:648]) % 6, 3, 0.)
        check(set(map(tuple, turn(steps, sign))) == set(map(tuple, steps)), "step action")
        axes = np.eye(4, dtype=int)
        # The periods 6(e_i-e_j), 12e_i generate 6 L4.
        periods = np.vstack((12*axes, 6*(axes[1:]-axes[0])))
        transformed = turn(periods, sign)
        close(transformed % 6, 0, 0.)
        close(np.sum(transformed//6, axis=1) % 2, 0, 0.)
        probes = np.vstack((2*axes, [r for r in steps if not any(r[:2]) or not any(r[2:])]))
        translated = turn(probes, sign) % 6
        check(np.all(np.any(translated[:, :2], axis=1) & np.any(translated[:, 2:], axis=1)),
              "two-holder visibility")
    report("T1  Each turn permutes 1296 histories. All 648 words require two lifts.")


def registered_edges(N):
    """Return the contact transfer matrix in each table, checking record changes.

    In the dressed basis, at fixed old register word a one-charge basis
    state flips its incident star relative to the vacuum. Build each star
    from the current endpoints. The record tests below justify using the
    undressed Hamiltonian and colour projections in this invariant sector.
    """
    fixed = np.eye(N) + np.roll(np.eye(N), 1, axis=1)
    permanent = [(i, (i+j) % N) for i in range(N) for j in (0, 1)]
    L = N*(N-1)
    contacts = []
    previous = None
    for k in range(L+1):
        f = table(N, k)
        star = [0]*(2*N)
        matrix = np.zeros((N, N))
        edges = permanent + [(i, f[i]) for i in range(1, N)]
        for record, (i, j) in enumerate(edges):
            matrix[i, j] += 1  # keep multiplicity at the initial matching
            star[i] |= 1 << record
            star[N+j] |= 1 << record
        for site, mask in enumerate(star):
            pairs = [((mask >> (2*i)) & 3) in (1, 2) for i in range(N)]
            check(sum(pairs[::2]) == sum(pairs[1::2]) == int(site >= N),
                  "permanent comparison parity")
            if previous is not None:
                last, old = previous
                claimant = 1 + (N-2-(k-1) % (N-1))
                changed = (site-N) in (last[claimant], f[claimant])
                expected = (1 << (2*N+claimant-1)) if changed else 0
                check(old[site] ^ mask == expected, "continuing record transfer")
        previous = f, star
        if k < L:
            contacts.append(matrix)
    return fixed, contacts


def work_block(A, h):
    N = len(A)
    H = np.zeros((2*N, 2*N), dtype=complex)
    H[:N, N:] = 1j*h*A
    H[N:, :N] = -1j*h*A.T
    return H


def chart_mask(N, k, radius):
    """Check a current port ball at every possible position of the charge.

    An alternating ball has one boundary colour. All edges inside the
    induced ball are therefore seen from the strict interior.
    """
    f = table(N, k)
    inverse = {f[i]: i for i in range(1, N)}

    def good(site):
        colour, root = divmod(site, N)
        centre = (colour, 0, 0)
        index = {centre: root}
        seen = {(colour, root)}
        frontier = [centre]
        for _ in range(radius):
            following = []
            for c, u, v in frontier:
                i = index[c, u, v]
                sign = 1-2*c
                mobile = inverse.get(i) if c else f[i]
                if mobile is None:
                    return False
                for x, y, j in ((u, v, i), (u+sign, v, (i+sign) % N), (u, v+sign, mobile)):
                    point = (1-c, x, y)
                    if point in index:
                        if index[point] != j:
                            return False
                    elif (1-c, j) in seen:
                        return False
                    else:
                        index[point] = j
                        seen.add((1-c, j))
                        following.append(point)
            frontier = following
        return True

    return np.array([good(site) for site in range(2*N)])


def joint_dynamics(report):
    """Propagate the full vacancy and one charge, with and without parity tests."""
    n, kappa = 2, 1.
    N, h = n**4, kappa/n**5
    L = N*(N-1)
    fixed, contacts = registered_edges(N)
    shift = sparse.csr_matrix((np.ones(L), ((np.arange(L)+1) % L, np.arange(L))),
                              shape=(L, L))
    H = sparse.kron(kappa*(shift+shift.T), sparse.eye(2*N), format="csr")
    H = H + sparse.block_diag([sparse.csr_matrix(work_block(C, h))
                                for C in contacts], format="csr")
    check((H-H.getH()).nnz == 0, "Hermiticity")
    B = np.r_[np.ones(N), np.zeros(N)] / sqrt(N)
    W = np.roll(B, N)
    dt = pi/(6*h)
    energy = 2*kappa*np.cos(2*pi*np.arange(L)/L)

    def ideal(t):
        wave = np.fft.ifft(np.exp(-1j*t*energy))
        Hv_wave = kappa*(np.roll(wave, 1)+np.roll(wave, -1))
        c, s = np.cos(3*h*t), np.sin(3*h*t)
        spin = c*B - s*W
        state = np.kron(wave, spin)
        derivative = np.kron(Hv_wave, spin) - 3j*h*np.kron(wave, s*B+c*W)
        close(np.linalg.norm(H@state - derivative), h/sqrt(N))
        return state

    initial = np.kron(np.eye(1, L).ravel(), B)
    # Columns are uninterrupted, parity only, and parity with late geometry.
    # The last two columns remain unnormalised throughout the projections.
    moved = np.array([all(table(N, k)[i] != i for i in range(1, N)) for k in range(L)])
    charts = np.stack([chart_mask(N, k, 2) for k in range(L)])
    qualified = (charts & moved[:, None]).ravel()
    check(qualified.any() and not qualified.all(), "nontrivial geometry predicate")
    state = np.column_stack((initial, initial, initial))
    failure_sum = 0.
    ideal(.37*dt)
    on_white = np.arange(len(initial)) % (2*N) >= N
    for j in range(1, 2*n+1):
        state = expm_multiply((-1j*dt)*H, state)
        wanted = ideal(j*dt)
        wrong = on_white != bool(j % 2)
        reject = (wrong | ~qualified) if j >= n else wrong
        state[wrong, 1] = 0.
        state[reject, 2] = 0.
        uninterrupted, passed, combined = state.T
        failure_sum += np.linalg.norm(uninterrupted[reject])**2
        joint = np.linalg.norm(combined)**2
        check(1-joint <= 4*failure_sum+1e-10, "sequential projection bound")
        survival = np.vdot(passed, passed).real
        error = np.linalg.norm(uninterrupted - wanted)
        # Include the perpendicular audit outcomes in the joint squared error.
        audited = np.linalg.norm(passed - wanted)**2 + (1-survival)
        bound = j*dt*h/sqrt(N)
        close(np.linalg.norm(uninterrupted), 1., 1e-10)
        check(error <= bound+1e-10 and audited <= bound**2+1e-10, "residual estimate")
        check(1-bound**2-1e-10 <= survival <= 1+1e-10, "prefix success")
    close(bound, pi/(3*n))
    # Exact free comparison for a nontrivial joint event, with no postselection.
    ideal_bad = np.linalg.norm(wanted.reshape(L, 2*N)[~moved])**2
    success = np.linalg.norm(passed.reshape(L, 2*N)[moved])**2
    check(1-success <= (sqrt(ideal_bad)+bound)**2+1e-10, "joint audit and displacement")
    close([error, survival, success, joint],
          [.2198571226, .9850142548, .9181884328, .2183705888], 1e-8)
    report("T5  The registered 16-cell walk respects the residual and all four audit bounds.",
           f"dimension {len(initial)}, error {error:.10f}, survival {survival:.10f}, "
           f"survival and every recipient changed {success:.10f}, "
           f"parity and repeated radius-two tests {joint:.10f}")

    def audit_fixed(matrix):
        U = expm(-1j*dt*work_block(matrix, h))
        vector = B
        for j in range(1, 2*n+1):
            vector = U @ vector
            wrong = slice(0, N) if j % 2 else slice(N, 2*N)
            vector[wrong] = 0.
        return np.linalg.norm(vector)**2

    bare = audit_fixed(fixed)
    frozen = audit_fixed(contacts[0])
    close(bare, (.75)**(2*n))
    close(frozen, .9779653170, 1e-8)
    check(frozen >= 1-bound**2-1e-10, "frozen comparison")
    report("T5  Permanent bonds alone give (3/4)^4. A frozen matching keeps high success.",
           f"permanent {bare:.10f}, frozen {frozen:.10f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true", help="print diagnostics on stderr")
    args = parser.parse_args()
    lines = []

    def report(label, detail=None):
        lines.append("PASS  " + label + "\n")
        if args.verbose and detail:
            print(label[:2], detail, file=sys.stderr)

    for test in (continuation, formation, fields, receivers, collection, witness, joint_dynamics):
        test(report)
    here = Path(__file__).resolve().parent
    reference = (here/"Paper" if (here/"Paper").is_dir() else here)/"reference.txt"
    expected = reference.read_text(encoding="ascii").splitlines(keepends=True)
    sys.stdout.writelines(lines)
    if expected != lines:
        sys.stderr.writelines(unified_diff(expected, lines, fromfile=str(reference), tofile="run"))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
