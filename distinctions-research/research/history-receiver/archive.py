"""Finite checks for archive. Run with Python 3 and NumPy."""

from collections import deque
from itertools import product
from math import ceil, e, exp, log, log2, sqrt

import numpy as np


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def all_words(d, n):
    return list(product(range(d), repeat=n))


def clearing_checks():
    """Check unitary pairs on a cutoff and matrix units on common valid ranges."""
    counts = []
    for d, depth in ((2, 6), (3, 4)):
        words = [w for n in range(depth + 1) for w in all_words(d, n)]
        short = [w for w in words if len(w) < depth]
        gaps = [1.5 + 0.25 * i for i in range(d)]
        s = sum(exp(-c) for c in gaps)
        require(s < 1, "Gibbs convergence")
        energy = {w: sum(gaps[i] for i in w) for w in words}
        partition = sum(exp(-x) for x in energy.values())
        require(abs(partition - (1 - s ** (depth + 1)) / (1 - s)) < 1e-12,
                "truncated word partition")
        blank = -1
        # The unpaired upper boundary is fixed in this finite approximation.
        pairs = {(i, w): (blank, (i,) + w) for i in range(d) for w in short}
        swap = {**pairs, **{b: a for a, b in pairs.items()}}
        for i in range(-1, d):
            for w in words:
                state = i, w
                j, v = swap.get(state, state)
                require(swap.get((j, v), (j, v)) == state, "involution")
                before = energy[w] + (gaps[i] if i != blank else 0)
                after = energy[v] + (gaps[j] if j != blank else 0)
                require(before == after, "exact bare energy conservation")
        basis = {w: k for k, w in enumerate(words)}
        shifts = []
        for i in range(d):
            v = np.zeros((len(words), len(words)), dtype=np.int64)
            for w in short:
                v[basis[(i,) + w], basis[w]] = 1
            shifts.append(v)
        proj = np.diag([int(len(w) < depth) for w in words])
        for i, v in enumerate(shifts):
            for j, u in enumerate(shifts):
                require(np.array_equal(v.T @ u, int(i == j) * proj), "row isometry")
        # Test B_ab^(age) on all depths, including the deepest retained layer.
        for a in range(d):
            for b in range(d):
                op = shifts[a] @ shifts[b].T
                for age in range(depth):
                    target = np.zeros_like(op)
                    for w in words:
                        if len(w) > age and w[age] == b:
                            v = w[:age] + (a,) + w[age + 1:]
                            target[basis[v], basis[w]] = 1
                    require(np.array_equal(op, target), "age matrix unit")
                    op = sum(v @ op @ v.T for v in shifts)
        counts.append((d, depth, len(words)))
    return counts


def lower_energy(levels, scale, perfect=False):
    """Integrate the sorted step quantile against the exact piecewise weights."""
    require(scale <= len(levels) + 1e-9, "capacity condition")
    u = np.minimum(np.arange(len(levels) + 1, dtype=float) / scale, 1)
    cumulative = u if perfect else 2 * np.sqrt(u) - u
    return float(np.diff(cumulative) @ levels)


def random_code_checks():
    """Exercise the mixed-state POVM and tail estimates with noncommuting data."""
    rng = np.random.default_rng(20261229)
    trials = 0
    for dim in (3, 6, 9):
        for size in (2, 4, 8, 16):
            for _ in range(12):
                def ginibre(shape):
                    return rng.normal(size=shape) + 1j * rng.normal(size=shape)

                # Each message has a random rank-two density matrix.
                u = ginibre((size, dim, 2))
                rho = u @ u.conj().transpose(0, 2, 1)
                rho /= np.trace(rho, axis1=1, axis2=2)[:, None, None]
                raw = rho + np.eye(dim) * 0.001
                a, v = np.linalg.eigh(raw.sum(axis=0))
                inverse = (v / np.sqrt(a)) @ v.conj().T
                povm = inverse @ raw @ inverse
                require(np.allclose(povm.sum(axis=0), np.eye(dim)), "POVM")
                success = np.trace(povm @ rho, axis1=1, axis2=2).real.mean()
                levels = np.sort(rng.exponential(1.2, dim))
                occupation = np.diag(rho.mean(axis=0)).real
                energy = occupation @ levels
                for rank in range(dim + 1):
                    tail = max(0.0, occupation[rank:].sum())
                    require(sqrt(success) <= sqrt(rank / size) + sqrt(tail) + 1e-10,
                            "success versus energy cutoff")
                require(energy / success + 1e-10 >= lower_energy(levels, success * size),
                        "noisy quantile lower bound")
                trials += 1
    return trials


def spectral_checks():
    """Use a single spectrum for many lengths, reusing its lowest levels."""
    rng = np.random.default_rng(72435)
    cases = 0
    for d in (2, 3, 5):
        length = {2: 14, 3: 9, 5: 6}[d]
        dim = d ** length
        for slope in (0.01, 0.8, 1.0, 1.9, 5.3):
            levels = np.sort(slope * np.log1p(np.arange(dim)) + rng.random(dim))
            gibbs = np.exp(-levels).sum()
            for p in (0.13, 0.63, 0.96, 1.0):
                quantity = 0.0
                for n in range(length + 1):
                    scale = p * d**n
                    mean = lower_energy(levels, scale, perfect=p == 1)
                    if p == 1:
                        require(abs(mean - levels[:d**n].mean()) < 1e-8,
                                "sorted perfect-code lower bound")
                    quantity += scale * exp(-mean)
                constant = e / (1 - 1 / d) if p == 1 else e**3 / (1 - 1 / sqrt(d))
                require(quantity <= constant * gibbs + 1e-8, "summed spectral bound")
                cases += 1
    return cases


def routing_checks():
    """Shortest path and explicit algorithm for every target through 512 letters."""
    targets = 0
    for n in range(1, 513):
        swap = [j ^ 1 if (j ^ 1) < n else j for j in range(n)]
        shuffle = [j // 2 + (j % 2) * ((n + 1) // 2) for j in range(n)]
        rotate = [(j + 1) % n for j in range(n)]
        reverse = [(j - 1) % n for j in range(n)]

        def radius(commands):
            parents = [[] for _ in range(n)]
            for perm in commands:
                require(sorted(perm) == list(range(n)), "permutation")
                for j, k in enumerate(perm):
                    parents[k].append(j)
            queue = deque([0])
            dist = {0: 0}
            while queue:
                dest = queue.popleft()
                for source in parents[dest]:
                    if source not in dist:
                        dist[source] = 1 + dist[dest]
                        queue.append(source)
            require(len(dist) == n, "every target reachable")
            return max(dist.values())

        require(radius((rotate, reverse)) == n // 2, "cycle radius")
        fast = radius((swap, shuffle))
        require(2 ** (fast + 1) - 1 >= n, "finite word counting")
        require(fast <= 2 * ceil(log2(n)), "shuffle radius")
        for j in range(n):
            target = j
            moves = 0
            while target:
                before = target
                if target % 2:
                    target = swap[target]
                    moves += 1
                target = shuffle[target]
                moves += 1
                require(target == before // 2, "target halving")
            require(moves <= 2 * ceil(log2(n)), "explicit routing bound")
            targets += 1
    return targets


def request_checks():
    """Optimize the binary readout for each word and check every spectral cutoff."""
    rng = np.random.default_rng(1429)
    count = 0
    for n in range(1, 9):
        signs = 2 * np.array(all_words(2, n), dtype=float) - 1
        for dim in range(1, 9):
            for rank in (1, 2):
                vectors = rng.normal(size=(n, dim, rank)) + 1j * rng.normal(size=(n, dim, rank))
                tau = vectors @ vectors.conj().transpose(0, 2, 1)
                tau /= np.trace(tau, axis1=1, axis2=2)[:, None, None]
                delta = np.einsum("ij,jkl->ikl", signs, tau)
                # Helstrom readout on the request, given an ideal word archive.
                theta = np.abs(np.linalg.eigvalsh(delta)).sum(axis=1).mean() / n
                require(dim + 1e-10 >= n * theta**2, "request dimension")
                occupancy = np.diag(tau.mean(axis=0)).real
                levels = np.sort(rng.exponential(1.0, dim))
                scale = n * theta**2 / 2
                for k in range(dim + 1):
                    tail = occupancy[k:].sum()
                    require(tail + 1e-10 >= theta - sqrt(2 * k / n), "request tail")
                u = np.minimum(np.arange(dim + 1, dtype=float) / scale, 1)
                lower = np.diff(np.sqrt(u)) @ levels
                require(occupancy @ levels + 1e-10 >= theta * lower, "request energy")
                count += 1
    return count


if __name__ == "__main__":
    print("Clearing checks (alphabet, depth, words)", clearing_checks())
    print("Mixed-state decoding trials", random_code_checks())
    print("Summed spectral cases", spectral_checks())
    print("Routing targets", routing_checks())
    print("Binary request ensembles", request_checks())
    print("All finite archive checks passed.")
