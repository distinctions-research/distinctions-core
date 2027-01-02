"""Independent finite regressions for Switches, Crossover, OffsetVolume and AccessVolume.

Run with Python 3.9+ and assertions enabled. Counts and rates are exact. The
fixed graph is undirected. Its paths need not respect a contact schedule.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def forest(n, edges):
    """Detect cycles by joining connected components, without parity data."""
    component = list(range(n))
    for u, v in edges:
        a, b = component[u], component[v]
        if a == b:
            return False
        component = [a if c == b else c for c in component]
    return True


def sign(bit):
    return -1 if bit % 2 else 1


def switches():
    stats = Counter()
    for n in range(5):
        states = list(product((0, 1), repeat=n))
        # A common cubic Boolean background on every graph with at least 3 vertices.
        background = [sign(t[0] * t[1] * t[2]) if n >= 3 else 1 for t in states]
        for edges in subsets(tuple(combinations(range(n), 2))):
            stats["graphs"] += 1
            records = []
            for mask in subsets(edges):
                stats["masks"] += 1
                degree = Counter(v for edge in mask for v in edge)
                incidence = tuple(degree[v] % 2 for v in range(n))
                trace = []
                for t in states:
                    # Evaluate both quadratic phases, without the affine expansion.
                    before = sum(t[u] * t[v] for u, v in mask)
                    after = sum((1 - t[u]) * (1 - t[v]) for u, v in mask)
                    trace.append(sign(after - before))
                    assert trace[-1] == sign(len(mask) + sum(v * d for v, d in zip(t, incidence)))
                dressed = [s * b for s, b in zip(trace, background)]
                records.append((mask, incidence, trace, dressed))
            separates = True
            for (m, p, s, sb), (other, q, t, tb) in product(records, repeat=2):
                stats["ordered pairs"] += 1
                differences = [u * v for u, v in zip(s, t)]
                predicted = len(states) * sign(len(m) - len(other)) if p == q else 0
                assert sum(differences) == predicted, (n, edges, m, other)
                assert sum(u * v for u, v in zip(sb, tb)) == predicted, (n, edges, m, other)
                constant = len(set(differences)) == 1
                assert constant == (p == q)
                if m != other and constant:
                    separates = False
                if not m and len(other) == 3 and len(set().union(*other)) == 3:
                    assert constant and sum(differences) == -len(states)
                    stats["triangle collisions"] += 1
            assert separates == forest(n, edges), (n, edges)
            stats["forests"] += separates
    return stats


def check_map(D, stats):
    m = len(D)
    sites = range(m)
    offsets = [(D[y] - y) % m for y in sites]
    counts = Counter(offsets)
    K = len(counts)
    flat = len(set(counts.values())) == 1
    frequencies = [Fraction(c, m) for c in counts.values()]
    variance = sum((p - Fraction(1, K)) ** 2 for p in frequencies)
    stats["maps"] += 1
    stats["nonbijective"] += len(set(D)) != m
    stats["flat"] += flat
    rates, reciprocal_means = [], []
    for x in sites:
        # Direct recurrence counts of the translated pending partner over a lap.
        pending = [(D[(x - t) % m] + t) % m for t in sites]
        row = [Fraction(pending.count(z), 2 * m) for z in pending]
        for t, rate in enumerate(row):
            assert rate > 0 and rate == Fraction(counts[offsets[(x - t) % m]], 2 * m)
        mean = sum(row) / m
        reciprocal = sum(1 / rate for rate in row) / m
        assert mean == sum(p * p for p in frequencies) / 2
        assert variance == 2 * mean - Fraction(1, K)
        assert reciprocal == 2 * K
        assert 1 / mean <= reciprocal and (1 / mean == reciprocal) == flat
        assert (mean == Fraction(1, 2)) == (K == 1)
        assert (min(row) > Fraction(1, 4)) == (K == 1)
        rates.append(row)
        reciprocal_means.append(reciprocal)
        stats["site-phase rates"] += m

    for a in sites:
        # Exactly the transitive translations have the cycle hypothesis.
        if gcd(a, m) == 1:
            gaps = [next(g for g in range(1, m + 1)
                         if offsets[(y + g * a) % m] == offsets[y]) for y in sites]
            assert len({(y + a * gaps[y]) % m for y in sites}) == m
            assert sum(gaps) == m * K
            contacts = Fraction(sum(2 * g for g in gaps), m)
            assert all(v == contacts for v in reciprocal_means)
            stats["cycles"] += 1

        # Include every inverse edge, even for maps with multiple preimages.
        neighbors = [set() for _ in sites]
        for y in sites:
            for z in ((y + a) % m, D[y]):
                neighbors[y].add(z)
                neighbors[z].add(y)
        for center in sites:
            ball = {center}
            # No shortest simple path needs more than m - 1 steps.
            for r in sites:
                stats["balls"] += 1
                assert len(ball) <= (2 * r + 1) ** (K + 1), (D, a, center, r)
                k = 1
                while (2 * r + 1) ** k < len(ball):
                    # Search the actual phase rows independently at *every* site.
                    threshold = Fraction(1, 2 * k)
                    for x, row in enumerate(rates):
                        assert any(rate <= threshold for rate in row), (D, a, center, r, k, x)
                    stats[f"large balls k={k}"] += 1
                    k += 1
                ball |= {z for y in ball for z in neighbors[y]}


def average_vs_floor():
    """One shared hub on three work bits and one two-dimensional program.

    The processor on work word t and program bit b returns t and b with
    phase (-1)^(b*t[0]*t[2]). Keeping b in the environment makes this an
    isometry. The rarer second-edge request also supplies program 0.
    """
    D = [1, 0] + list(range(2, 10))
    offsets = [(v - i) % 10 for i, v in enumerate(D)]
    requests = {0: (0, 0), 1: (1, 0), 9: (0, 1)}

    def parity(a, b):
        return (a, b, a ^ b)

    assert len({parity(*v) for v in requests.values()}) == 3
    states = list(product((0, 1), repeat=3))
    scores = []
    for z in offsets:
        a, b = requests[z]
        program = a
        inner = Fraction(sum(
            sign(a * u * t + b * v * t) * sign(program * u * t)
            for u, v, t in states), len(states))
        scores.append(inner ** 2)
    average = sum(scores) / 10
    assert scores == [1] + [Fraction(1, 4)] + [1] * 8
    assert average == Fraction(37, 40)
    K = len(requests)
    # The collision factor for a uniform origin is 2 * mean crossover.
    factor = sum(Fraction(offsets.count(z), 10) ** 2 for z in requests)
    assert factor == Fraction(33, 50) and (2 * average - 1) ** 2 <= factor * 2
    # Supplying this average as a floor instead would require dimension > 2.
    assert K * (2 * average - 1) ** 2 == Fraction(867, 400) > 2
    assert K * (2 * Fraction(90825, 100000) - 1) ** 2 > 2
    print("Shared hub, two program states: mean fidelity", average, "floor", min(scores))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the regression assertions.")
    average_vs_floor()
    graphs = switches()
    assert graphs["graphs"] == 76 and graphs["triangle collisions"] > 0
    assert graphs["masks"] == 761 and graphs["ordered pairs"] == 15757
    stats = Counter()
    for m in range(1, 6):
        for D in product(range(m), repeat=m):
            check_map(D, stats)
    assert stats["maps"] == 3413 and stats["large balls k=1"] > 0

    # At m <= 5 no radius can beat the quadratic ceiling. A ten-site star
    # with one altered edge exercises k=2 and nonflat frequencies directly.
    witness = Counter()
    check_map((0, 1) + (0,) * 8, witness)
    assert witness["large balls k=2"] > 0 and not witness["flat"]
    print("Simple graphs n=0..4:", dict(graphs))
    print("All maps on Z/m, m=1..5:", dict(stats))
    print("Additional ten-site k=2 witness:", dict(witness))
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
