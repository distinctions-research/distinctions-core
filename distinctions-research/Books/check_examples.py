"""Run with Python 3.10 or later. Small witnesses for chapters 1 through 9.

All checks use exact arithmetic on the displayed examples except the last
eigenvalue illustration. No training runs or asymptotic proofs are attempted.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod, sqrt


def lamps(flips):
    # Repeatedly split each class by where each permitted flip takes it.
    state = range(4)
    labels = [bool(x) for x in state]
    while True:
        rows = [(labels[x], *(labels[x ^ f] for f in flips)) for x in state]
        classes = list(dict.fromkeys(rows))
        if len(classes) == len(set(labels)):
            return [" ".join(f"{x:02b}" for x in state if rows[x] == r)
                    for r in classes]
        labels = [classes.index(r) for r in rows]


def switches():
    one, both = lamps([2]), lamps([2, 1])
    assert one == ["00", "01 11", "10"] and len(both) == 4
    bits = [(len(groups)**3 - 1).bit_length() for groups in (one, both)]
    assert bits == [5, 6]
    print("1  First flip only", one, "   Both flips", both)
    print("   Storage for three lamps", bits, "bits")


def parity(word, mask):
    return (word & mask).bit_count() % 2


def broadcast():
    # Low bit first. Each row of J is a mask of the inputs it adds.
    def J(x):
        return sum(parity(x, row) << i for i, row in enumerate([15, 7, 13, 11]))

    for x, y in product(range(16), repeat=2):
        message = J(x) ^ y
        assert message ^ y == J(x)
        assert J(message) ^ message ^ x ^ y == J(y)
    # At a fixed message each reader uses a function of just one bit.
    # Such functions are constants, the input or its complement.
    best = max(sum(J(x) == ((x & mask) ^ offset) for x in range(16))
               for mask, offset in product(range(16), repeat=2))
    assert best == 2
    print("2  Best one-copy coverage", best, "of 16. Paired code passed all 256 inputs.")


def panels():
    columns = list(product([-1, 1], repeat=4))
    prices = []
    for sign in [1, -1]:
        table = [u for u in columns if prod(u) == sign]
        for i in range(4):
            assert len({u[:i] + u[i+1:] for u in table}) == 8
        prices.append(20 + sum(F(abs(sum(u)), 8) for u in table))
    assert prices == [21, 22]
    print("3  Four names give prices", *prices, "   Fixed panel needs at least",
          f"{comb(100, 4):,}", "tests.")


# Each row lists the old profile followed by the parity masks asked there.
# Packed witness from Fifty.Data, expanded so the order can be read by eye.
PLAN = [
    (79, 1, 2, 197), (76, 91, 188), (6, 49, 214), (53, 95, 187),
    (117, 8, 33), (152, 12, 183), (204, 13, 198), (178, 13, 20),
    (215, 8, 193), (246, 9, 49), (129, 6, 25), (61, 3, 180),
    (189, 1, 32), (205, 1, 198), (139, 1, 14), (30, 2, 13),
    (248, 2, 201), (88, 4, 11), (92, 2, 33), (188, 1, 182),
    (207, 4, 66), (124, 16, 32), (38, 1, 10), (32, 1, 6),
    (10, 1, 48), (15, 2, 4), (147, 16, 129), (154, 16, 64),
    (9, 6), (228, 9), (85, 2), (218, 33), (83, 16), (67, 128),
    (131, 1), (234, 64), (170,)
]


def ranks(table):
    # One integer stores a column of evaluations. XOR eliminates a pivot.
    pivots = {}
    for degree in range(3):
        for indices in combinations(range(8), degree):
            mask = sum(1 << i for i in indices)
            col = sum(1 << i for i, x in enumerate(table) if x & mask == mask)
            while col:
                top = col.bit_length()
                if top not in pivots:
                    pivots[top] = col
                    break
                col ^= pivots[top]
        yield len(pivots)


def audits():
    easy = [x for x in range(256) if x.bit_count() <= 2]
    hard = [row[0] for row in PLAN]
    assert len(set(hard)) == 37
    assert list(ranks(easy)) == list(ranks(hard)) == [1, 9, 37]
    assert sum(x.bit_count() for x in easy) == 64
    for i, (x, *masks) in enumerate(PLAN):
        for y in hard[i+1:]:
            assert any(parity(x ^ y, m) for m in masks)
    assert sum(len(row) - 1 for row in PLAN) == 65
    # For each pair of independent parities, count all four answer classes.
    full = (1 << 37) - 1
    cols = [sum(parity(x, m) << i for i, x in enumerate(hard))
            for m in range(1, 256)]
    smallest = min((a & b).bit_count() for u, v in combinations(cols, 2)
                   for a in (u, full ^ u) for b in (v, full ^ v))
    assert smallest == 2
    print("   Both ranks 1, 9, 37. Parity prices 64 and 65. Smallest first pair class", smallest)


def lifetime(capacity, p):
    # d[i] = T[i] - T[i-1]. Start at the reflecting cap and work down.
    q = 1 - p
    d = [F(0)] * (capacity + 1)
    d[capacity] = 1 / q
    for i in reversed(range(1, capacity)):
        d[i] = (1 + p*d[i+1]) / q
    # The first encounter uses a fair guess. A loss costs one reserve unit.
    return 1 + (sum(d) + sum(d[:-1])) / 2


def reserves():
    for b in range(1, 25):
        assert lifetime(b, F(3, 4)) == 3*(3**b - 1) - 2*b - 1
        assert lifetime(b, F(1, 2)) == b*(b+1)
    print("4  At capacity 12, tracking gives", f"{int(lifetime(12, F(3, 4))):,}",
          "encounters. Independent wiring gives", lifetime(12, F(1, 2)))


def reports():
    # Probabilities in eighths, ordered 00, 01, 10, 11.
    p, q = [3, 1, 1, 3], [1, 3, 3, 1]

    def refill(groups):
        result = [None] * 4
        for group in groups:
            ratio = F(sum(p[i] for i in group), sum(q[i] for i in group))
            for i in group:
                result[i] = q[i] * ratio
        return result

    assert refill([(0, 3), (1, 2)]) == p
    assert refill([(0, 1), (2, 3)]) == q
    print("5  Refill from agreement restores P. Refill from the first bit gives Q.")


def geometry():
    # The top edge of a square has a boundary midpoint. In the unit disk
    # these two distinct unit directions have a strictly interior midpoint.
    def midpoint(u, v):
        return [F(a+b, 2) for a, b in zip(u, v)]

    edge = midpoint((-1, 1), (1, 1))
    chord = midpoint((1, 0), (0, 1))
    assert max(map(abs, edge)) == 1 and sum(t*t for t in chord) == F(1, 2)
    print("6  Square midpoint lies on the edge. Disk midpoint has squared radius 1/2.")

    # With second coordinate zero the qubit matrices are real.
    def rho(x, z):
        return [[(1+z)/2, x/2], [x/2, (1-z)/2]]

    n = (F(3, 5), F(4, 5))
    for x, z in [n, (-n[0], -n[1]), (F(1, 2), F(0))]:
        a, b = rho(x, z), rho(*n)
        trace = sum(a[i][j]*b[j][i] for i, j in product(range(2), repeat=2))
        assert trace == (1 + x*n[0] + z*n[1])/2
    print("7  Qubit trace agrees with the affine reading at both poles and an interior state.")


def orders():
    # Begin at 00 + 11, omitting the common factor 1/sqrt(2).
    # The output amplitudes below are ordered 10, 01.
    def switches(phase, flip_first):
        amplitudes = []
        for bit in (0, 1):
            at_phase = 1 - bit if flip_first else bit
            amplitudes.append(phase if at_phase else 1)
        return amplitudes

    for flip_first, sign in [(False, 1), (True, -1)]:
        a, b = switches(1j, flip_first)
        assert abs(a) == abs(b) == 1
        assert (-1j*b, 1j*a) == (sign*a, sign*b)
    assert switches(-1, False) == [-x for x in switches(-1, True)]
    print("8  Identical bit probabilities. The joint sign is +1 for XS and -1 for SX.")


def routes():
    def encode(x, m, y):
        return m, x, y

    def route(x, m, y):
        return x, y, m

    source = (1, 0, 0)
    assert route(*source)[2] == encode(*source)[2] == 0
    assert route(*encode(*source))[2] == 1
    print("9  Each operation alone reads zero. Together they deliver one.")
    # Use the determinant divided by the large eigenvalue to avoid cancellation.
    for n in [10, 100, 10000]:
        def low(q):
            trace = 1 + n*(1+q)
            return 2*n*q / (trace + sqrt(trace**2 - 4*n*q))
        print(f"   N = {n:5d}   phase rate difference {low(3)-low(1):.7f}   limit 0.25")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run with assertions enabled.")
    switches()
    broadcast()
    panels()
    audits()
    reserves()
    reports()
    geometry()
    orders()
    routes()
