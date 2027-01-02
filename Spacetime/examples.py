"""Independent integer controls for FixedProbe and the phase lower bound."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod


def jump(x, slots):
    """Interchange the two names, only when the triple contains exactly two."""
    names = {x[i] for i in slots}
    if len(names) != 2:
        return x
    y = list(x)
    for i in slots:
        y[i] = sum(names) - x[i]
    return tuple(y)


def row(x, left, joint, a, b, s):
    # Implement the triples directly, with no change-of-role argument.
    right = ((4, 5, 6), (4, 6, 7), (5, 6, 7))
    out = Counter({x: 6*s + joint + a + b})
    for t in left + right:
        out[jump(x, t)] -= s
    for slots, rate in [((0, 1), joint), ((0,), a), ((1,), b)]:
        y = list(x)
        for i in slots:
            y[i], y[i+4] = y[i+4], y[i]
        out[tuple(y)] -= rate
    return {y: c for y, c in out.items() if c}


def moments(left, rates):
    # Each jump is involutive. Form all nonzero rows and check symmetry.
    matrix = {x: row(x, left, *rates) for x in product(range(4), repeat=8)}
    first = second = third = 0
    for x, r in matrix.items():
        assert sum(r.values()) == 0
        first += r.get(x, 0)
        for y, c in r.items():
            assert matrix[y][x] == c
            second += c*c
            third += c*sum(v*r.get(z, 0) for z, v in matrix[y].items())
    return first, second, third


def bond():
    R = ((0, 1, 2), (0, 1, 3), (0, 2, 3))
    S = ((0, 1, 2), (0, 2, 3), (1, 2, 3))
    for rates in ((1, 0, 0, 1), (2, 3, 5, 4), (0, 3, 5, 4)):
        j, _, _, s = rates
        r, t = moments(R, rates), moments(S, rates)
        if rates == (1, 0, 0, 1):
            assert r == (282624, 1611264, 10635360)
            assert t == (282624, 1611264, 10635648)
        assert r[:2] == t[:2]
        gap = Fraction(r[2]-t[2], 4**8)
        assert gap == Fraction(-9*j*s*s, 2048)
        print(f"J, a, b, s = {rates}    normalized cubic gap {gap}")


def interpolation():
    for m in (1, 2, 4, 8, 16, 32):
        nodes = [i*(i+1) for i in range(m+1)]
        weights = [prod(Fraction(nodes[m]-y, x-y) for y in nodes[:m] if x != y)
                   for x in nodes[:m]]
        assert sum(weights) == 1
        assert 1 + sum(map(abs, weights)) == comb(2*m, m)
    print("Interpolation weights checked through m = 32")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    interpolation()
    bond()
