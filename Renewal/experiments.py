"""Small exhaustive checks independent of the Lean functions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def counts(edges, mask, pinned):
    active = [e for i, e in enumerate(edges) if mask >> i & 1]
    used = {x for e in active for x in e}
    marked = [s for s in product((1, -1), repeat=4)
              if all(s[x] == 1 for x in pinned) and all(s[i] == s[j] for i, j in active)]
    physical = [s for s in marked if all(s[x] == 1 for x in set(range(4)) - used)]
    root = list(range(4))
    for i, j in active:
        a, b = root[i], root[j]
        root = [a if x == b else x for x in root]
    anchors = {root[i] for i in pinned}
    assert len(marked) == 2**len(set(root) - anchors)
    assert len(physical) == 2**len({root[i] for i in used} - anchors)
    for i, j in edges:
        for states in (marked, physical):
            current = sum(s[i] for s in states if (i, j) in active)
            assert current == len(states) * ((i, j) in active and root[i] in anchors)
        if not pinned:
            assert sum(s[i]*s[j] for s in physical if {i, j} <= used) == (
                len(physical) * (root[i] == root[j]))
    return len(marked), len(physical)


def supports():
    edges = list(combinations(range(4), 2))
    for pin in (set(), {0}, {0, 3}):
        for mask in range(64):
            counts(edges, mask, pin)
    # Generate all upward sets by closing principal upsets under union.
    masks = range(32)
    events = {frozenset()}
    for m in masks:
        upper = frozenset(s for s in masks if s & m == m)
        events |= {event | upper for event in events}
    assert len(events) == 7581
    trials = 0
    for pin in (set(), {0}, {0, 3}):
        rows = [counts(edges[:5], m, pin) for m in masks]
        for off, on in ((1, 1), (3, 2), (1, 3)):
            scale = [on**k * off**(5-k) for k in (bin(m).count('1') for m in masks)]
            marked, physical = ([rows[m][i] * scale[m] for m in masks] for i in (0, 1))
            a, b = sum(marked), sum(physical)
            for ev in events:
                assert sum(marked[m] for m in ev) * b <= sum(physical[m] for m in ev) * a
                trials += 1
    m, u = zip(*(counts(edges[:2], k, set()) for k in range(4)))
    assert u == (1, 2, 2, 2)
    both = Fraction(u[3], sum(u))
    assert both > Fraction(m[3], sum(m)) == Fraction(1, 9)
    assert both - Fraction(u[1]+u[3], sum(u))**2 == -Fraction(2, 49)
    return f'{trials} increasing-event comparisons, two-edge covariance -2/49'


def verdict():
    for n, expected in [(2, 0), (3, 6)]:
        choices = range(n)
        count = 0
        for rows in product(permutations(choices), repeat=n):
            if all(len({rows[p][(h-sign*p) % n] for p in choices}) == n
                   for h in choices for sign in (0, 1)):
                count += 1
        assert count == expected
    return 'compatible tables for 2 and 3 symbols: 0 and 6'

def path_test():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this test.")
    bits = (0, 1)
    stock = list(product(bits, repeat=4))

    def step(p, w):
        a, b, x, y = p
        i, j, c, v = w
        return ((a, b, x, v), (i, j ^ x ^ v, c ^ y, y))

    def back(p, t):
        a, b, x, v = p
        i, j, c, y = t
        return ((a, b, x, y), (i, j ^ v ^ x, c ^ y, v))

    def admits(p, w, mode):
        t = step(p, w)[1]
        return sum((-1)**(r+s) for r in (t[0], t[1] ^ mode)
                   for s in (p[2], t[2])) != 0

    paths = 0
    for p in stock:
        for w in stock:
            assert back(*step(p, w)) == (p, w)
            assert step(*back(p, w)) == (p, w)
        for mode in bits:
            options = [w for w in stock if admits(p, w, mode)]
            assert len(options) == 4
            assert {(w[0], w[0]^w[1]) for w in options} == set(product(bits, repeat=2))
            counts = dict.fromkeys(product(bits, repeat=3), 0)
            for seq in product(options, repeat=3):
                tip, path = p, []
                for w in seq:
                    assert admits(tip, w, mode)
                    prev, tip = step(tip, w)
                    path.append(prev)
                    assert tip[2:] == p[2:] and tip[0]^tip[1] == mode
                errors = tuple(w[0]^w[1] for w in seq)
                assert errors == tuple(mode ^ p[2] ^ prev[3] for prev in path)
                counts[errors] += 1
                for prev, w in zip(reversed(path), reversed(seq)):
                    tip, recovered = back(prev, tip)
                    assert recovered == w
                assert tip == p
                paths += 1
            assert set(counts.values()) == {8}

    def inspect(perm):
        assert sorted(perm) == list(range(12))
        fixed = sum(i == j for i, j in enumerate(perm))
        twice = sum(i == perm[j] for i, j in enumerate(perm))
        seen, lengths = set(), []
        for i in range(12):
            if i in seen:
                continue
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j = perm[j]
                length += 1
            assert i == j
            lengths.append(length)
        return fixed, twice, sum(1 if n % 2 else -1 for n in lengths)

    a = inspect([0,1,2,3,4,5,7,8,6,10,11,9])
    b = inspect([0,1,2,3,4,5,7,6,9,8,11,10])
    assert a == (6,6,8) and b == (6,12,3) and a[2]-b[2] == 5
    return f"256 inverse pairs, {paths} accepted paths, loop fixed counts 6/6 then 6/12, cycle gap 5"



def bank_test():
    """Test the exponentiated entropy balance using whole word counts."""
    edges = ((0, 1), (1, 2), (2, 3))
    reports = []
    for q in (2, 3):
        for positive in (False, True):
            left, right = Counter(), Counter()
            for levels in product(range(q), repeat=2 * len(edges)):
                u, y = levels[::2], levels[1::2]
                # Each vertex needs one common working end for all its edges.
                for vertex in range(4):
                    incident = [i for i, edge in enumerate(edges) if vertex in edge]
                    early = all(u[i] == 0 for i in incident)
                    late = all(y[i] == 0 for i in incident)
                    if not (early or late):
                        break
                    if positive and vertex in (0, 3) and not late:
                        break
                else:
                    left[u] += 1
                    right[y] += 1

            def totals(counts):
                energy = sum(c * sum(v != 0 for v in word) for word, c in counts.items())
                return energy, prod(c**c for c in counts.values())

            x, p = totals(left)
            y, r = totals(right)
            n = sum(left.values())
            assert n == sum(right.values()) and n > 0
            assert q**(q*x) * p**(q-1) == q**(q*y) * r**(q-1)
            if positive:
                assert x > y and p < r
            else:
                assert x == y and left == right
            reports.append(f"q={q} {'pinned' if positive else 'free'} J={(x-y)}/{n}")
    return "Entropy-current passed, " + ", ".join(reports)


def experiments():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    return "\n".join(check() for check in (path_test, verdict, bank_test, supports))


if __name__ == "__main__":
    print(experiments())
