"""Independent integer tests of the comparison and population results."""
from itertools import combinations, product
from collections import Counter


def add(*vs):
    return tuple(map(sum, zip(*vs)))


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def index(v):
    a, b, c, d = v
    half, remainder = divmod(sum(v), 2)
    assert remainder == 0
    return a+b, a, half-d, half


def outer(u, v):
    return tuple(a*b for a in index(u) for b in index(v))


def masks(tests):
    return [sum((x % 2) << i for i, x in enumerate(outer(u, v))) for u, v in tests]


def det(A):
    if not A:
        return 1
    # Sparse expansion, pivot in the sparsest row.
    k = min(range(len(A)), key=lambda i: sum(bool(t) for t in A[i]))
    return sum((-1)**(k+j)*x*det([row[:j]+row[j+1:] for i, row in enumerate(A) if i != k])
               for j, x in enumerate(A[k]) if x)


roots = [v for v in product((-1, 0, 1), repeat=4) if dot(v, v) == 2]
c, x, y, z = (0, 1, -1, 0), (1, -1, 0, 0), (0, 0, 1, -1), (0, 0, 1, 1)
basis = c, x, y, z


def comparison():
    top = add(c, c, x, y, z)
    cycle = [(x, y), (y, z), (z, x)]
    tests = [(u, v) for u in (x, y, z) for v in (x, y, z) if u != v]
    tests += [(c, add(c, u, v)) for u, v in cycle]
    tests += [(add(c, u), add(c, v)) for u, v in cycle]
    tests += [(u, top) for u in (x, y, z)]
    neutral = {(u, v) for u in roots for v in roots if dot(u, v) == 0}
    assert len(neutral) == 144 and len(set(tests)) == 15 and set(tests) <= neutral
    M = [outer(u, v) for u, v in tests]
    gram = tuple(dot(u, v) for u in basis for v in basis)
    assert all(dot(row, gram) == 0 for row in M)
    minor = det([row[:1]+row[2:] for row in M])
    assert abs(minor) == 1
    rows = masks(tests)
    codes = {sum(((r & a).bit_count() % 2) << j for j, r in enumerate(rows))
             for a in range(1 << 16) if not a & 2}
    assert len(codes) == 1 << 15
    print(f'Ordered neutral pairs {len(neutral)}, chosen {len(tests)}, determinant {minor}, '
          f'Boolean transcripts {len(codes)}')


def turn(v):
    a, b, c, d = v
    assert sum(v) % 2 == 0
    return ((a+c-b+d)//2, (b+d+a-c)//2, (a+c+b-d)//2, (b+d-a+c)//2)


def states(n):
    for i, j, k, l in product(range(n), repeat=4):
        yield (j, i-j, k+l-i, l-k)


def local(n):
    codes = set()
    profile_blind = []
    first_blind = []
    for v in states(n):
        a, b, c, d = v
        p = turn(v)
        q = turn(p)
        assert turn(turn(q)) == v and q == (c, d, a, b)
        codes.add(tuple(t % n for t in (a, b-c, c-d, p[0])))
        if not any(dot(v, r) % n for r in roots):
            profile_blind.append(v)
        if not any(t % n for t in (a, p[0], q[0])):
            first_blind.append(v)
    assert len(codes) == n**4 and len(profile_blind) == 4 and len(first_blind) == n
    misses = Counter()
    for r in roots:
        k = sum(dot(v, r) % n == 0 for v in first_blind)
        assert k == {1: 1, 0: n, 2: 2}[abs(r[1]+r[3])]
        misses[k] += 1
    print(f'N={n}, lifted classes {len(codes)}, invisible to all comparisons {len(profile_blind)}, '
          f'after three readings {len(first_blind)}, residual size per probe {dict(sorted(misses.items()))}')


def population(n=4, size=4):
    # Axis shifts are exactly the n residual classes per site, by local().
    # Enumerate every simple graph and every choice of no, weak or full test.
    pairs = list(combinations(range(size), 2))
    trials = passed = 0
    for flags in product((0, 1), repeat=len(pairs)):
        edges = [e for e, flag in zip(pairs, flags) if flag]
        candidates = []
        for ts in product(range(n), repeat=size):
            if not any(ts):
                continue
            if all((ts[i]+ts[j]) % 2 == 0 and
                   (2*turn((0, ts[i], 0, ts[j]))[0]) % n == 0 for i, j in edges):
                candidates.append(ts)
        for tests in product((None, z, (0, 1, 0, 1)), repeat=size):
            trials += 1
            covered = {i for i, r in enumerate(tests) if r == z}
            for _ in range(size):
                for i, j in edges:
                    if i in covered or j in covered:
                        covered.update((i, j))
            ambiguous = any(all(r is None or dot((0, t, 0, t), r) % n == 0
                                for r, t in zip(tests, ts)) for ts in candidates)
            assert ambiguous == (len(covered) < size)
            passed += not ambiguous
    print(f'{trials} labeled networks and reader choices, {passed} resolve every site')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute.")
    comparison()
    for period in (2, 4, 6, 8, 10, 12):
        local(period)
    population()

