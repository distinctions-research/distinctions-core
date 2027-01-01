"""Independent finite checks for A five-eighths bound for two repetitions.

Python 3.10+, standard library only. The analytic proof covers arbitrary
programs. These checks exercise its small combinatorial arguments.
"""
from collections import Counter
from itertools import combinations, permutations, product

G = range(4)
BOOL = tuple(product((0, 1), repeat=4))
maps = tuple(product(G, repeat=4))
linear = tuple((0, a, b, a ^ b) for a in G for b in G)
invertible = tuple(h for h in linear if len(set(h)) == 4)
identity = tuple(G)


def add(f, g):
    return tuple(i ^ j for i, j in zip(f, g))


def compose(f, g):
    return tuple(f[i] for i in g)


def example():
    zero = (0,) * 4
    # Low bit first. A swaps bits, B sends (a,b) to (b,a+b).
    A, B = (0, 2, 1, 3), (0, 2, 3, 1)
    for a, t in product(invertible, repeat=2):
        for b in linear:
            if compose(t, a) != compose(b, t):
                continue
            if compose(a, a) == compose(b, compose(b, b)):
                assert compose(a, b) == compose(b, a)
    assert compose(A, A) == identity
    residuals = (add(compose(A, A), compose(B, compose(B, B))),
                 add(A, B),
                 add(compose(A, add(compose(A, B), compose(B, A))),
                     identity))
    assert residuals == (zero, (0, 0, 2, 2), zero)
    assert sum(all(r[y] == 0 for r in residuals)
               for x, y, z in product(G, repeat=3)) == 32
    # 21 reference rules. Each symbol adds 21 binary rules after
    # deduplicating the two orders of each reference recovery.
    binary = 21 + (12 + 25) * (6 * 2 + 3 + 6) + 3 * 25
    ternary, unary = 25, 8
    f = binary + ternary + unary
    t = 2 * binary + 3 * ternary + unary
    assert (f, t, 3*t+4*f, 2*t+2*f-3) == (906, 1829, 9111, 5467)
    print('Example: no 2D solution, 32/64 witness, counts verified')


def cube():
    # Every surviving component is monochromatic for P.
    allowed = []
    for mask in range(256):
        todo = {v for v in range(8) if mask >> v & 1}
        ok = True
        while todo and ok:
            reached = {todo.pop()}
            stack = list(reached)
            while stack:
                i = stack.pop()
                for step in (1, 2, 4):
                    j = i ^ step
                    if j in todo:
                        todo.remove(j)
                        reached.add(j)
                        stack.append(j)
            ok = all(i ^ 7 not in reached for i in reached)
        if ok and mask.bit_count() > 4:
            allowed.append(mask)
    stars = {sum(1 << (j ^ i) for i in (0, 1, 2, 4, 7))
             for j in range(8)}
    assert set(allowed) == stars and len(stars) == 8
    for p in permutations(G):
        assert tuple(v ^ p[0] for v in p) in invertible
        for x, a, b, d in product(G, repeat=4):
            if d:
                assert p[x] ^ p[x ^ a] ^ p[x ^ b] ^ p[x ^ d ^ a ^ b]
    print('Cube: 256 subsets, eight large patterns, all ruled out')


def collisions():
    # Marked pair 0,1 for both row and column. Bits index 4*i+j.
    restrictions = [3 << (4*i) for i in G] + [17 << j for j in G]
    assert max(m.bit_count() for m in range(1 << 16)
               if all(m & s != s for s in restrictions)) == 10
    edges = tuple(combinations(G, 2))
    for mask in range(1, 64):
        marks = [set(e) for i, e in enumerate(edges) if mask >> i & 1]
        if not set.intersection(*marks):
            assert all(any(m <= set(triple) for m in marks)
                       for triple in combinations(G, 3))
    assert [(i, j) for i, j in product(range(1, 4), repeat=2)
            if i*j + (4-i)*(4-j) >= 9] == [(1, 1), (3, 3)]
    print('Collisions: all slices and all nonempty marked graphs checked')


def shifts():
    # For full root support, each binary coordinate in (1) has matching
    # linear slopes in the two shifts, even when the other maps vary.
    for f, g, h in product(BOOL, repeat=3):
        pairs = [(y, z, f[y] ^ g[z] ^ h[y ^ z]) for y, z in product(G, repeat=2)]
        weight = sum(b for y, z, b in pairs)
        for ones in range(5):
            count = weight * ones + (16-weight) * (4-ones)
            if count <= 40:
                continue
            possible = [(y, z) for y, z, b in pairs if (ones if b else 4-ones)]
            if all(len(set(row)) == 4 for row in zip(*possible)):
                assert sum(f) % 2 == sum(g) % 2 == 0
                assert len(set(add(f, g))) == 1
    # A 4x4 array minus a matching. Normalize the missing difference
    # and the sought sum to zero.
    varying = [p for p in maps if len(set(p)) > 1]
    assert max(sum(g[i] == h[j] for i in G for j in G if i != j)
               for g, h in product(varying, repeat=2)) == 8
    print('Shifts: all Boolean coordinates and deleted matching counts')


def exception():
    # Characterize (a,c) in Section 7 using full range of possible l.
    tested = 0
    for c in maps:
        if len(set(c)) == 1:
            continue
        for a in maps:
            counts = [min(3, a.count(v)) for v in c]
            assert sum(counts) <= 10
            if min(counts) > 0 and sum(counts) >= 9:
                assert Counter(a) == Counter(c)
                assert max(Counter(a).values()) == 3
                tested += 1
    assert tested == 192
    # Assume the reference injective, r=0 and majority c_0=0.
    # Enumerate even the exceptional twists that could obstruct (2).
    best = 0
    for H, tau, w, star, d in product(linear, G, G, G, (1, 2, 3)):
        size = 0
        u = (tau, 1, 2, 3)
        for z in G:
            ell = H[z] ^ (d if z == star else 0)
            # Bound the number of possible y values at fixed z.
            feasible = set()
            for y in G:
                s = u[y] ^ ell
                p = s ^ (d if s == w else 0)
                if y ^ H[z] == p:
                    feasible.add(s)
            size += 4 * min(3, len(feasible))
        best = max(best, size)
    assert best == 40
    print('Exceptional section: all multiplicities, all twists, max', best)


if __name__ == '__main__':
    example()
    cube()
    collisions()
    shifts()
    exception()
