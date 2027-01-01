"""Finite checks for pooled broadcast bounds. Python 3.10+, stdlib only.

Each tested instance has two output bits and two input bits. Input ownership
may change between copies. Reader index 2 is the auxiliary group for unused
bits. All numeric comparisons below use exact integers.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import prod


def rank(words):
    basis = {}
    for w in words:
        while w:
            p = w.bit_length()
            if p not in basis:
                basis[p] = w
                break
            w ^= basis[p]
    return len(basis)


def transcript(owner, target, local, x):
    bit = (target[x] >> owner) & 1
    return 2*(local[owner] & x) + bit


def entropy_product(values):
    """For N samples, H = log N - log(product)/N."""
    return prod(k**k for k in Counter(values).values())


def one_instance(columns, owners):
    units = (1, 2, 0)
    local = [sum(1 << i for i in range(2) if owners[i] == j) for j in range(3)]
    target = [0, columns[0], columns[1], columns[0] ^ columns[1]]
    ell = min(rank([c ^ (units[o] if bit else 0)
                    for c, o, bit in zip(columns, owners, flips)])
              for flips in product(range(2), repeat=2))

    # Run the greedy selection in every priority order. Skipped groups
    # remain satisfied because the chosen space can only grow.
    best = 0
    for order in permutations(range(3)):
        space = []
        q = 0
        for i in order:
            before = space + [units[i]]
            after = before + [c for c, o in zip(columns, owners) if o == i]
            gain = rank(after)-rank(before)
            if gain:
                q += gain
                space = after
        assert all(rank(space+[units[o], c]) == rank(space+[units[o]])
                   for c, o in zip(columns, owners))
        assert ell <= rank(space) <= 2*q
        best = max(best, q)

    table = [[transcript(i, target, local, x) for x in range(4)] for i in range(3)]
    # Bases for every binary subspace of the two-bit input.
    bound = 0
    for basis in ((), (1,), (2,), (3,), (1, 2)):
        k = len(basis)
        dims = [rank(t[x] for x in basis) for t in table]
        private = [rank(x & u for x in basis) for u in local]
        assert sum(private) >= k
        assert 2-k+sum(dims)-sum(private) >= ell
        bound = max(bound, 2*k-sum(dims))
    assert bound <= 2-ell

    # Test 2H(X)-sum H(transcript_i) <= bound for every probability
    # law with denominator 6. This includes asymmetric and atomic laws.
    for sample in combinations_with_replacement(range(4), 6):
        lhs = prod(entropy_product(t[x] for x in sample) for t in table)
        rhs = 6**6 * 2**(6*bound) * entropy_product(sample)**2
        assert lhs <= rhs
    return target, local, ell, best, 2-bound


def pooled_counts(a, b):
    """Maximal single-message success counts for 0 and 1 errors in 4 bits.

    Enumerate every pooled table at the less informed reader. For each
    private state of the other reader optimize its answer independently.
    """
    local = [a[1][i] | (b[1][i] << 2) for i in range(2)]
    i, j = sorted((0, 1), key=lambda k: local[k].bit_count())
    masks = [sorted({x & u for x in range(16)}) for u in local]
    groups = [[] for _ in masks[j]]
    for x in range(16):
        y, z = a[0][x & 3], b[0][x >> 2]
        first = ((y >> i) & 1) | (((z >> i) & 1) << 1)
        second = ((y >> j) & 1) | (((z >> j) & 1) << 1)
        u, v = masks[i].index(x & local[i]), masks[j].index(x & local[j])
        groups[v].append((u, first, second))

    exact = one_error = 0
    for guess in product(range(4), repeat=len(masks[i])):
        n0 = n1 = 0
        for group in groups:
            good = [0]*4
            near = [0]*4
            for u, first, second in group:
                error = guess[u] ^ first
                if not error:
                    good[second] += 1
                elif error != 3:
                    near[second] += 1
            n0 += max(good)
            # At one error only the bitwise complement misses a good case.
            n1 += sum(good) + max(near[t]-good[t ^ 3] for t in range(4))
        exact = max(exact, n0)
        one_error = max(one_error, n1)
    return exact, one_error


def main():
    cases = [one_instance(c, o) for c in product(range(4), repeat=2)
             for o in product(range(3), repeat=2)]
    total = repeats = 0
    for i, a in enumerate(cases):
        for b in cases[i:]:
            exact, one_error = pooled_counts(a, b)
            power = a[4]+b[4]  # Retain the subspace bound before relaxing to ell.
            assert power >= a[2]+b[2]
            assert exact**2 * 2**power <= 16**2
            # 2^(4 h(1/4)) = 4^4 / 3^3.
            assert one_error**2 * 2**power * 3**3 <= 16**2 * 4**4
            total += 1
            if a == b:
                assert exact * 2**(2*a[3]) <= 16
                repeats += 1
    print(f"{len(cases)} instances, {6*len(cases)} greedy orders, "
          f"{84*len(cases)} entropy tests")
    print(f"{total} unordered pooled pairs including {repeats} identical pairs, "
          "exact and one-error optima checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
