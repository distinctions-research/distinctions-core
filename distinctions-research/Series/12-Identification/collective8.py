"""Finite cross-checks for Identifying collective exchange costs. No dependencies."""
from functools import lru_cache
from itertools import combinations, product
from math import comb


def layers(n, k, hidden=None, path_price=None):
    """Direct partition optimizer, without star/top or response formulas."""
    tree = path_price is not None
    width = n * (1 + tree)
    full = frozenset(range(n, width))
    if tree:
        edges = [(i, n+i, 1) for i in range(n)]
        edges += [(n+i, n+i+1, path_price) for i in range(n-1)]
    else:
        edges = [(i, j, 1) for i, j in combinations(range(n), 2)]
    choices = [[] for _ in range(width)]
    for mask in range(1, 1 << width):
        s = frozenset(i for i in range(width) if (mask >> i) & 1)
        if len(s - full) > k or (hidden is not None and s == hidden | full):
            continue
        cost = sum(w for i, j, w in edges if i in s or j in s)
        for i in s:
            choices[i].append((s, cost))

    @lru_cache(None)
    def price(a):
        if not any(a):
            return 0
        i = a.index(max(a))
        best = float('inf')
        for s, cost in choices[i]:
            if all(a[j] for j in s):
                b = list(a)
                for j in s:
                    b[j] -= 1
                best = min(best, cost + price(tuple(b)))
        return best

    return price


def vector(n, fam, t):
    return tuple(sum(x for s, x in zip(fam, t) if i in s) for i in range(n))


def clique(fam, k):
    return all(len(x & y) == k-1 for x, y in combinations(fam, 2))


def oracle():
    verified = weighted = sparse = 0
    for n in range(3, 6):
        for k in range(2, n):
            vertices = list(map(frozenset, combinations(range(n), k)))
            prices = [layers(n, k, h) for h in [None] + vertices]
            for a in product(range(4), repeat=n):
                p = prices[0](a)
                changes = [f(a)-p for f in prices[1:]]
                detected = [s for s, x in zip(vertices, changes) if x]
                assert min(changes) >= 0 and clique(detected, k)
                assert k*sum(changes) <= (k-1)*sum(a)
                assert k*len(detected) <= sum(a)
                verified += 1

            for r in range(1, max(k+1, n-k+1)+1):
                for c in combinations(vertices, r):
                    if not clique(c, k):
                        continue
                    weights = [(1,)*r]
                    if r < 3 or n <= 4:
                        weights += [tuple(range(1, r+1))]
                    if r == 1:
                        weights += [(s,) for s in range(2, 8)]
                    for t in weights:
                        a = vector(n, c, t)
                        for s, f in zip(vertices, prices[1:]):
                            z = t[c.index(s)] if s in c else 0
                            q, u = divmod(k*z, k-1)
                            assert 2*(f(a)-prices[0](a)) == q*(k-1)+u*(k-u)
                            weighted += 1
            if n == 3 or (n, k) == (4, 3):
                for cost in [1, k+1]:
                    bp = layers(n, k, None, cost)
                    hp = layers(n, k, vertices[0], cost)
                    for r in [1, 2, 3]:
                        for t in product(range(1, 4), repeat=r):
                            if sum(t) > (4 if n == 3 else 3):
                                continue
                            a = vector(n, vertices[:r], t) + (sum(t),)*n
                            delta = hp(a)-bp(a)
                            assert delta <= t[0] <= (k+1)*delta
                            assert cost == 1 or delta == t[0]
                            sparse += 1
    print("Diagonal workloads, weighted alternatives, tree comparisons:",
          verified, weighted, sparse)


def test_depth(n):
    # Sparse-grid connector depth. Every paid visit has an arriving
    # connector and the final visit has a departing connector.
    left, right = set(), set()
    for i in range(n):
        (left if i % 2 else right).add((i, 'base'))
        (right if i % 2 else left).add((i, 'leaf'))
    order = lambda v: (v[0] % 3, v)
    lab = sorted(left, key=order) + sorted(right, key=order)
    edges = [(lab.index((i,'base')), lab.index((i,'leaf'))) for i in range(n)]
    edges += [(lab.index((i,'base')), lab.index((i+1,'base'))) for i in range(n-1)]
    edges = [tuple(sorted(edge)) for edge in edges]
    depth = {}
    for i, j in sorted(edges, key=lambda e: (e[0], -e[1])):
        d = max((v for (p, q), v in depth.items() if p == i or q == j), default=0)
        depth[(i, j)] = d + 1
    return 2*max(depth.values())+1


def colors(k):
    n = 2*k
    seen = set()
    partitions = [set() for _ in range(n)]
    count = 0
    for pos in combinations(range(n), k-1):
        s = sum(1 << i for i in pos)
        # A lexicographically earlier neighbor differs in one lowered entry.
        greedy = not any((s ^ (1 << i) ^ (1 << j)) in seen
                         for i in pos for j in range(i) if j not in pos)
        raw = correction = 0
        for i in pos:
            raw ^= i
        for i, j in combinations(pos, 2):
            d = j-i
            correction ^= 2*(d & -d)-1
        assert greedy == (raw == correction)
        if greedy:
            seen.add(s)
        for mask in range(n):
            if raw != (mask & correction):
                continue
            for i in range(n):
                if i not in pos:
                    v = s | (1 << i)
                    for u in [v, v ^ ((1 << n)-1)]:
                        assert u not in partitions[mask]
                        partitions[mask].add(u)
        count += 1
    assert 2*len(seen)*(k+1) == comb(n, k)
    assert all(len(p) == comb(n, k) for p in partitions)
    print("k, scanned, kept, Catalan, correction masks:", k, count, len(seen),
          2*len(seen), n)


if __name__ == "__main__":
    assert __debug__
    oracle()
    d = max(map(test_depth, range(3, 101)))
    assert d <= 11
    print("Max connector-inclusive depth, n=3..100:", d)
    for k in [2, 4, 8]:
        colors(k)
