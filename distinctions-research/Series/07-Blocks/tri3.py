"""Finite checks of the triple threshold. Python 3.10+, standard library.

Checks small signed incidence systems and explicit active, onto task pairs.
The cores here contain all pairs so that the tag arithmetic can be tested
without the asymptotic packing construction. No finite test infers a rate.
"""
from itertools import combinations
from math import comb
from collections import Counter


def bit(tag, label):
    return (tag & label).bit_count() % 2


def local_family(bits, alpha, labels, s, masks):
    """Return easy and hard lists as (column, tag), plus unmasked local cores."""
    start = labels.index(alpha) * s
    units = [1 << (start + i) for i in range(s)]
    full = sum(units)
    R = (s-1)//2
    assert R*(s-2) == comb(s, 2)-(s-1)
    low, high, exposed = [], [], []

    def extend(tag, easy, hard, gap):
        assert len(easy) == len(hard)
        for e in units:
            delta = sum(bool(c & e) for c in easy)-sum(bool(c & e) for c in hard)
            assert delta == gap
        outside = masks[tag] & ~full
        low.extend((outside | c, tag) for c in easy)
        high.extend((outside | c, tag) for c in hard)

    if bits == 2:
        # One independent group per bit. Each local core is all unordered pairs.
        tag = masks.index(full)
        x = (s-2)*R-1
        easy = [full ^ u for u in units]*R + units*(s-R-2)
        core = [u | v for u, v in combinations(units, 2)]
        hard = [full]*x + core
        assert len(easy) == len(hard)
        low = [(c, tag if c.bit_count() > 1 else 0) for c in easy]
        high = [(c, tag if c == full else 0) for c in hard]
        return low, high, core

    m = len(labels)
    active = [u for u in range(2*m) if bit(u, alpha) and u != 1]
    inactive = [u for u in range(2*m) if not bit(u, alpha)]
    T, K = (R+1)//(m-1), 2*(R+1)//m
    assert 0 < T < K <= R
    assert (m-1)*T == R+1 and m*K == 2*(R+1)
    differences = [0]*(2*m)
    for i, u in enumerate(active):
        z = (2*R+1+i)//(m-1)
        assert z > T
        easy = [full ^ e for e in units]*(z-T)
        hard = [0]*z + [full]*(len(easy)-z)
        extend(u, easy, hard, T)
        differences[u] = T

    # Cyclic distances 1,...,R cover each pair exactly once. Assign K
    # distances to tag zero for excess s*K. Other tags share the remainder.
    parts = {u: [] for u in inactive}
    for dist in range(1, R+1):
        u = 0 if dist <= K else inactive[1+(dist-K-1) % (m-1)]
        parts[u].extend(v | units[(i+dist) % s] for i, v in enumerate(units))
    assert len(parts[0]) == s*K
    for u, hard in parts.items():
        exposed.extend(hard)
        gap = K if u == 0 else K-T
        easy = []
        for e in units:
            count = sum(bool(c & e) for c in hard)-gap
            hard.extend([e]*max(0, -count))
            easy.extend([e]*max(0, count))
        if u == 0:
            assert len(easy) == len(hard)
        easy.extend([0]*max(0, len(hard)-len(easy)))
        hard.extend([0]*max(0, len(easy)-len(hard)))
        extend(u, easy, hard, -gap)
        differences[u] = -gap

    assert sum(differences) == 0
    for beta in labels:
        if beta != alpha:
            assert sum(differences[u] for u in range(2*m) if bit(beta, u)) == 0
    assert len(exposed) == len(set(exposed)) == comb(s, 2)
    return low, high, exposed


def check_tasks(bits):
    """Check all one-, two- and three-row moments by exact integer bitsets."""
    m = 1 << (bits-1)
    labels = list(range(1, 2*m, 2))
    s = 7 if bits == 2 else 2*m*(m-1)-1
    d = s*m
    full = (1 << d)-1
    masks = [sum(((1 << s)-1) << (s*i) for i, label in enumerate(labels)
                 if bit(tag, label)) for tag in range(2*m)]
    low, high = [], []
    for a in labels:
        easy, hard, core = local_family(bits, a, labels, s, masks)
        revealed = Counter(c ^ masks[tag] for c, tag in hard)
        assert all(revealed[c] for c in core)
        assert len(core) == comb(s, 2)
        low.extend(easy)
        high.extend(hard)
    assert len(low) == len(high)
    for task in (low, high):
        task.extend((1 << i, 0) for i in range(d))
        assert all(0 < c < full for c, _ in task)
        task.extend([(c ^ full, tag ^ 1) for c, tag in task])
        assert all(c for c, _ in task)
        assert all((1 << i, 0) in task for i in range(d))
    assert all((c ^ masks[tag]).bit_count() <= 1 for c, tag in low)

    def rows(task):
        return [sum(1 << j for j, (c, _) in enumerate(task) if c >> i & 1)
                for i in range(d)]

    a, b = rows(low), rows(high)
    count = 0
    for k in (1, 2, 3):
        for indices in combinations(range(d), k):
            x = y = 0
            for i in indices:
                x ^= a[i]
                y ^= b[i]
            assert x.bit_count() == y.bit_count()
            count += 1
    print(f"b={bits}: d={d}, D={len(low)}, {count} nonempty row sets")


def check_line(q):
    """Two affine planes share their q+1 points at infinity.

    This synthetic signed incidence example exercises the e=(1,1,2)
    branch of the proof. It is not a communication lower bound.
    """
    A = list(range(q*q))
    B = list(range(q*q, 2*q*q))
    C = list(range(2*q*q, 2*q*q+q+1))
    groups = [A, B, C]
    label = {i: g for g, group in enumerate(groups) for i in group}
    supports = [set() for _ in label]
    columns, signs = [], []

    def add_twice(block, side):
        for z in (1, -1):
            for i in block:
                supports[i].add(len(columns))
            columns.append(frozenset(block))
            signs.append((z, 1, z) if side == 0 else (1, z, z))

    for side, group in enumerate((A, B)):
        for slope in range(q):
            for intercept in range(q):
                add_twice([group[x*q+(slope*x+intercept) % q] for x in range(q)]
                          + [C[slope]], side)
        for x in range(q):
            add_twice(group[x*q:(x+1)*q] + [C[q]], side)
        add_twice(C, side)

    e = [1, 1, 2]
    cross = {(0, 1): 0, (0, 2): 2, (1, 2): 2}
    for i, j in combinations(range(len(label)), 2):
        g, h = label[i], label[j]
        both = supports[i] & supports[j]
        assert len(both) == (2*e[g] if g == h else cross[g, h])
        for group in (g, h):
            assert sum(signs[c][group] for c in both) == 0
        if g != h and both:
            c, other = both
            assert columns[c] == columns[other]
    count = 0
    for i, j, k in combinations(range(len(label)), 3):
        common = supports[i] & supports[j] & supports[k]
        if len({label[i], label[j], label[k]}) == 3:
            assert not common
            assert sum(len(supports[u] & supports[v])
                       for u, v in combinations((i, j, k), 2)) == sum(e)
        else:
            for group in {label[i], label[j], label[k]}:
                assert sum(signs[c][group] for c in common) == 0
        count += 1
    print(f"Signed incidence q={q}: {len(columns)} columns, {count} triples")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for bits in (2, 3):
        check_tasks(bits)
    for q in (3, 5, 7):
        check_line(q)
