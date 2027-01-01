"""Finite checks for the masked graph constructions. Standard library, Python 3.10+.

Each column is an integer with one bit per output row. Each raw variable
also has a tag, which records its contribution to the common message.
"""
from itertools import combinations
from math import comb


def rank(words):
    pivots = {}
    for x in words:
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def row_masks(columns, n):
    return [sum(1 << j for j, (x, _) in enumerate(columns) if x >> i & 1)
            for i in range(n)]


def check_views(low, high, n, order):
    """All sign moments including length determine every projected count."""
    assert len(low) == len(high)
    a, b = row_masks(low, n), row_masks(high, n)
    checked = 0
    for k in range(1, order+1):
        for rows in combinations(range(n), k):
            x = y = 0
            for i in rows:
                x ^= a[i]
                y ^= b[i]
            assert x.bit_count() == y.bit_count()
            checked += 1
    return checked


def check_graph(bits, order, g, chunks=1):
    assert order in (2, 3) and bits >= order-1 and g >= 3
    # Bit 0 is the first coordinate. Triples use only labels with this bit set.
    classes = [v for v in range(1 << bits) if order == 2 or v & 1]
    M, size = len(classes), chunks*g
    n = M*size
    units = [1 << i for i in range(n)]
    labels = [v for v in classes for _ in range(size)]
    masks = [sum(1 << i for i, v in enumerate(labels) if (v & u).bit_count() % 2)
             for u in range(1 << bits)]
    edges = [(i, j) for i, j in combinations(range(n), 2)
             if labels[i] != labels[j] and (i % size)//g == (j % size)//g]
    assert len(edges) == chunks*comb(M, 2)*g*g
    if order == 3:
        assert all(c ^ masks[u ^ 1] == (1 << n)-1 for u, c in enumerate(masks))

    # At the smallest alphabet sizes all tags are needed. Repeat edges to
    # make the number of zero columns an exact multiple of a repair block.
    repair = bits == order-1
    a = size-2 if order == 2 else n-4
    work = edges + [edges[0]]*((-len(edges)) % a) if repair else edges
    low, high, exposed = [], [], []
    for pos, (i, j) in enumerate(work):
        x, y = units[i], units[j]
        if repair:
            tags = list(range(1 << bits))
        else:
            tags = []
            for sign in range(2):
                tag = next(u for u, c in enumerate(masks)
                           if 2 < c.bit_count() < n
                           and ((c >> i) ^ (c >> j)) & 1 == sign)
                tags.append(tag)
                if order == 3:
                    tags.append(tag ^ 1)
        assert len(set(tags)) == 2*(order-1)
        for tag in tags:
            c = masks[tag]
            low.extend([(c ^ x, tag), (c ^ y, tag)])
            high.extend([(c, tag), (c ^ x ^ y, tag)])
        if pos < len(edges):
            # Freeze all but one input per edge. Subtracting its tag mask
            # must recover the plain edge column even after zero deletion.
            value, tag = high[-1]
            assert value and value ^ masks[tag] == x ^ y
            exposed.append(value ^ masks[tag])
    assert rank(exposed) == n-chunks
    check_views(low, high, n, order)

    removed = 0
    if repair:
        add_low, add_high = [], []
        if order == 2:
            S = masks[1]
            group = [x for x in units if x & S]
            assert S.bit_count() == size
            add_low = [(0, 0)]*a + [(S ^ x, 1) for x in group]
            add_high = [(S, 1)]*a + [(x, 0) for x in group]
        else:
            # Positive masks have equal group bits. Negative masks differ.
            for tag, c in enumerate(masks):
                plain = [(c, tag)]*a
                flips = [(c ^ x, tag) for x in units]
                positive = c.bit_count() in (0, n)
                add_low.extend(plain if positive else flips)
                add_high.extend(flips if positive else plain)
        check_views(add_low, add_high, n, order)
        assert sum(not c for c, _ in add_low) == a and all(c for c, _ in add_high)
        low.extend(add_low*(len(work)//a))
        high.extend(add_high*(len(work)//a))
        removed = sum(not c for c, _ in low)
        assert removed == len(work) == sum(not c for c, _ in high)
        low = [(c, u) for c, u in low if c]
        high = [(c, u) for c, u in high if c]

    local = [(x, 0) for x in units]
    low.extend(local)
    high.extend(local)
    assert all(c for c, _ in low) and all(c for c, _ in high)
    assert rank(c for c, _ in low) == rank(c for c, _ in high) == n
    # On each raw unit the low task uses the tag and at most one direct wire.
    assert all((c ^ masks[u]).bit_count() <= 1 for c, u in low)
    checked = check_views(low, high, n, order)
    if order == 2:
        # §10.2. Append a zero marker and the complementary list.
        def extend(side):
            full = (1 << (n+1))-1
            extra = [(c ^ full, tag) for c, tag in side]
            cols = side + extra
            assert all(c for c,_ in cols)
            assert rank(c for c,_ in cols) == n+1
            return cols
        check_views(extend(low), extend(high), n+1, 3)
    return checked, removed, len(edges)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    # A common triple of sign z permits no outside fourth point.
    from itertools import product
    assert not any(all(u+v+z == z for u,v in combinations(points,2))
                   for points in product((-1,1), repeat=3) for z in (-1,1))
    print("Pair-to-triple marker and all outsider sign assignments checked in this suite.")
    for order in (2, 3):
        for bits in range(order-1, 5):
            sizes = [(g, 1) for g in range(3, 9)] if bits == order-1 else [(3, 1)]
            if bits <= 3:
                sizes.append((3, 2))
            results = [check_graph(bits, order, g, chunks) for g, chunks in sizes]
            views, removed, edges = map(sum, zip(*results))
            print(f"Order {order}, b={bits}: {len(sizes)} tasks, {views} row sets, "
                  f"{edges} exposed edges, {removed} zeros removed per side")
