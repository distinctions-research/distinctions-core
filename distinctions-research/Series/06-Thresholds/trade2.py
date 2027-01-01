"""Finite checks of the one-bit threshold and correction examples.

Standard library only. Tests finite incidence counts and identities. The
asymptotic existence of the sparse block families is proved in the text.
"""
from itertools import combinations
from math import comb


def block_check(t=17):
    """Keep reserved cyclic pairs free, then test every local target."""
    forbidden = set()
    for i in range(t):
        triple = sorted((i, (i + 1) % t, (i + 3) % t))
        forbidden.update(combinations(triple, 2))
    assert len(forbidden) == 3*t
    blocks = []
    used = forbidden.copy()
    for block in combinations(range(t), 4):
        pairs = set(combinations(block, 2))
        if not pairs & used:
            used.update(pairs)
            blocks.append(sum(1 << i for i in block))
    assert blocks
    worst = 0
    for target in range(1 << t):
        left = target
        pieces = []
        for mask in blocks:
            if mask & left == mask:
                left ^= mask
                pieces.append(mask)
        pieces.extend(1 << i for i in range(t) if left >> i & 1)
        assert sum(pieces) == target
        assert sum(b.bit_count() for b in pieces) == target.bit_count()
        worst = max(worst, len(pieces))
    print(f"Local packing: {len(blocks)} blocks, {2**t} targets, at most {worst} pieces")


def threshold_check():
    """Two affine levels, a cyclic decomposition and all pair counts."""
    t = 7
    p = t*t
    d = p*p
    # Elements u+t*v represent u+v*sqrt(3) over the field of order seven.
    assert 3 not in {i*i % t for i in range(t)}

    def affine(a, g, b):
        v, u = divmod(a, t)
        y, x = divmod(g, t)
        z, w = divmod(b, t)
        return (u*x + 3*v*y + w) % t + t*((u*y + v*x + z) % t)

    core = [tuple(g*p + affine(a, g, b) for g in range(p))
            for a in range(p) for b in range(p)]
    core.extend(tuple(start + g*t + (a*g+b) % t for g in range(t))
                for start in range(0, d, p) for a in range(t) for b in range(t))
    core.extend((i,) for i in range(d))
    # At t=7 the reserved triples use every pair of a local group.
    initial = sum(len(c)-1 for c in core) + (d//t)*comb(t, 2)
    replacements = (initial - (d-1)) % (d-2)
    for j in range(d):
        start, i = divmod(j, t)
        triple = tuple(sorted(start*t + (i + k) % t for k in (0, 1, 3)))
        if j < replacements:
            core.append(triple)
        else:
            core.extend(combinations(triple, 2))
    degrees = [0]*d
    pairs = [bytearray(j) for j in range(d)]
    for column in core:
        assert column
        for j in column:
            degrees[j] += 1
        for i, j in combinations(column, 2):
            pairs[j][i] += 1
    assert all(row.count(1) == j for j, row in enumerate(pairs))

    A = sum(degrees) - len(core)
    R, remainder = divmod(A-(d-1), d-2)
    x = A - d
    assert A == initial - replacements
    assert remainder == 0 and R > 0 and x > 0
    # Common full and omission columns are counted by multiplicity. These
    # formulas avoid materializing billions of repeated row-pair incidences.
    assert (d-2)*R == 1 + x
    easy_len, hard_len = d*R + d, len(core) + x + d
    for deg in degrees:
        low, high = (d-1)*R, deg+x
        extra_low, extra_high = max(0, high-low), max(0, low-high)
        assert low + extra_low == high + extra_high
        easy_len += extra_low
        hard_len += extra_high
    assert easy_len == hard_len
    print(f"Threshold: d={d}, D={easy_len}, {replacements} replacements, "
          f"{comb(d,2)} matched pairs")


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def correction_check(n, r):
    """Construct both lists explicitly and compare all pair views."""
    d = 2*n+r
    S = (1 << (n+r))-1
    y = [1 << i for i in range(n)]
    exceptional = [1 << (n+i) for i in range(r)]
    outside = [1 << (n+r+i) for i in range(n)]
    # Use one block of size r and one copy of each pair on the r rows.
    family = exceptional + [sum(exceptional)]
    family += [i | j for i, j in combinations(exceptional, 2)]
    A = sum(c.bit_count()-1 for c in family)
    m = n + A - r*(r-1)
    assert 0 <= m <= n
    F = n + m + (n+r-3)*r
    plain, toggled = family.copy(), []
    for i, yi in enumerate(y):
        plain.append(yi | outside[i])
        toggled.append(yi | outside[i])
        for j, pj in enumerate(exceptional):
            dest = toggled if i < m and j == i % r else plain
            dest.append(yi | pj)
    hard = plain + [c ^ S for c in toggled] + [S]*F
    easy = [v for t in outside for v in (t, t | S)]
    for bit in y+exceptional:
        ell = sum(bool(bit & c) for c in toggled)
        e = int(bit in exceptional)
        singles = sum(bool(bit & c) for c in plain) - e - r
        assert singles >= 0
        easy += [S ^ bit]*(ell-e+r) + [bit]*singles
    assert all(min(c.bit_count(), (c ^ S).bit_count()) <= 1 for c in easy)
    assert all(hard) and all(easy)
    assert len(hard) == len(easy)
    assert rank(hard) == rank(easy) == d

    def gram(columns):
        rows = [sum(1 << j for j, c in enumerate(columns) if c >> i & 1)
                for i in range(d)]
        return [(v & w).bit_count() for i, v in enumerate(rows) for w in rows[:i+1]]

    assert gram(hard) == gram(easy)
    print(f"Correction: n={n}, r={r}, d={d}, D={len(hard)}, {comb(d,2)} matched pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    block_check()
    threshold_check()
    for r in (3, 5, 8):
        correction_check(r*r+1, r)
