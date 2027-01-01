"""Check the tag balancing construction with finite pair designs.

An all-pairs local core makes it possible to enumerate full profiles at
several tag lengths. This checks the balancing identities independently
of the sparse asymptotic construction and its separate packing argument.
Python 3.10+, standard library only.
"""
from itertools import combinations
from math import comb


def dot(u, v):
    return (u & v).bit_count() % 2


def profiles(columns, width):
    """Row weights and all pair intersections fix the full profiles."""
    supports = [sum(1 << j for j, c in enumerate(columns) if c >> i & 1)
                for i in range(width)]
    return ([x.bit_count() for x in supports],
            [(u & v).bit_count() for u, v in combinations(supports, 2)])


def check_family(b, alpha, delta=3):
    m = 2**(b-1)
    R = m*delta-1
    s = 2*R+1
    full = (1 << s)-1
    units = [1 << i for i in range(s)]
    active = [v for v in range(2*m) if dot(alpha, v)]
    inactive = [v for v in range(2*m) if not dot(alpha, v)]
    # One representative of every external signature, including zero,
    # suffices since all its rows have identical values on this family.
    other = [a for a in range(2*m) if a != alpha]
    easy, hard = [], []

    def append_tag(v, low, high):
        assert len(low) == len(high)
        for unit in units:
            diff = sum(bool(c & unit) for c in low) - sum(bool(c & unit) for c in high)
            assert diff == (delta if dot(alpha, v) else -delta)
        ext = sum(dot(beta, v) << (s+i) for i, beta in enumerate(other))
        baseline = ext | (full if dot(alpha, v) else 0)
        assert all(((c | ext) ^ baseline).bit_count() <= 1 for c in low)
        easy.extend(c | ext for c in low)
        hard.extend(c | ext for c in high)

    for i, v in enumerate(active):
        z = (2*R+1+i)//m
        assert z > delta
        low = [full ^ unit for unit in units]*(z-delta)
        high = [0]*z + [full]*(len(low)-z)
        append_tag(v, low, high)

    # One pair in each cyclic distance 1,...,R for each starting row.
    # Tag zero takes delta distances, giving excess s*delta exactly.
    parts = {v: [] for v in inactive}
    for distance in range(1, R+1):
        v = 0 if distance <= delta else inactive[1+(distance-delta-1) % (m-1)]
        parts[v].extend(units[i] | units[(i+distance) % s] for i in range(s))
    pairs = [c for part in parts.values() for c in part]
    assert len(set(pairs)) == len(pairs) == comb(s, 2)
    assert (len(pairs)-(s-1)) == R*(s-2)
    assert len(parts[0]) == s*delta
    parts[0].extend(units)
    for v, high in parts.items():
        low = []
        for unit in units:
            diff = sum(bool(unit & c) for c in high) - delta
            high.extend([unit]*max(0, -diff))
            low.extend([unit]*max(0, diff))
        if v == 0:
            assert len(low) == len(high)
        low.extend([0]*max(0, len(high)-len(low)))
        high.extend([0]*max(0, len(low)-len(high)))
        append_tag(v, low, high)

    assert all(easy) and all(hard) and len(easy) == len(hard)
    width = s + len(other)
    assert profiles(easy, width) == profiles(hard, width)
    return comb(width, 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for b in (2, 3, 4):
        families = (1 << b)-1
        count = sum(check_family(b, a) for a in range(1, families+1))
        print(f"b={b}: {families} families, {count} matched pairs including external groups")
