"""Check full-cube factorization and the sharp covariance bound with exact integers.
No dependency outside the Python 3.10+ standard library.
"""
from itertools import product
from collections import Counter
from fractions import Fraction
from check import brute_table


def faces(D):
    allbits = (1 << D) - 1
    for free in range(1 << D):
        fixed = allbits ^ free
        ones = fixed
        while True:
            mask = 0
            s = free
            while True:
                mask |= 1 << (ones | s)
                if not s:
                    break
                s = (s-1) & free
            yield free.bit_count(), mask
            if not ones:
                break
            ones = (ones-1) & fixed


def essential(f, D):
    return sum(1 << i for i in range(D) if any(
        ((f >> x) ^ (f >> (x ^ (1 << i)))) & 1 for x in range(1 << D)))


def max_cov(f, g, Q, D):
    # Common denominator 4**D for all the uniform-face covariances.
    high = 0
    for h, mask in Q:
        p, q = f & mask, g & mask
        num = abs((p & q).bit_count() * (1 << h) - p.bit_count() * q.bit_count())
        high = max(high, num << (2*(D-h)))
    return high


def audit(D):
    n = 1 << D
    Q = list(faces(D))
    assert len(Q) == 3**D
    RX = brute_table(list(range(n)))
    RY = brute_table(list(range(4)))
    supports = [essential(f, D) for f in range(1 << n)]
    count = Counter()
    for f, g in product(range(1 << n), repeat=2):
        labels = [((f >> i) & 1) + ((g >> i) & 1)*2 for i in range(n)]
        disjoint = not (supports[f] & supports[g])
        residual = max_cov(f, g, Q, D)
        assert disjoint == (residual == 0)
        if disjoint:
            count["separate incl. constants"] += 1
        if len(set(labels)) < 4:
            continue
        count["onto"] += 1
        fibers = [sum(1 << i for i, v in enumerate(labels) if v == j)
                  for j in range(4)]
        def ok(G):
            goal = sum(p for j,p in enumerate(fibers) if G >> j & 1)
            for x, a in enumerate(labels):
                L = RX[x][goal]
                if RY[a][G] != sum(1 << j for j,p in enumerate(fibers) if p & L):
                    return False
            return True
        pair_ok = all(ok(G) for G in range(16) if G.bit_count() == 2)
        assert pair_ok == disjoint
        if disjoint:
            assert all(ok(G) for G in range(1,16))
            count["exact onto"] += 1
        else:
            assert residual >= 4
            if residual == 4:
                count["sharp"] += 1
    print(f"{D} bits, all {1 << (2*n):,} pairs of functions: {dict(count)}")


def sharp(D):
    h = D - 1
    low = (1 << h) - 1
    n = 1 << D
    f = sum(1 << x for x in range(n) if (x & low) == 0)
    g = sum(1 << x for x in range(n) if x > low or (x & low) == low)
    assert len({(f >> x & 1, g >> x & 1) for x in range(n)}) == 4
    Q = list(faces(D))
    assert max_cov(f,g,Q,D) == 4
    assert max_cov(f,g,[(r,m) for r,m in Q if r<h],D) == 0
    print(f"D={D}, onto example: max absolute covariance over {len(Q):,} faces "
          f"is {Fraction(4,4**D)}. All faces below dimension {h} have zero covariance.")


def exact_vectors(D, d):
    # Count via allocation of essential variables, independent of table audit.
    from math import comb
    essential_counts = []
    for t in range(D+1):
        essential_counts.append((1 << (1 << t)) -
             sum(comb(t,r)*c for r,c in enumerate(essential_counts)))
    def allocate(n, remaining):
        if not remaining:
            return 1
        return sum(comb(n,t) * essential_counts[t] * allocate(n-t, remaining-1)
                   for t in range(1,n+1))
    return allocate(D,d)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit the -O flag).")
    for D in (2,3):
        audit(D)
    for D in range(3,10):
        sharp(D)
    assert exact_vectors(3,2) == 144
    print("Exact onto maps for D=2..6 and d=2:",
          [exact_vectors(D,2) for D in range(2,7)])
    print("All independence checks passed.")
