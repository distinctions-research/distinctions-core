"""Exact checks of the invariant odd sector and its write obstruction.

The spin decomposition and Wallis inequalities are analytic inputs.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations

if not __debug__:
    raise SystemExit("Enable Python assertions.")


def spin_blocks(n):
    """For each spin j, compare its multiplicity and null-line count."""
    m = 2*n
    row = [comb(m, n-j) for j in range(n+1)] + [0]
    mult = [a-b for a, b in zip(row, row[1:])]
    assert min(mult) > 0
    assert sum(mult) == comb(m, n)
    assert sum(t*(2*j+1) for j, t in enumerate(mult)) == 2**m
    # Every block contributes one weight-zero line. Positive and
    # negative Y-magnetizations occur exactly j times apiece.
    assert sum(t*j for j, t in enumerate(mult))*2 + comb(m, n) == 2**m
    return F(sum(mult), 2**(m+1))


def majority(n):
    """In the Y basis conjugation swaps complementary words."""
    m = 2*n
    def score(w):
        return int(w.bit_count() < n)-int(w.bit_count() > n)

    ties = 0
    for w in range(1 << m):
        ties += score(w) == 0
        assert score(w) == -score(((1 << m)-1) ^ w)
        for i, j in combinations(range(m), 2):
            bit = ((w >> i) ^ (w >> j)) & 1
            exchanged = w ^ ((bit << i) | (bit << j))
            assert score(w) == score(exchanged)
    assert F(ties, 2**(m+1)) == spin_blocks(n)


def limits():
    eps = F(154472, 10**9)
    threshold = (1-2*eps)**2/(2*eps)
    assert 56**2 < threshold-F(1, 2) < threshold < 57**2
    pi_lo, pi_hi = F(31415926, 10**7), F(31415927, 10**7)
    first = 3334960
    assert 1/(pi_hi*(first-F(1, 2))) > 4*eps**2
    assert 1/(pi_lo*first) < 4*eps**2
    allowed = first+(2-first) % 4
    print('First N for the invariant effect criterion', first, 'allowed ring', allowed)
    print('Minimum load times exit rate at threshold', float(threshold))


if __name__ == '__main__':
    for n in range(1, 7):
        majority(n)
    print('Invariant effect loss, 132 jobs', float(spin_blocks(66)))
    limits()
    print('PASS')
