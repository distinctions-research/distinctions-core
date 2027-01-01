"""Exact fluxes and both sampling schemes in the reversible marked star."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit('Checks require assertions.')

target = F(154472, 10**9)


def ladder(n):
    total = sum(9**i for i in range(n))
    return [F(9**i, total) for i in range(n)]


def star(rates):
    """Use unnormalized idle mass one and pending masses summing to one."""
    n = len(rates)
    pos = ladder(n)
    neg = pos[::-1]
    mass = [(x+y)/2 for x, y in zip(pos, neg)]
    # Label order (+,-). Each tuple holds rates, not probabilities.
    enter = [(r*x/2, r*y/2) for r, x, y in zip(rates, pos, neg)]
    exit_ = [(r*y/(x+y), r*x/(x+y)) for r, x, y in zip(rates, pos, neg)]
    fail_time = fail_start = starts = 0
    for i, rate in enumerate(rates):
        assert rate > 0
        j = n-1-i
        assert mass[i] == mass[j]
        assert sum(enter[i]) == mass[i]*sum(exit_[i]) == mass[i]*rate
        for s in [0, 1]:
            assert enter[i][s] == mass[j]*exit_[j][s]
            failed = enter[i][s]*exit_[i][s]/rate
            fail_start += failed
            fail_time += failed/rate
            starts += enter[i][s]
    assert sum(u for u, v in enter) == sum(v for u, v in enter) == starts/2
    assert fail_time == sum(x*y/(x+y) for x, y in zip(pos, neg))
    return fail_time, fail_start/starts


def clock():
    base = star([1]*8)
    fast = star([2, 2, 1, 1, 1, 1, 2, 2])
    nine = star([1]*9)
    assert base[0] == base[1] == fast[0] == F(2862229689, 10308854815250)
    assert fast[1] == F(19033382865051, 134458393355305750)
    assert nine[0] == nine[1] == F(183995436621360983121, 1817459705555261825390242)
    assert fast[1] < target < base[0] and nine[0] < target
    # For a fixed pending profile the target margin is linear in the rates.
    # Its minimum on a box occurs at a vertex. Check all vertices at equality.
    critical = F(9200766395141137431, 5034551715903016169)
    start_errors = {}
    for left in product([F(1), critical], repeat=4):
        start_errors[left] = star(left+left[::-1])[1]
    assert min(start_errors.values()) == target
    assert [k for k, v in start_errors.items() if v == target] == [(critical, critical, 1, 1)]
    # An 8-state profile at pending instants need not satisfy the
    # stationary rank condition at starts after changing the rates.
    x = ladder(8)
    assert x[6]*2 == 18*x[5]
    for description, pair in [('8 flat', base), ('8 variable', fast), ('9 flat', nine)]:
        print(f'{description}  pending={float(pair[0]):.12f}  starts={float(pair[1]):.12f}')
    print('Critical ratio', critical, 'PASS')


def moving():
    """Conditional on the current site, use its next event in the jump chain."""
    for g in (F(0), F(1, 5000), F(1, 2), F(1), F(3)):
        s = F(1)
        flip = g/2
        # Solve the 2 x 2 system for exit through the positive mark.
        # (s + flip)u - flip*v = s, (s + flip)v - flip*u = 0.
        det = (s+flip)**2-flip**2
        u, v = s*(s+flip)/det, s*flip/det
        assert (s+flip)*u-flip*v == s and (s+flip)*v == flip*u
        assert u+v == 1
        # At site + the past mark is negative with probability u,
        # while the future mark is positive with probability u.
        pending, start = u*u+v*v, u
        assert 2*pending-1 == (s/(s+g))**2
        assert 2*start-1 == s/(s+g)
        if g > s:
            assert 2*pending-1 <= s/(4*g)
        if g == F(1, 5000):
            assert 1-start < target < 1-pending
            print('Moving sign, errors at entry and inspection', 1-start, 1-pending)
    print('Two-state response PASS')


if __name__ == '__main__':
    clock()
    moving()
