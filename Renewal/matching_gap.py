"""Resolved edge counts and exact coherent radial spacing for Recursion LX.

Python standard library only. All certificates are integer or rational.
Displayed decimals are summaries of strict rational enclosures.
"""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit('Run with assertions enabled.')


def matchings(slots):
    """Generate every partial matching once by deciding the first free slot."""
    if not slots:
        yield frozenset()
        return
    i, rest = slots[0], slots[1:]
    yield from matchings(rest)
    for k, j in enumerate(rest):
        for tail in matchings(rest[:k]+rest[k+1:]):
            yield tail | {(i, j)}


def resolved(m):
    states = set(matchings(tuple(range(m))))
    arcs = 0
    degrees = []
    for x in states:
        free = sorted(set(range(m)) - {i for edge in x for i in edge})
        neighbors = {x-{edge} for edge in x}
        neighbors.update(x|{(i, j)} for i in free for j in free if i < j)
        assert neighbors <= states
        degree = len(neighbors)
        assert degree == m//2+len(free)*(len(free)-2)//2
        degrees.append(degree)
        arcs += degree
    # The least damping of an imaginary skew entry is half the
    # least sum of degrees at two distinct vertices.
    assert sum(sorted(degrees)[:2]) == m
    print(f'{m} slots, {len(states)} matchings, {arcs} directed moves, unit-rate odd gap {m//2}')


def spectrum(m):
    """Enclose each root of the radial characteristic polynomial.

    For even m slots, the off-diagonal entries squared are
      (k+1)(m-2k)(m-2k-1)/(2m).
    At an odd integer t evaluate the integer determinant of tI-scale*H.
    No principal minor can vanish because all the squares below are even.
    Sign variations guide the subdivision. Independent certification uses
    only the degree, disjointness and opposite endpoint signs.
    """
    scale = 2*m*(2**18)
    weights = [(k+1)*(m-2*k)*(m-2*k-1)*(scale*scale//(2*m))
               for k in range(m//2)]
    n = len(weights)+1

    def evaluate(t):
        assert t % 2
        prev, curr = 1, t
        changes = int(t < 0)
        for w in weights:
            prev, curr = curr, t*curr-w*prev
            changes += (prev < 0) != (curr < 0)
        return changes, curr

    outer = m*scale+1
    stack = [(-outer, outer, n, 0)]
    cert = []
    while stack:
        lo, hi, left, right = stack.pop()
        if left == right:
            continue
        if hi-lo == 2:
            cert.append((lo, hi))
            continue
        mid = lo+2*((hi-lo)//4)
        count = evaluate(mid)[0]
        assert left >= count >= right
        stack.extend([(mid, hi, count, right), (lo, mid, left, count)])
    assert len(cert) == n
    assert all(hi <= lower for (_, hi), (lower, _) in zip(cert, cert[1:]))
    assert all(evaluate(lo)[1]*evaluate(hi)[1] < 0 for lo, hi in cert)
    lower = min(F(c-b, scale) for (a, b), (c, d) in zip(cert, cert[1:]))
    upper = min(F(d-a, scale) for (a, b), (c, d) in zip(cert, cert[1:]))
    assert 0 < lower < upper
    target = 1-2*F(154472, 10**9)
    # At unit exit rate the upper bound is already below the target.
    assert 1/(1+lower**2) < target
    # An integer lower bound on s required to beat the target.
    limit = lower**2*target/(1-target)
    threshold = 0
    while (threshold+1)**2 <= limit:
        threshold += 1
    print(f'{m} slots, {n} roots, radial minimum spacing between {lower} and {upper}, '
          f'required constant exit rate s > {threshold}')


if __name__ == '__main__':
    for m in (2, 4, 6, 8, 10):
        resolved(m)
    for m in (6, 14, 30, 62, 126, 128, 254, 256):
        spectrum(m)
    print('PASS')
