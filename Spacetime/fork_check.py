"""Idle X. Exact four-site vacancy dynamics with two occupied jobs.

A start is an unordered pair of occupied sites. Clearance means both have
become vacant. Dark means zero clearance amplitude for every real time.
The two sectors are the +1 and -1 eigenspaces of exchanging the jobs.
Only the finite unframed graph model is enumerated here.
"""

from collections import Counter
from itertools import combinations


SITES = frozenset(range(4))
PAIRS = tuple(combinations(sorted(SITES), 2))


def connected(edges):
    seen = {0}
    for _ in range(3):
        for edge in edges:
            if seen.intersection(edge):
                seen.update(edge)
    return seen == SITES


def laplacian(rates, sector):
    """Columns give the moves from each occupation in sorted site order."""
    matrix = [[0] * 6 for _ in PAIRS]
    for j, pair in enumerate(PAIRS):
        for (p, q), rate in rates.items():
            if (p in pair) == (q in pair):
                continue
            # Only one job moves. Restoring sorted order may swap the labels.
            a, b = (q if x == p else p if x == q else x for x in pair)
            i = PAIRS.index((min(a, b), max(a, b)))
            matrix[j][j] += rate
            matrix[i][j] -= rate * (sector if a > b else 1)
    return matrix


def moments(matrix, pair):
    """An analytic amplitude vanishes identically iff all its moments do.

    Cayley-Hamilton for the six configurations reduces this to powers 0..5.
    """
    target = PAIRS.index(tuple(sorted(SITES.difference(pair))))
    state = [int(x == pair) for x in PAIRS]
    values = []
    for k in range(6):
        values.append(state[target])
        if k < 5:
            state = [sum(a*b for a, b in zip(row, state)) for row in matrix]
    return values


def check_fork():
    # h,A,B,C = 0,1,2,3. The order below is hA,AB,hB,BC,hC,AC.
    order = [PAIRS.index(x) for x in [(0,1), (1,2), (0,2), (2,3), (0,3), (1,3)]]
    gauge = [1, -1, -1, 1, 1, 1]
    # Both matrices depend linearly on the three rates. Check each coefficient.
    for a, b, c in [(1,0,0), (0,1,0), (0,0,1)]:
        odd = laplacian({(0,1): a, (0,2): b, (0,3): c}, -1)
        carried = [[gauge[i]*odd[x][y]*gauge[j] for j, y in enumerate(order)]
                   for i, x in enumerate(order)]
        u, v, w = b+c, a+b, a+c
        # Fork.odd with the diagonal in Fork.fork_dark (I10Fork.lean).
        assert carried == [
            [u,-b,0,0,0,c], [-b,v,-a,0,0,0], [0,-a,w,-c,0,0],
            [0,0,-c,u,-b,0], [0,0,0,-b,v,-a], [c,0,0,0,-a,w],
        ]
    print("Y matrix matches Fork.odd for all three spoke coefficients.")


def sweep():
    graphs, outcomes, selective = Counter(), Counter(), Counter()
    for count in range(3, 7):
        for edges in combinations(PAIRS, count):
            if not connected(edges):
                continue
            degree = tuple(sorted(sum(x in edge for edge in edges) for x in SITES))
            graphs[degree] += 1
            rates = dict.fromkeys(edges, 1)
            even, odd = (laplacian(rates, s) for s in (1, -1))
            for start in PAIRS:
                bright = (any(moments(even, start)), any(moments(odd, start)))
                outcomes[bright] += 1
                if bright[0] != bright[1]:
                    selective[degree] += 1
    assert graphs.total() == 38 and outcomes.total() == 228
    assert outcomes == {(True, True): 156, (True, False): 72}
    assert graphs[1,1,1,3] == 4 and graphs[1,1,2,2] == 12
    assert selective[1,1,1,3] == 24 and selective[1,1,2,2] == 0
    print("38 connected labeled graphs, 228 starts at unit rates.")
    print("Both dark 0, even dark only 0, odd dark only 72, neither dark 156.")
    print("Three edges: Y 24/24 selective, path 0/72 selective.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_fork()
    sweep()
