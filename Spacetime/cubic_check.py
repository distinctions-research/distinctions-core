"""Exact, finite checks of the D28 rules. Run with Python 3.11 or later.

Each tested graph is a dictionary of sets of neighbors. The cyclic sweep
counts generating triples with their labels, without identifying isomorphic
graphs. No external data files or random sampling are used.
"""

from collections import Counter
from itertools import combinations, product
from math import gcd


def rules(graph, centers=None):
    """Return the least A3 slack and the largest required delivery count.

    For vertex-transitive families one may give one representative for both
    the center b in A3 and the first endpoint x in Delivered. None means all
    vertices. The two returned numbers obey the tests iff slack > 0 (or no
    applicable inlet) and count <= 2.
    """
    slack = None
    capacity = 0
    centers = graph if centers is None else tuple(centers)
    for b in centers:
        row = graph[b]
        if len(row) < 2:
            continue
        for x in row:
            score = 0
            for z in row - {x}:
                m = len(graph[x] & graph[z])
                # D28Turns.four is also included in extra. For m > 4
                # only the extra penalty applies, regardless of Delivered.
                score += 16 * (m == 2) - 56 * (m == 1) - 1809 * (m >= 3) - 5807 * (m == 4)
            slack = score if slack is None else min(slack, score)

    for x in centers:
        # Only two-step endpoints with at least two intermediates qualify.
        counts = Counter(z for b in graph[x] for z in graph[b] if z != x)
        for z, m in counts.items():
            if m < 2:
                continue
            if m > 2:
                # For each choice of the two earlier deposits, exactly m-2
                # different (h,h) pairs are required. No bypass clause here.
                need = m - 2
            else:
                # Deleting the two common arms gives all eligible c and d.
                # Each ordered pair counts once even if many w witness it.
                arms = graph[x] & graph[z]
                need = sum(1 for c in graph[x] - arms for d in graph[z] - arms
                           if c != d and (graph[c] & graph[d]) - {x, z})
            capacity = max(capacity, need)
    return slack, capacity


def flat_transport(graph):
    """Reconstruct carries without coordinates, checking all six labels."""
    opposite = {}
    corners = {}
    for b, row in graph.items():
        assert len(row) == 6
        for x in row:
            turns = {}
            for y in row - {x}:
                other = (graph[x] & graph[y]) - {b}
                if other:
                    a, = other
                    assert graph[b] & graph[a] == {x, y}
                    turns[y] = a
            back, = row - {x} - turns.keys()
            opposite[b, x] = back
            corners[b, x] = turns

    carry = {}
    for (b, x), turns in corners.items():
        image = dict(turns)
        image[x] = opposite[x, b]
        image[opposite[b, x]] = b
        assert set(image) == graph[b] and set(image.values()) == graph[x]
        carry[b, x] = image
    for (b, x), image in carry.items():
        for y in graph[b]:
            assert carry[x, b][image[y]] == y
            assert image[opposite[b, y]] == opposite[x, image[y]]
        for z, a in corners[b, x].items():
            assert a == carry[b, z][x] == image[z]
            # Compare both two-step transports as maps, not just endpoints.
            for y in graph[b]:
                assert carry[x, a][image[y]] == carry[z, a][carry[b, z][y]]
    return carry


def ring(n, steps):
    return {x: {(x + sign * step) % n for sign in (-1, 1) for step in steps}
            for x in range(n)}


def cyclic_sweep():
    passing = Counter()
    tested = a3 = delivered = squares = 0
    for n in range(7, 51):
        # Pick one representative per sign pair, excluding involutions.
        for steps in combinations(range(1, (n + 1) // 2), 3):
            if gcd(n, *steps) != 1:
                continue
            tested += 1
            graph = ring(n, steps)
            slack, need = rules(graph, [0])
            a3 += slack > 0
            delivered += need <= 2
            if slack > 0 and need <= 2:
                assert (slack, need) == (8, 2) == rules(graph)
                carry = flat_transport(graph)
                # This family admits the explicit cover p -> steps . p mod n.
                for (b, x), image in carry.items():
                    assert all(after == (before + x - b) % n for before, after in image.items())
                passing[n] += 1
                squares += n * 6 * 4
    assert (tested, a3, delivered, squares) == (23941, 10569, 37, 43128)
    assert passing == {48: 16, 49: 21}
    print(f"Cyclic generating triples: {tested}, A3 {a3}, Delivered {delivered}, both {passing.total()}")
    print("Counts by order:", dict(passing))
    print(f"Ordered squares with all six labels transported consistently: {squares}")


def torus(lengths, reflect=False):
    """Identify the two faces on axis zero, optionally flipping axis one."""
    graph = {}
    for p in product(*(range(n) for n in lengths)):
        row = set()
        for i, n in enumerate(lengths):
            for s in (-1, 1):
                q = list(p)
                wrap, q[i] = divmod(q[i] + s, n)
                if reflect and i == 0 and wrap:
                    q[1] = -q[1] % lengths[1]
                row.add(tuple(q))
        graph[p] = row
    return graph


def controls():
    # Test the diagonal-only clause independently, including the special
    # A3 penalty at multiplicity four and the first failure at five.
    for k, expected in [(3, (-1809, 1)), (4, (-7616, 2)), (5, (-1809, 3))]:
        graph = {x: set(range(2, k+2)) if x < 2 else {0, 1} for x in range(k+2)}
        assert rules(graph) == expected
    print("Repeated diagonal jobs in K(2,k) for k = 3, 4, 5: 1, 2, 3")

    # The 4-cube attains 16 vertices but has degree four. The final
    # example would pass both tests if the capacity cap were raised to four.
    for sides, expected in [((2,)*4, (48, 2)), ((2,)*5, (64, 3)), ((2,)*6, (80, 4)),
                            ((7,), (-56, 0)), ((7, 7), (-24, 0)),
                            ((7, 7, 7), (8, 2)), ((7, 7, 7, 7), (40, 4))]:
        graph = torus(sides)
        assert rules(graph) == expected
        print(f"Sides {sides}: minimum A3 margin {expected[0]}, capacity needed {expected[1]}")
        if len(sides) == 3:
            flat_transport(graph)

    for name, directions in [
            ("Shrikhande", [(1,0), (0,1), (1,1)]),
            ("4 x 4 rook", [(1,0), (2,0), (0,1), (0,2)])]:
        graph = {(i,j): {((i+s*a)%4, (j+s*b)%4) for a,b in directions for s in (-1,1)}
                 for i,j in product(range(4), repeat=2)}
        assert rules(graph) == (80, 16)
        print(f"{name}: minimum A3 margin 80, capacity needed 16")

    # A central inversion identifies opposite corners of the unit cube.
    # The identification has no fixed vertices, but the geometric center is fixed.
    def fold(v):
        return min(v, tuple((1-x) % 6 for x in v))

    graph = {fold(x): {fold(y) for y in row} for x, row in torus((6,6,6)).items()}
    assert len(graph) == 108 and rules(graph) == (8, 2)
    assert fold((1,1,1)) == fold((0,0,0))
    assert fold((0,0,0)) in graph[fold((1,1,0))]
    flat_transport(graph)
    print("Folded torus: 108 sites, a triangle, consistent square transport.")

    # A thin quotient with five-cycles. The induced two-ball already
    # differs from the bipartite grid. Longitudinal growth is linear.
    graph = torus((5, 5, 65))
    assert rules(graph) == (8, 2)
    flat_transport(graph)
    assert all(((i + 1) % 5, 0, 0) in graph[i, 0, 0] for i in range(5))
    ball = {(0, 0, 0)}
    for r in range(1, 33):
        ball |= set().union(*(graph[x] for x in ball))
        if r >= 4:
            assert len(ball) == 50*r - 95
    print("Thin torus 5 x 5 x 65 passes. Closed ball size 50r - 95 for 4 <= r <= 32.")

    # A reflected identification is a quotient of a 14 x 7 x 7 torus.
    # Local square consistency permits nontrivial transport on a long loop.
    graph = torus((7, 7, 7), reflect=True)
    assert rules(graph) == (8, 2)
    carry = flat_transport(graph)
    y = (0, 1, 0)
    for i in range(7):
        y = carry[(i, 0, 0), ((i+1) % 7, 0, 0)][y]
    assert y == (0, 6, 0)
    print("Reflected seam passes. Seven forward steps reverse a transverse arm.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    cyclic_sweep()
    controls()
