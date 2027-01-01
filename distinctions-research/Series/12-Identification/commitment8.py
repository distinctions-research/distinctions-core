"""Checks for When deadlines defeat cycle packing. Python 3.10+, assertions on."""
from itertools import combinations, permutations, product
from random import Random


def span(labels):
    s = {0}
    for x in labels:
        s |= {x ^ y for y in s}
    return s


def profiles():
    # Test abstract profiles, even ones incompatible with chronological order.
    # Enumerate basis assignments by reachable endpoint pairs.
    bases = list(permutations((1, 2, 3), 2))
    options = list(product(range(3), repeat=2))
    next_basis = {
        (p, u): [v for v in bases if all(v[j] in span(u[:p[j]]) for j in range(2))]
        for p in options for u in bases
    }
    counts = [0, 0, 0]
    for k in range(2, 5):
        for profile in product(options, repeat=k):
            allowed = [x for x in product(range(2), repeat=k)
                       if all(x[i-1] < p[x[i]] for i, p in enumerate(profile))]
            packing = any(tuple(1-y for y in x) in allowed for x in allowed)
            reachable = {(start, start) for start in bases}
            for p in profile:
                reachable = {(s, v) for s, u in reachable for v in next_basis[p, u]}
            linear = any(s == u for s, u in reachable)
            full = all(min(p) > 0 and max(p) == 2 for p in profile)
            changes = profile.count((2, 1))
            free = (2, 2) in profile
            assert packing == (full and (free or changes % 2 == 0))
            assert linear == (full and (free or changes != 1))
            if not allowed:
                assert not linear
            counts[0] += 1
            counts[1] += linear
            counts[2] += linear and not packing
    print("Abstract profiles, two-bit codes, strict packing gaps:", *counts)


def eight():
    # A1,A2,U1,U2,B1,B2,C1,C2
    release = [0, 1, 0, 4, 0, 3, 0, 2]
    deadline = [4, 1, 0, 4, 4, 3, 4, 2]
    forms = [1, 3, 1, 3, 2, 1, 3, 2]
    fixed = [(1, 3, 4, 6), (0, 2, 5, 6), (0, 3, 4, 7)]
    edges = [e for e in product(*[range(j, j+2) for j in range(0, 8, 2)])
             if all(release[e[i-1]] <= deadline[j] for i, j in enumerate(e))]
    assert all(len({0, 4, 6}.intersection(e)) >= 2 for e in edges)
    assert all(e in edges for e in fixed)
    assert all(sum(j in e for e in fixed) <= 2 for j in range(8))
    classes = {}
    for x in product((0, 1), repeat=8):
        values = [0, x[0], x[4], x[0] ^ x[4]]
        residual = [x[j] ^ values[f] for j, f in enumerate(forms)]
        assert residual[0] == residual[4] == 0
        message = tuple(residual[j] for j in [2, 6, 1, 7, 5, 3])
        classes.setdefault(message, []).append(x)
        for j, t in enumerate(deadline):
            start = (2*(j // 2)-2) % 8
            known = {0: 0}
            for l in range(start, start+2):
                if release[l] <= t:
                    value = x[l] ^ residual[l]
                    known.update({f ^ forms[l]: z ^ value for f, z in known.items()})
            assert release[j] <= t and known[forms[j]] ^ residual[j] == x[j]
    assert len(classes) == 64
    for cell in classes.values():
        assert all(len({x[j:j+2] for x in cell}) == len(cell) == 4
                   for j in range(0, 8, 2))
    print("Eight jobs:", len(edges), "tuples, 256 inputs, 64 transcripts")


def cyclic(arcs):
    # A nonempty directed core survives deletion of sources.
    while arcs:
        heads = {v for _, v in arcs}
        new = [(u, v) for u, v in arcs if u in heads]
        if len(new) == len(arcs):
            return True
        arcs = new
    return False


def local_plane(arcs):
    incoming = [[j for j, (_, v) in enumerate(arcs) if v == u] for u, _ in arcs]
    for labels in product(range(4), repeat=len(arcs)):
        if len(span(labels)) != 4:
            continue
        if all(x in span(labels[p] for p in parents)
               for x, parents in zip(labels, incoming)):
            return labels
    return None


def events():
    tests = good = 0
    # All loopless simple directed graphs through five arcs on four events.
    # Also check every subset of a two-reader two-tick schedule.
    general = list(permutations(range(4), 2))
    storage = [(0, 1), (2, 3)]
    timed = storage + [(2*i+t, 2*(1-i)+s) for i in range(2)
                       for t in range(2) for s in range(t+1)]
    for universe, bound in [(general, 5), (timed, 8)]:
        for size in range(bound+1):
            for arcs in combinations(universe, size):
                criterion = cyclic(arcs) and all(cyclic(arcs[:j]+arcs[j+1:])
                                                 for j in range(size))
                labels = local_plane(arcs)
                assert criterion == (labels is not None)
                if criterion and universe is timed:
                    assert len(span(f for f, a in zip(labels, arcs) if a not in storage)) == 4
                good += criterion
                tests += 1
    print("Event graphs, positive two-bit tests:", tests, good)


def ceil_log_ratio(a, b):
    ans = 0
    while (b << ans) < a:
        ans += 1
    return ans


def covers():
    def points(chars):
        return [int(c, 16) for c in chars]

    def ball(x):
        return {x, x ^ 1, x ^ 2, x ^ 4, x ^ 8}

    cells = [[], [set(range(x, x+4)) for x in range(0, 16, 4)]]
    for centers, extra in [('49A7', ['0123', '47DE', '9ACF']),
                           ('02597BCE', ['059C', '27BE'])]:
        cells.append([ball(x) for x in points(centers)] +
                     [set(points(a)) for a in extra])
    cells.append([ball(x) for x in range(1, 15)])
    cells.append([ball(x) for x in range(16)])
    for q, cover in enumerate(cells):
        assert len(cover) == (0, 4, 7, 10, 14, 16)[q]
        assert all(sum(x in cell for cell in cover) >= q for x in range(16))
        assert all((x ^ y).bit_count() <= 2 for cell in cover for x, y in combinations(cell, 2))
    seq = [1]
    for _ in range(8):
        a, r = divmod(seq[-1], 5)
        seq.append(16*a+len(cells[r]))
    print("All cover witnesses passed. Message counts:", seq)


def occurrence():
    # Work with integers only. Verify the full label transition and its inverse.
    ball = [0, 1, 2, 4, 8]
    forb = [z for z in range(16) if z.bit_count() > 2]
    assert all(any((x ^ y) in forb for x, y in combinations(S, 2))
               for S in combinations(range(16), 6))
    assert all((x ^ y) not in forb for x, y in combinations(ball, 2))
    V, C = 16, 5
    c = ceil_log_ratio(4*C*V, V-C)
    rng = Random(308)
    for n in [1, 2, 3, 4, 10, 32, 128, 512, 2048]:
        b = ceil_log_ratio(8*C*n, 1)
        B = ceil_log_ratio(V**n, C**n)+c
        steps = []
        last = 0
        m = 1
        for i in range(1, n+1):
            log_floor = (V**i // C**i).bit_length()-1
            bi = min(B, b+log_floor)
            k = bi-last
            steps.append(k)
            m = C*((m << k)//V)
            assert 0 < m <= 1 << b
            assert 2*m*V**i >= (1 << bi)*C**i >= m*V**i
            last = bi
        streams = (product(range(V), repeat=n) if n <= 3 else
                   [tuple(rng.randrange(V) for _ in range(n)) for _ in range(20)])
        for X in streams:
            num = 0
            chunks = []
            for x, k in zip(reversed(X), reversed(steps)):
                copy, point = divmod(num, C)
                label = copy*V+(x ^ ball[point])
                num, chunk = divmod(label, 1 << k)
                chunks.append(chunk)
            assert num == 0
            for z in forb:
                num = 0
                for x, k, chunk in zip(X, steps, reversed(chunks)):
                    label = (num << k)+chunk
                    copy, shift = divmod(label, V)
                    # The observation is an unordered coset.
                    obs = {x, x ^ z}
                    matches = [y for y in obs if y ^ shift in ball]
                    assert matches == [x]
                    num = C*copy+ball.index(matches[0] ^ shift)
                assert num == 0
    print("Diameter bound and occurrence construction through n=2048 passed")


if __name__ == "__main__":
    assert __debug__
    profiles()
    eight()
    events()
    covers()
    occurrence()
