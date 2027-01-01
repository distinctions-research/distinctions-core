"""Finite checks for Distinctions: Boolean intervals. Python 3.10+, stdlib only.
A state is an integer. Its set bits are its support relative to the origin.
`f` maps each legal detailed integer to its abstract integer.
"""
from itertools import combinations, product
from math import comb


def subsets(points):
    points = sorted(points)
    for n in range(1, len(points) + 1):
        yield from combinations(points, n)


def between(x, t, z):
    return ((x ^ t) & ~(x ^ z)) == 0


def interval(S, x, z):
    return {t for t in S if between(x, t, z)}


def minima(x, points):
    # Direct definition, no assumptions on the fibers or legal states.
    return {z for z in points if not any(
        (x ^ t) != (x ^ z) and between(x, t, z) for t in points)}


def direct(f, x, goal):
    preimage = [z for z in f if f[z] in goal]
    return {f[z] for z in minima(x, preimage)}, minima(f[x], goal)


def first_direct(f, starts):
    # Enumerate in order of cardinality, stop at the first counterexample.
    for goal in subsets(set(f.values())):
        for x in starts:
            p, q = direct(f, x, goal)
            if p != q:
                return len(goal)
    return None


def hull(Y, seed):
    J = set(seed)
    while True:
        larger = J.copy()
        for p, q in combinations(J, 2):
            larger.update(interval(Y, p, q))
        if J == larger:
            return J
        J = larger


def extensions(Y, a, v):
    I = interval(Y, a, v)
    U = {c for c in Y - {v} if between(a, v, c)}
    all_J = {frozenset(hull(Y, I | {b})) for b in Y - I}
    admissible = [J for J in all_J if J.isdisjoint(U)]
    return [J - I for J in admissible if not any(K < J for K in admissible)]


def analyze(f, starts=None):
    """At each (x,v) with coverage, check the transversal criterion and,
    when starts is None, the test by representatives of convex extensions.
    Return smallest failure, max minimal fiber count, failing (start,label)s.
    """
    global_test = starts is None
    if global_test:
        starts = list(f)
    Y = set(f.values())
    pre = {v: {p for p in f if f[p] == v} for v in Y}
    bound, failures = 0, {}
    ext = {}
    for x in starts:
        a = f[x]
        boxes = {p: {f[t] for t in f if between(x, t, p)} for p in f}
        for v in Y:
            I = interval(Y, a, v)
            M = minima(x, pre[v])
            bound = max(bound, len(M))
            assert all(I <= boxes[p] for p in pre[v]), "expected coverage"
            E = [boxes[p] - I for p in M]
            if global_test:
                if (a, v) not in ext:
                    ext[a, v] = extensions(Y, a, v)
                atoms = ext[a, v]
                probe = {min(J) for J in atoms} | {v}
                assert all(hull(Y, boxes[p]) == boxes[p] for p in M)
                assert all(not any(between(a, v, b) for b in e) for e in E)
                assert all(not e or any(J <= e for J in atoms) for e in E)
                left, right = direct(f, x, probe)
                assert v in right and ((v not in left) == all(E))
            if all(E):
                rivals = next(H for H in subsets(set.union(*E))
                              if all(not e.isdisjoint(H) for e in E))
                failsize = len(rivals) + 1
                assert failsize <= 1 + len(M)
                if global_test:
                    assert failsize <= 1 + len(atoms)
                left, right = direct(f, x, {v, *rivals})
                assert v in right - left
                failures[x, v] = failsize
    return min(failures.values(), default=None), bound, failures


def grid(m):
    F = {}
    for i in range(m + 1):
        for j in range(m + 1):
            if i == j == m:
                continue
            y = 0 if j == m else 1 if i == m else 2 + (i + j) % m
            F[(1 << i) | (1 << (m + 1 + j))] = 1 << y
    return F


def fixed_full(m):
    mark, F = 1 << m, {}
    for S, b, c in product(range(mark), range(2), range(2)):
        label = 0 if not S else S if not b else mark if not c else S | mark
        F[S + (b + 2 * c) * mark] = label
    return F


def fixed_sparse(m):
    k = next(i for i in range(1, m + 2) if comb(i, i // 2) >= m)
    F = dict.fromkeys(range(1 << (k + 1)), 0)
    for i, P in enumerate(combinations(range(k), k // 2)):
        if i == m:
            break
        p = sum(1 << j for j in P)
        F[p] = 1 << (i + 1)
        F[p | (1 << k)] = 1
    return F


def row_quotient(f):
    """Expose each original label by its distinct set of legal exteriors."""
    tag = {y: (1 << i) for i, y in enumerate(sorted(set(f.values())))}
    D = max(f).bit_length()
    d = max(f.values()).bit_length()
    return {x | (e << D): a | (e << d)
            for x, a in f.items() for e in (0, tag[a])}


def parity_star(k):
    # Output 0 is the center, 1 the special leaf, and 2**i the other leaves.
    h = k.bit_length()
    zero = max(3, k)
    columns = [0] * zero + [c for c in range(1, 1 << h) for _ in range(2)]
    f = {}
    for x in range(1 << len(columns)):
        if x.bit_count() % 2 == 0:
            f[x] = 0
        else:
            t = 0
            for i, c in enumerate(columns):
                if x & (1 << i):
                    t ^= c
            j = t if t <= k else 1
            if x.bit_count() == 1 and t == 0:
                j = (x.bit_length() - 1) % k + 1
            f[x] = 1 << j
    return f


class Tree:
    """Nodes are nonnegative integer supports, one coordinate per tree edge."""
    def __init__(self):
        self.children = {0: []}
        self.nbits = 0

    def bit(self):
        self.nbits += 1
        return 1 << (self.nbits - 1)

    def add(self, p):
        new = p | self.bit()
        self.children[p].append(new)
        self.children[new] = []
        return new

    def neighbors(self, p):
        return self.children[p] + [q for q in self.children if p in self.children[q]]


def comb_tree(k):
    # Spine p[0] ... p[k] with one extra leaf b[i] at each p[i], 0 <= i < k.
    Y = Tree()
    spine, leaves = [0], []
    for i in range(k):
        leaves.append(Y.add(spine[-1]))
        spine.append(Y.add(spine[-1]))
    return Y, spine[-1], leaves


def copy_at(T, F, Y, p, b, skip=None):
    ids = {}
    def visit(q, label, parent):
        r = T.add(q)
        ids[label] = r
        F[r] = label
        for l in Y.neighbors(label):
            if l != parent and l != skip:
                visit(r, l, label)
    visit(p, b, None)
    return ids


def branching(Y, a, v):
    F, T = {0: a}, Tree()
    for b in Y.neighbors(a):
        if b != v:
            copy_at(T, F, Y, 0, b)
    return F, T


def merged(Y, a, v, leaves):
    """All edges of the auxiliary rooted tree have their own support bit.
    A new lift of v uses the union of two root paths plus one private bit.
    """
    assert len(Y.neighbors(v)) == 1
    w = Y.neighbors(v)[0]
    F, T = {0: a}, Tree()
    clean, detour = [], []
    for b in leaves:
        C = copy_at(T, F, Y, 0, a, skip=v)
        B = copy_at(T, F, Y, C[b], b, skip=v)
        clean.append(C[w])
        detour.append(B[w])
    for i, p in enumerate(clean):
        F[p | detour[(i + 1) % len(leaves)] | T.bit()] = v
    return F



def brute_table(domain):
    """Precompute direct minimization over every subset of the ordered domain."""
    out = []
    for x in domain:
        parents = [sum(1 << i for i, t in enumerate(domain)
                       if t != z and between(x, t, z)) for z in domain]
        out.append([sum(1 << i for i, p in enumerate(parents)
                        if S >> i & 1 and not p & S) for S in range(1 << len(domain))])
    return out


def all_small_maps():
    """Enumerate every legal subspace of the 3-cube and every surjection
    to the full 2-cube. Missing states are assigned -1 in the enumeration.
    Project minima directly for all pairs, then test every surviving map.
    """
    X = tuple(range(8))
    Y = tuple(range(4))
    tests = sorted(range(1, 16), key=int.bit_count)
    rx, ry = brute_table(X), brute_table(Y)
    tested, survivors, full, full_survivors = 0, 0, 0, 0
    for labels in product(range(-1, 4), repeat=8):
        if any(i not in labels for i in Y):
            continue
        tested += 1
        is_full = -1 not in labels
        full += is_full
        fibers = [0] * 4
        for i, v in enumerate(labels):
            if v >= 0:
                fibers[v] |= 1 << i
        def agrees(G):
            preimage = sum(fibers[i] for i in Y if G >> i & 1)
            for i, a in enumerate(labels):
                if a < 0:
                    continue
                m = rx[i][preimage]
                p = sum(1 << j for j in Y if fibers[j] & m)
                if p != ry[a][G]:
                    return False
            return True
        if all(agrees(G) for G in tests if G.bit_count() == 2):
            assert all(agrees(G) for G in tests)
            survivors += 1
            full_survivors += is_full
    assert full == 40824
    assert tested == sum(comb(4, i) * (-1)**i * (5-i)**8 for i in range(5))
    print(f"3-bit subsets onto full 2-cube: {tested:,} surjections, "
          f"{survivors:,} pass all pairs, all of these pass all goals.")
    print(f"  Full detailed cube subset: {full:,} surjections, {full_survivors:,} pass.")


def connected(f, T, Y):
    # Both spaces are trees. Test the component condition independently.
    V = set(f)
    while V:
        p = V.pop()
        a = f[p]
        stack, out = [p], set()
        while stack:
            r = stack.pop()
            for q in T.neighbors(r):
                if f[q] != a:
                    if f[q] not in Y.neighbors(a):
                        return False
                    out.add(f[q])
                elif q in V:
                    V.remove(q)
                    stack.append(q)
        if out != set(Y.neighbors(a)):
            return False
    return True


def all_small_trees():
    # Parent of vertex j is any vertex with a smaller index.
    def trees(n):
        for parents in product(*(range(i) for i in range(1, n))):
            T = Tree()
            ids = [0]
            for p in parents:
                ids.append(T.add(ids[p]))
            yield T, ids
    n, exact = 0, 0
    for Y, labels in trees(3):
        for T, X in trees(5):
            for seq in product(labels, repeat=len(X)):
                if len(set(seq)) < len(labels):
                    continue
                f = dict(zip(X, seq))
                n += 1
                ok = first_direct(f, X) is None
                assert ok == connected(f, T, Y)
                exact += ok
    print(f"Component test: {n:,} onto tree instances (5 to 3), {exact:,} exact.")


def check_star(k):
    f = parity_star(k)
    Y = set(f.values())
    nbits = max(f).bit_length()
    leaves = Y - {0}
    assert len(leaves) == k + 1
    for x in f:
        neighbors = [x ^ (1 << i) for i in range(nbits)]
        if x.bit_count() % 2:
            assert f[x] and all(f[t] == 0 for t in neighbors)
        else:
            assert not f[x]
            assert {f[t] for t in neighbors} == (leaves if x != 0 else leaves - {1})
    assert first_direct(f, [0]) == k + 1
    # Minimize via strict submasks, independently of the local proof.
    for x in f:
        lower = []
        for z in f:
            r = x ^ z
            s, labels = r, 0
            while s:
                s = (s - 1) & r
                labels |= f[x ^ s] if f[x ^ s] else (1 << (k + 1))
            lower.append(labels)
        enc = [v or 1 << (k+1) for v in f.values()]
        for G in subsets(Y):
            mask = sum(v or 1 << (k+1) for v in G)
            got = {f[z] for z, e in enumerate(enc) if mask & e and not mask & lower[z]}
            bad = (x == 0 and set(G) == leaves)
            assert (got != minima(f[x], G)) == bad
    print(f"Parity star: {nbits} bits, {k+1} leaves, all {len(f)*((1<<len(Y))-1):,} "
          "start-goal pairs, exactly one failure.")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit the -O flag).")
    all_small_maps()
    all_small_trees()
    for m in range(2, 8):
        f = fixed_full(m)
        assert analyze(f, [0])[:2] == (m+1, m)
        assert direct(f, 1, {0, 1 << m})[0] == {0, 1 << m}
        if m <= 3:
            assert first_direct(f, [0]) == m+1
    for m in range(2, 13):
        g = fixed_sparse(m)
        assert analyze(g, [0])[:2] == (m+1, m)
        assert first_direct(g, [0]) == m+1
    print("Fixed start: full target m=2..7, restricted target m=2..12.")
    for m in range(1, 9):
        f = grid(m)
        assert analyze(f)[:2] == (m+1, m)
        if m <= 5:
            assert first_direct(f, f) == m+1
        rf = row_quotient(f)
        assert analyze(rf)[:2] == (m+1, m)
        if m <= 3:
            assert first_direct(rf, rf) == m+1
    print("Grid and row quotient: all starts m=1..8, smallest failure m+1.")
    for k in range(2, 8):
        Y = Tree()
        leaves = [Y.add(0) for _ in range(k+1)]
        f, T = branching(Y, 0, leaves[0])
        assert not connected(f, T, Y)
        assert analyze(f)[:2] == (k+1, k)
        Y, v, leaves = comb_tree(k)
        f = merged(Y, 0, v, leaves)
        assert analyze(f)[2] == {(0, v): k+1}
        if k <= 3:
            assert first_direct(f, f) == k+1
        assert len(extensions(set(Y.children),0,v)) == k
        print(f"Tree copies and merged paths k={k}: {len(f)} states in merged example, "
              f"unique failing (start, target), minimum {k+1}.")
    for k in (2, 3):
        check_star(k)
    print("All checks passed.")


if __name__ == "__main__":
    main()
