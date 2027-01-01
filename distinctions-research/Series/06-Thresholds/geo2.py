"""Independent finite checks for §§16-19. Python 3, standard library only."""
from functools import lru_cache
from itertools import product


def bits(i):
    while i:
        b = i & -i
        yield b.bit_length() - 1
        i ^= b


def between(x, y, z):
    return (x ^ y) & ~(x ^ z) == 0


def geometry(Y):
    """Compute extensions and arrows directly from intervals on integer words."""
    n = len(Y)
    V = range(n)
    I = [[sum(1 << j for j in V if between(x, Y[j], z)) for z in Y] for x in Y]

    @lru_cache(None)
    def close(S):
        done = 0
        while S != done:
            i = next(bits(S ^ done))
            for j in bits(done):
                S |= I[i][j]
            done |= 1 << i
        return S

    K, R = 0, 0
    signature = {}
    for a, v in product(V, repeat=2):
        P = I[a][v]
        U = sum(1 << y for y in V if y != v and I[a][y] & (1 << v))
        strict = {close(P | 1 << j) for j in V if not (P | U) & (1 << j)}
        strict = {H for H in strict if not H & U}
        minimal = [H for H in strict if not any(F != H and not F & ~H for F in strict)]
        sink = not any(all(H & ~I[a][y] for H in minimal) for y in bits(U))
        k = len(minimal)
        signature[Y[a], Y[v]] = k, sink
        K = max(K, k)
        if sink:
            R = max(R, k)
    return K, R, signature


def levels(left, gap, right, n):
    return [(((1 << i) - 1) << n) | x for i in range(left + gap + right)
            for x in range(1 << n if i < left or i >= left + gap else 1)]


def check_product(Y, Z):
    p = max(Y).bit_length()
    encode = lambda a, b: a | (b << p)
    K, R, F = geometry(Y)
    L, S, G = geometry(Z)
    M, T, H = geometry([encode(a, b) for a, b in product(Y, Z)])
    assert (M, T) == (K + L, R + S)
    for (a, v), (k, f) in F.items():
        for (b, w), (l, g) in G.items():
            assert H[encode(a,b), encode(v,w)] == (k + l, f and g)
    return len(H)


def scalar(h):
    # Seven-bit alphabet of §19 of Local evidence and global computation.
    # Extend the first factor to a four-level chain by one negative step.
    f = {0: 0, 63: 1}
    for j in (0, 1):
        a = 4 << (2*j)
        f[64 + (1 << j)] = 0
        for s in range(1, h + 1):
            f[64 + (1 << j) + a + 128*((1 << (s-1))-1)] = -s
        f[64 + 3 + a] = 0
        f[64 + 3 + 3*a] = 1
    return f


def small_witness():
    # A state of the seven-point factor is (level, remaining bit).
    # Only level -1 loses its remaining-bit-one word.
    A, B = scalar(2), scalar(1)
    f = {u | (v << 8) | (b << 15): (A[u], B[v], b)
         for u, v, b in product(A, B, range(2))
         if ((u | v) & 64 or u == v == 0) and (A[u] != -1 or b == 0)}
    Y = set(f.values())
    assert len(Y) == 21

    def inside(a, t, v):
        return all(min(i, j) <= h <= max(i, j) for i, h, j in zip(a, t, v))

    boxes = {(a,v): {t for t in Y if inside(a,t,v)} for a,v in product(Y, repeat=2)}
    rivals = {(-1,0,0), (0,-1,0)}
    goal = rivals | {(1,1,0)}
    assert not (boxes[f[0], (1,1,0)] & rivals)
    for x, a in f.items():
        projections = {v: [] for v in Y}
        for z, v in f.items():
            C = {w for y, w in f.items() if between(x, y, z)}
            assert C >= boxes[a,v]
            projections[v].append(C)
        # Every possible competing label can be individually avoided.
        for v in Y:
            assert set.intersection(*projections[v]) == boxes[a,v]
        if not x:
            assert all(C & rivals for C in projections[1,1,0])
            assert len(goal) == 3
    return len(f)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    examples = 0
    for t in product((1,2), (1,2,3), (1,2), range(4)):
        K, R, _ = geometry(levels(*t))
        assert R == 1
        examples += 1
    print(f'{examples} layer spaces have R=1.')
    for m in (2,3,4):
        Y = levels(2,1,1,m-1)
        K, R, _ = geometry(Y)
        assert K >= m
        print(f'{len(Y)} states, K={K}, R={R}.')
    sleeve = levels(2,1,1,1)
    factors = ([0,1], [0,1,3], [1,2,4,8], [0,1,2,3], sleeve)
    total = sum(check_product(sleeve, Z) for Z in factors)
    print(f'Counts and terminality agree at all {total:,} ordered pairs in five products.')
    n = small_witness()
    print(f'Seven states times a path, {n} detailed states. All pairs pass. The triple fails.')
