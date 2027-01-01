"""Finite checks for §§20–20.3. Run next to geo2.py without optimization."""
from functools import lru_cache
from itertools import product
from geo2 import between, bits


def acyclic(I, a, v, C):
    """Construct all directed edges in §20, then repeatedly remove sinks."""
    nodes = C & ~(1 << v)
    adj = {p: set() for p in bits(nodes)}
    for p in adj:
        for r in bits(C):
            for q in bits(I[p][r] & nodes & ~(1 << p)):
                if any(I[q][d] & (1 << v) for d in bits(I[a][r])):
                    adj[p].add(q)
    gone = set()
    while True:
        new = {p for p in adj if adj[p] <= gone} - gone
        if not new:
            return len(gone) == len(adj)
        gone.update(new)


def ranks(Y):
    """Compute both ranks by closing every one-point extension."""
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

    R = [0, 0]
    for a, v in product(V, repeat=2):
        P = I[a][v]
        U = sum(1 << y for y in V if y != v and I[a][y] & (1 << v))
        strict = {close(P | 1 << j) for j in V if not (P | U) & (1 << j)}
        strict = {H for H in strict if not H & U}
        E = [H for H in strict if not any(F != H and not F & ~H for F in strict)]
        # Deleting extensions can turn a sink into a nonsink, never conversely.
        if not E or any(all(H & ~I[a][y] for H in E) for y in bits(U)):
            continue
        R[0] = max(R[0], len(E))
        F = [H for H in E if acyclic(I, a, v, H)]
        if not any(all(H & ~I[a][y] for H in F) for y in bits(U)):
            R[1] = max(R[1], len(F))
    return tuple(R)


def direct():
    # Every map from the square to the cube, taking its image as the legal set.
    count = lifts = 0
    for f in product(range(8), repeat=4):
        Y = sorted(set(f))
        I = {a: {v: sum(1 << t for t in Y if between(a,t,v)) for v in Y} for a in Y}
        pairs = [(x,z,[i for i in range(4) if between(x,i,z)])
                 for x,z in product(range(4), repeat=2)]
        C = {(x,z): sum(1 << e for e in {f[t] for t in B}) for x,z,B in pairs}
        if any(I[f[x]][f[z]] & ~C[x,z] for x,z,B in pairs):
            continue
        count += 1
        for x,z,B in pairs:
            if any(f[t] == f[z] and t != z for t in B):
                continue
            assert acyclic(I, f[x], f[z], C[x,z])
            lifts += 1
    print(f'Square to cube: {count} maps with coverage, {lifts} minimal-lift intervals.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    direct()
    for d, holes in [(3,{7}),(3,{0,7}),(4,{15}),(4,{0,7}),(4,{0,15})]:
        assert all((i^j).bit_count() >= 3 for i,j in product(holes, repeat=2) if i != j)
        Y = sorted(set(range(1 << d))-holes)
        result = ranks(Y)
        assert result == (int(any(((1 << d)-1)^i not in holes for i in holes)), 0)
        print(f'Dimension {d} with holes {sorted(holes)}, ranks {result}.')
    for m,n in [(2,3),(3,3),(2,4)]:
        Y = [(x << n) | y for x,y in product(range(1 << m),range(1 << n))
             if y not in (0, (1 << n)-1) or x in (0, (1 << m)-1)]
        assert ranks(Y) == (m, 0)
        print(f'Blocks {m}+{n}, {len(Y)} words, ranks ({m},0).')
    for Z in ([0,1,3], [1,2,4,8], list(range(7))):
        plain, filtered = ranks(Z)
        W = [x | (y << 3) for x,y in product(range(7),Z)]
        assert ranks(W) == (1+plain, filtered)
        print(f'Punctured cube times {len(Z)} states, ranks {(1+plain,filtered)}.')
