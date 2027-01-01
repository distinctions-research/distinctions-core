"""Finite checks and a bounded realization algorithm for §§18–20.
Uses only Python 3.10+ standard library. Integer masks encode sets and cuts.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def between(x, y, z):
    return not ((x ^ y) & ~(x ^ z))


def table(Y):
    return tuple(tuple(sum(1 << j for j, y in enumerate(Y) if between(x, y, z))
                       for z in Y) for x in Y)


def geometries(n):
    """Every Boolean interval table on n named labels, up to repeated cuts."""
    cuts = tuple(range(2, 1 << n, 2))
    tables = set()
    for mask in range(1 << len(cuts)):
        words = tuple(sum(1 << j for j in bits(mask) if cuts[j] >> i & 1)
                      for i in range(n))
        if len(set(words)) == n:
            tables.add(table(words))
    return tables


def closure(I):
    @lru_cache(None)
    def close(S):
        done = 0
        while done != S:
            i = next(bits(S ^ done))
            for j in bits(done):
                S |= I[i][j]
            done |= 1 << i
        return S
    return close


def candidates(I, close, a, v):
    P = I[a][v]
    U = sum(1 << y for y in range(len(I)) if y != v and I[a][y] >> v & 1)
    strict = {close(P | (1 << j)) for j in range(len(I)) if not ((P | U) >> j & 1)}
    strict = {H for H in strict if not H & U}
    minimal = [H for H in strict if not any(F != H and not F & ~H for F in strict)]
    return U, minimal


def edges(I, close, a, v, C, stronger):
    graph = {p: set() for p in bits(C & ~(1 << v))}
    for p in graph:
        for r in bits(C):
            for q in bits(I[p][r] & C & ~((1 << v) | (1 << p))):
                if stronger:
                    forced = (close(I[a][q] | I[a][r]) >> v) & 1
                else:
                    forced = any(I[q][d] >> v & 1 for d in bits(I[a][r]))
                if forced:
                    graph[p].add(q)
    return graph


def acyclic(graph):
    removed = set()
    while True:
        new = {p for p in graph if graph[p] <= removed} - removed
        if not new:
            return len(removed) == len(graph)
        removed.update(new)


def ranks(Y):
    I = table(Y)
    close = closure(I)
    bound = [0,0]
    maxima = [set(),set()]
    for a,v in product(range(len(I)), repeat=2):
        U, E = candidates(I, close, a, v)
        for k in range(2):
            survivors = [H for H in E if acyclic(edges(I, close, a, v, H, k))]
            terminal = not any(all(H & ~I[a][y] for H in survivors) for y in bits(U))
            if terminal and len(survivors) >= bound[k]:
                if len(survivors) > bound[k]:
                    maxima[k].clear()
                    bound[k] = len(survivors)
                maxima[k].add((Y[a],Y[v]))
    return tuple(bound), maxima


@lru_cache(None)
def masks(n):
    """A bit of a large integer represents one possible Boolean column."""
    row = range(n)
    B = [sum(1 << (c // 2) for c in range(0, 1 << n, 2) if c >> j & 1) for j in row]
    sep = {(s,t): B[s] ^ B[t] for s,t in combinations(row,2)}
    allcols = (1 << (1 << (n-1))) - 1
    ok = {(s,t,u): allcols ^ ((B[s]^B[u]) & (B[t]^B[u]))
          for s,t in combinations(row,2) for u in row}
    return B, allcols, sep, ok


def realize(I, f, inside):
    """Fixed names, fixed detailed rows. Row 0 is the start, row 1 the lift."""
    rows = range(len(f))
    B, C, sep, ok = masks(len(f))
    required = list(sep.values())
    for s in rows:
        outside = B[s] & ~B[1]
        if inside >> s & 1:
            C &= ~outside
        else:
            required.append(outside)
    options = []
    for s,t in combinations(rows,2):
        for q in bits(I[f[s]][f[t]] & ~((1 << f[s]) | (1 << f[t]))):
            witnesses = [ok[s,t,u] for u in rows if f[u] == q]
            if len(witnesses) == 1:
                C &= witnesses[0]
            else:
                options.append(witnesses)

    def search(C, k):
        if not all(P & C for P in required):
            return None
        if k == len(options):
            return C
        choices = {S & C for S in options[k]}
        for D in choices:
            # A choice leaving more columns can meet every later positive demand.
            if any(F != D and not D & ~F for F in choices):
                continue
            left = search(D, k+1)
            if left is not None:
                return left
        return None

    left = search(C,0)
    if left is not None:
        return [b & left for b in B]
    return None


def bounded(I, H, budget):
    """Search with at most budget repeated labels; the abstract endpoints are 0,1."""
    n = len(I)
    # 0..n-1 denotes an inside copy. n..2n-1 denotes an outside copy.
    roles = list(bits(H & ~2)) + list(range(n,2*n))
    for k in range(budget+1):
        for extra in combinations_with_replacement(roles, k):
            f = list(range(n)) + [e % n for e in extra]
            inside = H | sum(1 << (n+j) for j,e in enumerate(extra) if e < n)
            X = realize(I, f, inside)
            if X is not None:
                validate(I, H, X, f)
                return k, X, f
    return None


def validate(I, H, X, f):
    """Verify the words from scratch without using the chosen witnesses."""
    assert len(set(X)) == len(X) and set(f) == set(range(len(I)))
    assert (f[0], f[1]) == (0,1)
    for i,x in enumerate(X):
        for j,z in enumerate(X):
            labels = [f[t] for t,y in enumerate(X) if between(x,y,z)]
            image = sum(1 << q for q in set(labels))
            assert not I[f[i]][f[j]] & ~image
            if (i,j) == (0,1):
                assert image == H and labels.count(1) == 1


def check_small(n):
    counts = Counter()
    nonminimal = 0
    tables = geometries(n)
    for I in tables:
        close = closure(I)
        U, E = candidates(I, close, 0, 1)
        for H in E:
            result = bounded(I, H, 3)
            assert result is not None
            counts[result[0]] += 1
        if n <= 4:
            # Also test every nonminimal strict admissible convex enlargement.
            for H in range(1 << n):
                if H in E or H & U or I[0][1] & ~H or I[0][1] == H or close(H) != H:
                    continue
                assert bounded(I,H,3) is not None
                nonminimal += 1
    print(f'n={n}, interval tables={len(tables)}, minimal extensions={sum(counts.values())}, '
          f'extra words 0..3={tuple(counts[k] for k in range(4))}, '
          f'additional nonminimal extensions checked={nonminimal}.')
    return sum(counts.values())


def counterexamples():
    for Y in ((0,3,1,4,5,6), (0,3,1,5,6)):
        I = table(Y)
        close = closure(I)
        H = (1 << len(Y))-1
        U, E = candidates(I, close, 0, 1)
        assert not U and (H in E) == (len(Y)==6)
        weak = edges(I, close, 0, 1, H, False)
        strong = edges(I, close, 0, 1, H, True)
        assert acyclic(weak) and not acyclic(strong)
        assert Y.index(5) in strong[2] and 2 in strong[Y.index(5)]
        print(f'{len(Y)}-label example, old edges {sorted((Y[p],Y[q]) for p in weak for q in weak[p])}.')
    Y = (5,7,11,12,17,19,25,48,61)
    result, maxima = ranks(Y)
    assert result == (4,3)
    print(f'Nine-label ranks {result}, maximizing pairs {tuple(sorted(g) for g in maxima)}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    counterexamples()
    assert sum(check_small(n) for n in range(3,6)) == 6759
