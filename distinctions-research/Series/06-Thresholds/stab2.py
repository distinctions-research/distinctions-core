"""Finite checks for private selection, flow and the monotone estimate.

Python 3.10+, standard library. Large dimensions use integer counts and the
scalar inequalities from the construction. Smaller tests enumerate entire
truth tables or solve small integral flows directly.
"""
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import exp, log
from random import Random


def selector_tails():
    for h in range(2, 129):
        n, k, L = 1 << h, 64*h, 1 << (2*h)
        count = 1 << k
        # Integer binomial coefficients and their cumulative counts.
        cdf = [1]
        term = 1
        for j in range(k):
            term = term*(k-j)//(j+1)
            cdf.append(cdf[-1]+term)
            if cdf[-1]*L > count:
                break
        T = len(cdf)-2
        assert T >= 24*h and cdf[T]*L <= count < cdf[T+1]*L
        assert all(cdf[j+1] <= 3*cdf[j] for j in range(T-2,T+1))
        assert cdf[T-2]*27*L > count
        assert T < 28*h and (cdf[T]-cdf[T-1])*9 >= 2*cdf[T]
        if h <= 5:
            # Activation probability of the very last line.
            assert (81*L*cdf[T-2]*(count-cdf[T])**(L-1) > count**L)
        # Every line has n potential opponents, each requiring one extreme.
        assert F(2*n*cdf[T], count*n) <= F(2,n*n)
        assert F(2*k*L*cdf[T], count) <= 2*k
        if h in (2,8,32,128):
            print(f"h={h}, k={k}, T={T}, L*F(T-2)={L*cdf[T-2]/count:.6f}.")
    error = (1-exp(-(1-exp(-2))))/2
    assert error > .25
    print(f"Integer selector tails h=2..128. Error lower bound {error:.8f}.")


def check_arrays():
    for h in range(2,7):
        n = 1 << h
        # Each pair of line labels occurs at most once. Every line has n cells.
        pairs = set()
        counts = [[0]*(n*n) for _ in range(2)]
        for plane, r, c in product(range(n), repeat=3):
            a, b = plane*n+r, plane*n+c
            assert (a,b) not in pairs
            pairs.add((a,b))
            counts[0][a] += 1
            counts[1][b] += 1
        assert len(pairs) == n**3 and all(set(row)=={n} for row in counts)
    for h in range(2,7):
        n = 1 << h
        for biases in product(range(5), repeat=h):
            p = q = 1
            for b in biases:
                p *= b
                q *= 4-b
            assert n*n*p*q <= 4**(2*h)
        # Check both extremal flags for every subset of known bits in one cell.
        for target in (0, n-1):
            for keep in range(n):
                sums = [0]*n
                for x in range(n):
                    sums[x & keep] += 1-2*(x == target)
                assert sum(map(abs,sums)) == (n if keep==n-1 else n-2)
        assert all((1-2/n)**r <= 1-(1-exp(-2))*r/n+1e-14 for r in range(n+1))
    # One full four-cell line, every assignment of its eight data positions.
    signs = [(-1)**sum((x >> j) & 3 == 0 for j in range(0,8,2))
             for x in range(256)]
    for keep in range(256):
        sums = [0]*256
        for x,v in enumerate(signs):
            sums[x & keep] += v
        r = sum((keep >> j) & 3 != 3 for j in range(0,8,2))
        assert sum(map(abs,sums)) == 256 >> r
        # OR instead of parity. Direct uniform conditional variance.
        masses = [0]*256
        bin_size = 1 << (8-keep.bit_count())
        for x in range(256):
            masses[x & keep] += any((x >> j) & 3 == 0 for j in range(0,8,2))
        var = sum(a*(bin_size-a) for a in masses)/(bin_size*256)
        assert var >= (3/4)**4*(1-exp(-r/8))
    print("Grid incidences and five-point product biases h=2..6. Full line h=2, parity and OR.")


def selector_edits(increasing=False):
    # Two three-bit selector words, T=2 and two distinct two-bit cells.
    # Vary the signs of all untouched cells to model arbitrary line parities.
    def answer(x, offset):
        if increasing:
            # Raw column function, decreasing in data and increasing in private bits.
            weights = [(x >> (3*j) & 7).bit_count() for j in range(2)]
            if min(weights)>2:
                return 1, None
            if min(weights)<2 or weights.count(2)>1:
                return 0, None
            j = weights.index(2)
            cell = (x >> (6+2*j)) & 3
            return (cell==0) or ((offset >> j) & 1), j
        for j in range(2):
            w = ((x >> (3*j)) & 7).bit_count()
            if w <= 2:
                if w:
                    return w-1, None
                cell = (x >> (6+2*j)) & 3
                return (cell==0) ^ ((offset >> j) & 1), j
        return 0, None
    total = 0
    for offset in range(4):
        tab = [answer(x,offset) for x in range(1024)]
        for x, (start, _) in enumerate(tab):
            if increasing:
                for i in range(10):
                    y = x | (1 << i)
                    assert (tab[y][0] >= start if i<6 else tab[y][0] <= start)
            contains = bytearray(1024)
            for mask in range(1,1024):
                # Does a proper submask already toggle the bit?
                bits = mask
                while bits:
                    b = bits & -bits
                    if contains[mask ^ b]:
                        contains[mask] = 1
                        break
                    bits ^= b
                if not contains[mask] and tab[x ^ mask][0] != start:
                    contains[mask] = 1
                    if mask >> 6:
                        total += 1
                        j = tab[x ^ mask][1]
                        assert j is not None
                        weight = ((x >> (3*j)) & 7).bit_count()
                        if not increasing:
                            assert weight < 2
                        elif not start:
                            assert weight <= 2
                        shift = 6+2*j
                        assert (mask & ~(3 << shift)) >> 6 == 0
                        old = (x >> shift) & 3
                        new = ((x ^ mask) >> shift) & 3
                        if increasing and start:
                            assert old == 0 and new.bit_count()==1
                        if (old == 3) != (new == 3):
                            assert old == 3 and new == 0
    label = "Monotone" if increasing else "Ordered"
    print(f"{label} two-line selector: {total:,} minimal data edits across 4,096 starts and offsets.")


def disjoint_events():
    # On one cell, any occupied flag forces a failed literal if both flags
    # are nonempty. Check by direct inclusion-minimal edits, not by a count.
    checked = 0
    for h in (2,3):
        m = 1 << h
        for colors in product(range(3), repeat=m):
            if not (1 in colors and 2 in colors):
                continue
            for x,a in enumerate(colors):
                if not a:
                    continue
                masks = [x ^ y for y,b in enumerate(colors) if b == 3-a]
                minimal = [w for w in masks if not any(z != w and (z & w)==z for z in masks)]
                assert minimal and all(colors[x ^ w] == 3-a for w in minimal)
                checked += 1
    print(f"Disjoint triggers on two- and three-bit words: {checked:,} occupied starts.")


def maxflow(p,q,m):
    # Two private states per side, m elementary outcomes per word after
    # padding. Measure capacities in units of 1/(2m).
    source, sink = 0, 5+len(p[0])
    size = sink+1
    cap = [[0]*size for _ in range(size)]
    for a in range(2):
        cap[source][1+a] = cap[3+a][sink] = m
        for i in range(len(p[a])):
            cap[1+a][5+i] = p[a][i]
            cap[5+i][3+a] = q[a][i]
    while True:
        parent = [-1]*size
        parent[source] = source
        todo = deque([source])
        while todo:
            u = todo.popleft()
            for v,c in enumerate(cap[u]):
                if c and parent[v] < 0:
                    parent[v] = u
                    todo.append(v)
        if parent[sink] < 0:
            break
        v, delta = sink,m
        while v != source:
            delta = min(delta, cap[parent[v]][v])
            v = parent[v]
        v = sink
        while v != source:
            u = parent[v]
            cap[u][v] -= delta
            cap[v][u] += delta
            v = u
    f = [[cap[5+i][1+a] for i in range(len(p[0]))] for a in range(2)]
    g = [[cap[3+b][5+i] for i in range(len(p[0]))] for b in range(2)]
    return f,g


def flows():
    rng = Random(107)
    m, N = 16, 6
    cells = range(N)
    for _ in range(500):
        # Each private value gets its own event inside a disjoint alphabet.
        split = [rng.randrange(m+1) for i in cells]
        p = [[rng.randrange(x+1) for x in split] for _ in range(2)]
        q = [[rng.randrange(m-x+1) for x in split] for _ in range(2)]
        f,g = maxflow(p,q,m)
        col = [sum(t) for t in zip(*f)]
        assert col == [sum(t) for t in zip(*g)]
        assert all(sum(row)<=m for row in f+g)
        cuts = []
        for mask in range(1 << N):
            left = sum(min(m,sum(row[i] for i in cells if not mask >> i & 1)) for row in p)
            right = sum(min(m,sum(row[i] for i in cells if mask >> i & 1)) for row in q)
            cuts.append(left+right)
        assert min(cuts)==sum(col)
        delta = max(2*p[a][i]*q[b][i] for a,b,i in product(range(2),range(2),cells))
        collision = 0
        for a,b in product(range(2),repeat=2):
            same = [i for i in cells if f[a][i] and g[b][i]]
            H = sum(f[a][i]+g[b][i] for i in same)
            c = sum(f[a][i]*g[b][i] for i in same)
            collision += c
            assert 8*c*c <= delta*H*H and H <= 2*m
            clean = F(1)
            for i in same:
                clean *= F(m-p[a][i]-q[b][i],m)
            assert 1-float(clean)+1e-14 >= (1-exp(-2))*H/(2*m)
        assert collision == sum(x*x for x in col)
        assert sum(col)**2 <= N*collision
    print("500 integral networks: min cuts, flows, collision and bad-start inequalities.")


def monotone():
    N = 16
    tables = []
    for mask in range(1 << N):
        if any((mask >> x & 1) and not (mask >> (x | (1 << j)) & 1)
               for x in range(N) for j in range(4)):
            continue
        inf = [sum((mask >> x ^ mask >> (x ^ (1 << j))) & 1 for x in range(N))
               for j in range(4)]
        tables.append((mask,inf))
    assert len(tables)==168
    for (a,u),(b,v) in product(tables, repeat=2):
        cov = 4*(N*(a & b).bit_count()-a.bit_count()*b.bit_count())/(N*N)
        weights = [x*y/(N*N) for x,y in zip(u,v) if x*y]
        assert cov >= sum(w/(16*(1-log(w))) for w in weights)
    print(f"Monotone signs: {len(tables)**2:,} ordered pairs on four inputs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    selector_tails()
    check_arrays()
    selector_edits()
    selector_edits(increasing=True)
    disjoint_events()
    flows()
    monotone()
    print("All private-selection checks passed.")
