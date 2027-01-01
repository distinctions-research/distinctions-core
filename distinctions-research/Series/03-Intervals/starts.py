"""Direct tests of the literal requests and the weight-layer construction."""
from itertools import product
from math import comb, sqrt
from check import brute_table, direct, minima, subsets


def literals():
    R = brute_table(range(8))
    ok, onto, partial = 0, 0, 0
    for values in product(range(4),repeat=8):
        if len(set(values)) != 4:
            continue
        onto += 1
        # Exactness on every goal evaluated directly by comparisons of masks.
        def passes(goal):
            pre = sum(1 << i for i,v in enumerate(values) if v in goal)
            for x,a in enumerate(values):
                m = R[x][pre]
                got = {v for i,v in enumerate(values) if m >> i & 1}
                if got != minima(a,goal):
                    return False
            return True
        results = [[passes({v for v in range(4) if (v >> j) & 1 == b})
                    for b in (0,1)] for j in (0,1)]
        exact = all(passes(G) for G in subsets(range(4)))
        assert all(results[0]) == all(results[1]) == exact
        ok += exact
        partial += results[0][0] and results[1][0] and not exact
    assert partial > 0
    print(f"Literals: {onto:,} onto maps, {ok} pass both polarities of either bit. "
          f"{partial} inexact maps pass the two zero requests.")


def layers(t):
    D = 2*t+1
    n = 1 << D
    f = {}
    for x in range(n):
        w = x.bit_count()
        L = 1 + ((x & ((1 << t)-1)).bit_count() % 2)
        f[x] = 0 if w < t-1 else 3 if w > t+2 else L if w in (t-1,t+2) else 1+(w-t)
    assert set(f.values()) == {0,1,2,3}
    possible = tuple(subsets(range(4)))
    fail = 0
    # Every strict subedit of a change is a submask of the changed bits.
    for x in f:
        lower = []
        for z in f:
            d = x ^ z
            s, labels = d, 0
            while s:
                s = (s-1) & d
                labels |= 1 << f[x ^ s]
            lower.append(labels)
        bad = False
        for G in possible:
            mask = sum(1 << j for j in G)
            got = {f[z] for z in f if f[z] in G and not mask & lower[z]}
            if t == 2:
                assert got == direct(f,x,G)[0]
            if got != minima(f[x],G):
                bad = True
                break
        fail += bad
        assert not bad or t-1 <= x.bit_count() <= t+2
    mass = sum(comb(D,j) for j in range(t-1,t+3))
    print(f"Layers: D={D}, {fail}/{n} starts fail, "
          f"all {n-mass} outside the four middle layers pass every goal.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit the -O flag).")
    literals()
    for t in (2,3,4):
        layers(t)
    for t in (50,500,5000,50000):
        D = 2*t+1
        # Four central layers. The two outside ones have t/(t+2) of the peak.
        eta = (2*comb(D,t)*(2*t+2))/((t+2)*(1 << D))
        print(f"D={D}: analytic pass fraction >= {1-eta:.9f}, "
              f"distance >= {sqrt(2)-1-eta:.9f} (rounded).")
    print("All start checks passed.")
