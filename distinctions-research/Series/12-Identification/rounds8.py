"""Checks of the round bounds in How many experiments are enough?
Small instances only. Enumerating basis candidates here
is for independent verification, not the polynomial queue in the text.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random


def subsets(s):
    for i in range(len(s)+1):
        yield from combinations(s, i)


def inverse(a):
    n = len(a)
    a = [[F(x) for x in row]+[F(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for k in range(n):
        p = next(i for i in range(k, n) if a[i][k])
        a[k], a[p] = a[p], a[k]
        a[k] = [x/a[k][k] for x in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                a[i] = [x-a[i][k]*y for x, y in zip(a[i], a[k])]
    return [row[n:] for row in a]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def basis(support):
    piv = {}
    ret = []
    for s in subsets(range(len(support[0]))):
        row = [prod(p[i] for i in s) for p in support]
        v = list(map(F, row))
        for i, b in piv.items():
            if v[i]:
                v = [x-v[i]*y for x, y in zip(v, b)]
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            piv[i] = [x/v[i] for x in v]
            ret.append((s, row))
            if len(ret) == len(support):
                return ret
    raise AssertionError("basis did not span")


@lru_cache(None)
def coefficient(r, size):
    # Fourier coefficient of the one-column price on r names.
    return sum(F(3*r-min(u.count(1), u.count(-1)), r)*prod(u[:size])
               for u in product((-1, 1), repeat=r))/2**r


def recover(m, k, oracle):
    t = 2*((k.bit_length()+1)//2)
    pivots = []
    known = {}
    samples = {}
    counts = Counter({(): k})
    x = 0
    for _ in range(min(k, m)):
        # Construct the entire next round before invoking the oracle.
        j = len(pivots)
        pairs = [tuple(sorted((x, i))) for i in range(m)
                 if i not in pivots and i != x]
        tests = set(pairs)
        requests = []
        if j:
            patterns = sorted(counts)
            b = basis(patterns)
            assert len([1 for s, _ in b if len(s) <= 1]) == j
            for s, row in b:
                names = tuple(pivots[i+1] for i in s) + (x,)
                if len(names) % 2:
                    names = (0,) + names
                key = tuple(sorted(names))
                if key not in samples:
                    tests.add(key)
                requests.append((s, row, key))
        assert all(0 < len(key) <= t for key in tests)
        assert not tests.intersection(samples)
        assert len(tests) <= (m-1-j) + (k-j if j else 0)
        samples.update(oracle(sorted(tests)))
        known[x, x] = k
        for i, y in pairs:
            z = round(2*samples[i, y]-5*k)
            known[i, y] = known[y, i] = 2*z-k
        if j:
            # Decode all extension moments, with the top residue from §1.
            extension = {}
            for s, row, key in requests:
                r = len(key)
                lower = F(0)
                total = 0
                for a in subsets(s):
                    for include_new in (False, True):
                        if include_new and a == s:
                            continue
                        if include_new:
                            moment = extension[a]
                        else:
                            moment = sum(counts[p]*prod(p[i] for i in a)
                                         for p in patterns)
                        size = len(a)+include_new
                        size += size % 2
                        if size <= r:
                            # For even |s|+1 the anchor is absent.
                            if 0 not in key and (len(a)+include_new) % 2:
                                continue
                            total += moment
                            lower += coefficient(r, size)*moment
                est = (samples[key]-lower)/coefficient(r, r)
                mod = 2**(r-1)
                extension[s] = mod*round((est+total)/mod)-total
            inv = inverse([row for s, row, key in requests])
            new = Counter()
            for p, z in zip(patterns, inv):
                sm = dot(z, list(extension.values()))
                for sign in (1, -1):
                    value = (counts[p]+sign*sm)/2
                    assert value.denominator == 1 and value >= 0
                    if value:
                        new[p+(sign,)] = int(value)
            counts = new
        pivots.append(x)
        inv = inverse([[known[i, y] for y in pivots] for i in pivots])
        coefs, residual = [], []
        for i in range(m):
            g = [known[i, y] for y in pivots]
            c = [dot(row, g) for row in inv]
            coefs.append(c)
            residual.append(k-dot(g, c))
        if not any(residual):
            columns = sorted(tuple(dot(c, (1,)+p) for c in coefs)
                             for p in counts.elements())
            assert len(samples) <= k*(m-1)
            return columns, len(samples), len(pivots)
        x = residual.index(max(residual))
    raise AssertionError("rank bound failed")


def check(rows):
    m, k = len(rows), len(rows[0])
    issued = set()
    rounds = []

    def oracle(panel):
        assert not issued.intersection(panel)
        issued.update(panel)
        rounds.append(len(panel))
        reply = {}
        for s in panel:
            r = len(s)
            ones = [sum(rows[i][j] == 1 for i in s) for j in range(k)]
            price = 3*k-F(sum(min(w, r-w) for w in ones), r)
            reply[s] = price + F((-1)**(len(rounds)+sum(s))*249, 1000)
        return reply

    col, tests, nrounds = recover(m, k, oracle)
    assert col == sorted(tuple(v*p[0] for v in p) for p in zip(*rows))
    assert nrounds == len(rounds) and tests == len(issued)
    return tests, nrounds


def parity():
    # Test final-round completions on h selected rows, one anchor, one
    # filler row, and two earlier frozen rows with disjoint negative blocks.
    for h in range(2, 8):
        l = 2**(h-2)
        plus = (1,)*(h+4)
        shared = [plus[:i]+(-1,)+plus[i+1:] for i in range(h+1, h+4)]*l
        a, b = [[p+(1,)*4 for p in product((-1, 1), repeat=h)
                 if prod(p) == sign]+shared for sign in [-1, 1]]
        assert all(sum(u[i] < 0 for u in a) == l for i in range(h))
        assert Counter(a) != Counter(b)
        for i in range(h):
            drop = lambda cols: Counter(u[:i]+u[i+1:] for u in cols)
            assert drop(a) == drop(b)
        assert len(a) == 5*l


def main():
    assert __debug__
    n = 0
    peaks = {}
    for m, k in [(5, 2), (4, 3), (3, 4)]:
        for tail in product((-1, 1), repeat=(m-1)*k):
            rows = [(1,)*k]+[tail[i:i+k] for i in range(0, len(tail), k)]
            tests, rounds = check(rows)
            peaks[k] = max(peaks.get(k, (0, 0)), (tests, rounds))
            n += 1
    print("Oriented tables recovered:", n, "peak tests and associated rounds:", peaks)
    rng = Random(4567)
    more = 0
    for k in [1, 2, 3, 4, 5, 6, 7, 8, 9, 12]:
        for m in [2, 8, 13]:
            for _ in range(3):
                check([tuple(rng.choice([-1, 1]) for _ in range(k)) for _ in range(m)])
                more += 1
    # Make the last pivot depend on the top moment. Each proper
    # restriction of the nonconstant rows agrees for both parities.
    for sign in [1, -1]:
        cols = [(1,)+u+(sign*prod(u),)
                for u in product([-1, 1], repeat=4)]
        used, rounds = check(list(zip(*cols)))
        assert rounds == 6 and used == 31  # uniform six-name test included
    # Duplicated rows and columns, some complemented.
    rows = [(1,)*8, (1, -1)*4, (1, 1, -1, -1)*2]
    used, rounds = check(rows*2 + [tuple(-x for x in row) for row in rows])
    assert rounds == 3
    parity()
    print("Random tables recovered:", more, "parity checks through h=7")


if __name__ == '__main__':
    main()
