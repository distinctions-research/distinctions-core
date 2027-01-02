"""Independent integer power iteration for the five-worker test vectors."""
from itertools import product, combinations
from fractions import Fraction

def graph():
    words = [w for w in product(range(2), repeat=4) if sum(w) == 2]
    basis = [(w, tuple(-1 if j in pair else 1 for j in range(5)))
             for w in words for pair in combinations(range(5), 2)]
    nbr = [[] for _ in basis]
    for i, (word, signs) in enumerate(basis):
        for p in range(3):
            if word[p:p+2] != (1, 0):
                continue
            u = word[:p]+(0, 1)+word[p+2:]
            x, y, z = signs[p:p+3]
            for triple in ((z, y, x), (z, x, y)):
                j = basis.index((u, signs[:p]+triple+signs[p+3:]))
                nbr[i].append(j)
                nbr[j].append(i)
    assert len(basis) == 60 and sum(map(len, nbr)) == 240
    assert sum(w[1] != w[2] and s[1] != s[3] for w, s in basis) == 24
    return basis, nbr

def enclosure(a, b, scale=10**18):
    basis, nbr = graph()
    diag = [10*len(js)+a*s[0]+b*s[-1] for js, (_, s) in zip(nbr, basis)]
    v = [10**26]*60
    for k in range(30000):
        hv = [d*vi-10*sum(v[j] for j in js) for d, vi, js in zip(diag, v, nbr)]
        if k % 100 == 0:
            q = [Fraction(t, 20*x) for t, x in zip(hv, v)]
            l, h = min(q)*scale, max(q)*scale
            low = l.numerator//l.denominator
            high = -((-h.numerator)//h.denominator)
            if high-low == 1:
                assert min(v) > 0
                return v, low, high
        y = [100*vi-ti for vi, ti in zip(v, hv)]
        mx = max(y)
        v = [yi*10**26//mx for yi in y]
    raise ArithmeticError("Increase the iteration limit")

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    low = high = 0
    for a, b in product((1, 3), repeat=2):
        v, l, h = enclosure(a, b)
        print(f'{a}{b}   [{l}, {h}] / 10^18')
        print(' '.join(map(str, v)))
        if a == b:
            low += l
            high += h
        else:
            low -= h
            high -= l
    print(f'M    [{low}, {high}] / 10^18')
    assert (low, high) == (6856328534563805, 6856328534563809)
