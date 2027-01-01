"""Tests of the simultaneous approximation counterexample in Sections 7.2-7.3."""
from itertools import product
from math import exp
from fractions import Fraction as F
from check import minima, subsets


def component(x,h,s):
    mask = (1 << h)-1
    private = (1 << s)-1
    u = x & mask
    v = (x >> h) & private
    w = x >> (h+s)
    a = v.bit_count() == 1 or (v == 0 and u == 0)
    b = w.bit_count() == 1 or (w == 0 and u == mask)
    return int(a)+2*int(b)


def verify(h,s,n):
    width = h+2*s
    D = width*n
    N = 1 << D
    full = (1 << width)-1
    f = []
    suspect = set()
    for x in range(N):
        y = 0
        for i in range(n):
            z = (x >> (i*width)) & full
            y ^= component(z,h,s)
            if z in (0,(1 << h)-1):
                suspect.add(x)
        f.append(y)
    assert set(f) == set(range(4))
    tested = 0
    masks = [(G,sum(1<<a for a in G)) for G in subsets(range(4))]
    bad = set()
    for x in range(N):
        # Union of the labels on strict submasks by a subset recurrence.
        labels = [0]*N
        success = [0]*16
        for delta in range(N):
            d, below = delta, 0
            while d:
                b = d & -d
                below |= labels[delta ^ b]
                d ^= b
            y = 1 << f[x ^ delta]
            labels[delta] = below | y
            success[below] |= y
        for goal,g in masks:
            result = 0
            for below, outputs in enumerate(success):
                if not below & g:
                    result |= outputs & g
            wanted = sum(1 << y for y in minima(f[x],goal))
            if result != wanted:
                bad.add(x)
            tested += 1
    assert bad == suspect
    assert F(len(bad),N) == 1-(1-F(2,1<<width))**n
    # Give both private words to the predictor and vary its view of shared bits.
    p = F(1,1 << (h+s))
    for sets in product(range(1 << h), repeat=n):
        view = sum((full ^ ((1 << h)-1) | m) << (i*width) for i,m in enumerate(sets))
        r = sum(m != (1 << h)-1 for m in sets)
        for j in (0,1):
            signs = [0]*N
            for x,y in enumerate(f):
                signs[x&view] += 1-2*((y>>j)&1)
            assert F(sum(map(abs,signs)),N) == (1-2*p)**r
    print(f"h={h} s={s} n={n}: {tested:,} start-goal tests, {len(bad)}/{N} "
          f"exceptional starts, {1 << (h*n)} shared input views per parity.")


def biased():
    h,s = 2,2
    D=h+2*s
    table = [component(x,h,s) for x in range(1 << D)]
    count=0
    for law in product((F(0),F(1,3),F(1)),repeat=D):
        prob=[F(1)]
        for p in law:
            prob=[q*(1-p) for q in prob]+[q*p for q in prob]
        P=[sum(q for q,y in zip(prob,table) if y == j) for j in range(4)]
        cov=P[3]-(P[1]+P[3])*(P[2]+P[3])
        pred=F(-1)
        for i,p in enumerate(law):
            pred*=p*(1-p) if i<h else 1-p
        assert pred == cov and abs(cov) <= F(1,4**h)
        count+=1
    print(f"One-block covariance identity checked for {count} product input laws.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit the -O flag).")
    for args in [(2,2,1),(3,2,1),(4,2,1),(3,3,1),(2,2,2)]:
        verify(*args)
    biased()
    print("Analytic bounds (rounded)")
    for h in [8,16,24,32,40]:
        s=h//2
        print(f"h={h} s={s} TV and bad-start fraction each <= {2*h*2**(-s):.10f}, "
              f"one-bit error >= {(1-exp(-h))/2:.15f}")
    print("All simultaneous checks passed.")
