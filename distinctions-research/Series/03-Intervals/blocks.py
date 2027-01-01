"""Verify the parity of rare block events, with exact arithmetic for small cases."""
from fractions import Fraction as F
from itertools import product
from math import prod, exp
from check import direct


def pair(x, h, n):
    full = (1 << h) - 1
    blocks = [(x >> (i*h)) & full for i in range(n)]
    return (blocks.count(0) % 2) + 2 * (blocks.count(full) % 2)


def verify(h,n):
    D = h*n
    N = 1 << D
    f = {x: pair(x,h,n) for x in range(N)}
    assert set(f.values()) == {0,1,2,3}
    p = F(1, 2**h)
    # Every way to reveal some subset of the input bits. Group by observed bits,
    # compare the best predictor's absolute bias to the formula in the proof.
    blocks = [((1 << h)-1) << (i*h) for i in range(n)]
    misses = 0
    for x in range(N):
        left,right = direct(f,x,{2,3})
        forced = any(not x & b for b in blocks) and f[x] < 2
        if forced:
            misses += 1
            assert left != right and len(right)==1
        if h*n <= 8:
            assert (left != right) == forced
    assert F(misses,N) == (1 + (1-2*p)**n - (1-p)**n - (1-3*p)**n) / 2
    for view in range(N):
        count = sum(view & b != b for b in blocks)
        for j in [0,1]:
            sums = [0] * N
            for x,y in f.items():
                sums[x & view] += 1 if (y >> j) & 1 == 0 else -1
            assert F(sum(map(abs,sums)),N) == (1-2*p)**count
    print(f"h={h}, n={n}: all {N} views, both bits. Goal asking for the second "
          f"bit to be 1: {misses}/{N} starts fail.")


def test_laws():
    h,n = 2,2
    D = h*n
    f = [pair(x,h,n) for x in range(1 << D)]
    count = 0
    for law in product([F(i,4) for i in range(5)],repeat=D):
        a = [prod(1-q for q in law[i:i+h]) for i in range(0,D,h)]
        b = [prod(law[i:i+h]) for i in range(0,D,h)]
        P = [F(0)]*4
        for x,y in enumerate(f):
            P[y] += prod(q if x >> j & 1 else 1-q for j,q in enumerate(law))
        first = [P[0]+P[2],P[1]+P[3]]
        second = [P[0]+P[1], P[2]+P[3]]
        tv = sum(abs(P[j] - first[j&1]*second[j>>1]) for j in range(4))/2
        joint = prod(1-2*u-2*v for u,v in zip(a,b))
        separate = prod((1-2*u)*(1-2*v) for u,v in zip(a,b))
        assert tv == abs(joint-separate)/2
        assert tv <= 2*sum(u*v for u,v in zip(a,b)) <= 2*n*F(1,4**h)
        count += 1
    print(f"Verified signs and total variation directly for {count} product input laws.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit the -O flag).")
    for h,n in [(2,2),(2,3),(3,2),(2,4),(4,2),(3,3)]:
        verify(h,n)
    test_laws()
    print("Analytic bounds (rounded)")
    print(" h     input bits       TV upper     prediction error lower     goal failure lower")
    for h in (4,8,12,16,20):
        print(f"{h:2} {h*h*(2**h):14,}   {2*h*2**(-h):12.9f}   "
              f"{(1-exp(-h))/2:24.10f} {0.5-exp(-h):22.10f}")
    print("All block checks passed.")
