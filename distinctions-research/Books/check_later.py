"""Small exact checks for chapters 10–13. Run with Python assertions enabled."""
from fractions import Fraction as F
from itertools import product
from math import comb


def band():
    # Express cos(3k) and cos(5k) in powers of x = cos(k).
    phase = (2, -3, 1)
    assert sum(phase) == sum(u*n*n for u, n in zip(phase, (1, 3, 5))) == 0
    # Coefficients of 2x - 3 cos(3k) + cos(5k) equal those of 16x(1-x^2)^2.
    assert (2 + 9 + 5, -12 - 20, 16) == (16, -32, 16)


def service(extra=0):
    # Coefficients of 1, scalar curvature and directional Ricci curvature.
    p = (F(1, 10), F(2, 3150), F(-2, 1050))
    q = (F(1, 105), F(1, 105**2), F(-1, 3150))
    return tuple(c - a + 6*(1+extra)*b for c, a, b in zip((1, 0, 0), p, q))


def recurrence(n):
    a = 3*(3*n+4)*(3*n+8)
    b = 16*(2*n+3)*(2*n+5)
    assert b - a == 37*n*n + 148*n + 144
    return F(a, b)


def hidden_orders():
    for m in range(1, 41):
        for q in (F(1, 7), F(1, 2), F(2, 3)):
            law = [comb(m, k)*q**k*(1-q)**(m-k) for k in range(m+1)]
            tv = sum(abs(x-y) for x, y in zip([0]+law, law+[0])) / 2
            assert sum(law) == 1 and tv == max(law)
            if m == 4 and q == F(1, 2):
                assert tv == F(6, 16)
    for m in range(2, 13):
        observations = [set(), set()]
        count = [[0]*m for _ in (0, 1)]
        for bits in product((0, 1), repeat=m):
            k = sum(bits)
            mark = k % 2
            for j, b in enumerate(bits):
                count[mark][j] += b
            for start in (0, 1):
                observations[start].add((k + start, mark))
        # Every bit is fair given either parity. Adjacent starts still separate.
        assert all(x == 2**(m-2) for row in count for x in row)
        assert observations[0].isdisjoint(observations[1])


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    band()
    flat, scalar, direction = service()
    assert (flat, scalar, direction) == (F(67, 70), F(-1, 11025), 0)
    for eps in (F(-1, 10), F(1, 8)):
        _, r, u = service(eps)
        assert r-scalar == 6*eps/11025 and u == -eps/525
    assert F(99, 64)*recurrence(3) == F(663, 1024)
    assert all(0 < recurrence(n) < 1 for n in range(3, 101))
    hidden_orders()
    # Unit shear rate and unit density and length. Compare derivatives at zero.
    rates = (1, -1, 0)
    kinetic = sum(z*z for z in rates) - sum(rates)**2
    assert 2*kinetic*(-scalar) == F(4, 11025)
    print("Checked the fifth hop, receipt prices, recurrence, hidden orders and shear.")


if __name__ == "__main__":
    main()
