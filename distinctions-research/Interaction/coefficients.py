"""Exact algebra for the two conditional calculations in the reading guide."""
from fractions import Fraction as F


def directional_ratio(n):
    return F(3*(3*n+4)*(3*n+8), 16*(2*n+3)*(2*n+5))


def check_cost():
    # Coordinates of (constant, scalar curvature, directional curvature).
    p = (F(1, 10), F(2, 3150), -F(2, 1050))
    q = (F(1, 105), F(1, 11025), -F(1, 3150))
    cost = tuple((i == 0) - x + 6*y for i, (x, y) in enumerate(zip(p, q)))
    assert cost == (F(67, 70), -F(1, 11025), 0)
    assert F(99, 64)*directional_ratio(3) == F(663, 1024) < 1
    assert 0 < directional_ratio(4) < 1
    # Descending coefficients of both quadratics. This checks every n >= 3.
    den = (16*4, 16*16, 16*15)
    num = (3*9, 3*36, 3*32)
    gap = tuple(x-y for x, y in zip(den, num))
    assert gap == (37, 148, 144) and min(gap) > 0


def check_interference():
    # Exact sample with R_pp = 1, z = -i and shifts +1 and -1.
    # a = R_ji, b = R_jp R_pi, t = (u,v) as a pair of rational numbers.
    def intensity(x, y):
        return x*x + y*y

    def difference(a, b, u, v):
        x, y = a
        s, t = b
        delta = intensity(x + u*s - v*t, y + u*t + v*s)
        return (delta - intensity(x, y) - intensity(u, v)*intensity(s, t))/2

    h = F(1, 2)
    for a in [(0, 0), (2, -3), (F(1, 7), F(5, 9))]:
        for b in [(0, 1), (-3, 4), (F(2, 3), 0)]:
            plus = difference(a, b, -h, -h)
            minus = difference(a, b, -h, h)
            real, imag = -(plus + minus), plus - minus
            assert real == b[0]*a[0] + b[1]*a[1]
            assert imag == b[1]*a[0] - b[0]*a[1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    check_cost()
    check_interference()
    print("Verified curvature coefficients, the ratio step and nine interference examples.")
