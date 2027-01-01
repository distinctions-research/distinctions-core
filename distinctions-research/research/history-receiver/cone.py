"""Finite checks for cone. Run with Python 3.10+ and no packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isclose, lgamma, log, sqrt
from random import Random


def type_count(u, s, v):
    """Context sequence starts and ends at 0. Counts 00,01,10,11 = u,s,s,v."""
    if not s:
        return int(v == 0)
    # s+1 runs of 0 at the two ends and between s positive runs of 1.
    return comb(u + s, s) * comb(v + s - 1, s - 1)


def counts_and_codes():
    tested = 0
    for n in range(1, 15):
        tally = Counter()
        for interior in product((0, 1), repeat=n - 1):
            path = (0,) + interior + (0,)
            c = Counter(2 * i + j for i, j in zip(path, path[1:]))
            assert c[1] == c[2]
            tally[c[0], c[1], c[3]] += 1
        input_count = 2 ** (n - 1)
        assert sum(tally.values()) == input_count
        for s in range(n // 2 + 1):
            for u in range(n - 2*s + 1):
                v = n - 2*s - u
                k = type_count(u, s, v)
                assert tally[u, s, v] == k
                if not k:
                    continue
                for M in (1, 3, 19):
                    R = (input_count + M*k - 1) // (M*k)
                    assert (R-1)*M*k < input_count <= R*M*k
                    for rank in (0, input_count//2, input_count-1):
                        r, rest = divmod(rank, M*k)
                        m, index = divmod(rest, k)
                        assert r < R and (r*M + m)*k + index == rank
                tested += 1
    print(f"Exact path counts and register thresholds on {tested} nonempty types")


def log_binom(n, k):
    return lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1)


def g(x, y):
    # Balanced contrasts have edge coordinates (a,b,b,-a-2b).
    a, b = x
    c, d = y
    return 4*(a+b)*(c+d) + 16*b*d


def moderate_limit():
    x = (F(1, 2), F(-1, 4))
    predicted = float(g(x, x)/2)
    print("n        scaled log price    limit")
    errors = []
    for j in (4, 8, 16, 32, 64, 128):
        n, L, B = j**4, j**3, j**2
        u, s, v = n//4 + L//2, n//4 - L//4, n//4
        assert u + 2*s + v == n
        assert (F(u-n//4, L), F(s-n//4, L)) == x
        cost = (n-1)*log(2) - log_binom(u+s, s) - log_binom(v+s-1, s-1)
        if j <= 16:
            k = type_count(u, s, v)
            R = (2**(n-1) + k - 1) // k
            assert isclose(log(R)/B, cost/B, abs_tol=1e-6)
        print(f"{n:9d} {cost/B:16.9f} {predicted:9.6f}")
        errors.append(abs(cost/B - predicted))
    assert errors[-1] < 0.003 and errors[-1] < errors[0]/100


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(k, x):
    return tuple(k*a for a in x)


def Q(event):
    t, x, b = event
    return 2*t*b - g(x, x)


def tilt(event, v):
    t, x, b = event
    return t, add(x, scale(-t, v)), b - g(v, x) + t*g(v, v)/2


def rational_checks():
    rng = Random(1847)
    def vector():
        return tuple(F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(2))
    for _ in range(300):
        x, y, z = vector(), vector(), vector()
        a, b = x
        edges = (a, b, b, -a-2*b)
        assert g(x, x) == 4*sum(e*e for e in edges) - 4*(a+b)**2
        t, s = F(rng.randint(1, 9)), F(rng.randint(1, 9))
        event = t, x, g(x, x)/(2*t) + s
        assert Q(tilt(event, y)) == Q(event)
        assert tilt(tilt(event, y), z) == tilt(event, add(y, z))
        diff = add(scale(1/t, x), scale(-1/s, y))
        joined = add(x, y)
        saving = g(x, x)/(2*t) + g(y, y)/(2*s) - g(joined, joined)/(2*(t+s))
        assert saving == t*s*g(diff, diff)/(2*(t+s)) >= 0
    print("300 exact rational pooling, Hessian and null-rotation checks")


def commutators():
    # In whitened coordinates with axes t, x_1, x_2, b.
    def A(i, v):
        return (0, v[0] if i == 1 else 0, v[0] if i == 2 else 0, v[i])

    def C(j, v):
        return (v[j], v[3] if j == 1 else 0, v[3] if j == 2 else 0, 0)

    for i, j, k in product((1, 2), (1, 2), range(4)):
        v = tuple(int(h == k) for h in range(4))
        lhs = add(A(i, C(j, v)), scale(-1, C(j, A(i, v))))
        expect = [-(i == j)*v[0], 0, 0, (i == j)*v[3]]
        expect[i] += v[j]
        expect[j] -= v[i]
        assert lhs == tuple(expect)
    print("All opposite null-rotation brackets on the four basis vectors")


def matched_edge():
    """Exhibit a common second-order front and a resolved third-order split."""
    p0 = (1/2, 1/6, 1/6, 1/6)
    h0 = log(12)/2
    x = (0, 1/3, -1/6, -1/6)
    d = scale(1/sqrt(12), (3, -1, -1, -1))
    alpha = sqrt(3)*log(3)/2
    nu = scale(-1/alpha, d)
    radius = alpha/6
    center = add(p0, scale(-radius, d))
    assert isclose(-log(3)*nu[0], 1)
    assert isclose(sum(y*y/p for y, p in zip(x, p0)), 1)
    assert isclose(sum(y**3/p**2 for y, p in zip(x, p0)), 1)
    print("inverse epsilon    negative cubic    positive cubic")
    for j in (50, 100, 200, 400, 800):
        eps = 1/j
        points = [add(add(p0, scale(s*eps, x)), scale(eps**2/2, nu))
                  for s in (-1, 1)]
        residuals = [sum((a-c)**2 for a, c in zip(p, center)) - radius**2
                     for p in points]
        assert isclose(*residuals, abs_tol=1e-15)
        assert residuals[0] > 0
        split = [(-sum(a*log(a) for a in p) - h0)/eps**3 for p in points]
        print(f"{j:15d} {split[0]:17.9f} {split[1]:17.9f}")
        assert split[0] < 0 < split[1]
    assert abs(split[1] - 1/6) < 0.002 and abs(split[0] + 1/6) < 0.002

    # At finite n the O(log n) exact type penalty must also be paid.
    n = 400_000_000
    for s in (-1, 1):
        eps = 1/50
        point = add(add(p0, scale(s*eps, x)), scale(eps**2/2, nu))
        counts = [round(n*a) for a in point[:3]]
        counts.append(n - sum(counts))
        margin = lgamma(n+1) - sum(lgamma(m+1) for m in counts) - n*h0
        assert s*margin > 400
        print(f"Rounded type of sign {s:+d}, log capacity surplus {margin:.3f}")


if __name__ == "__main__":
    counts_and_codes()
    moderate_limit()
    rational_checks()
    commutators()
    matched_edge()
