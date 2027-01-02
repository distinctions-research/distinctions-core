"""Independent exact controls for the gravity guide. Standard library only."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt


def bonds():
    # Full 30-word instance. Slots are numbered left to right.
    words = ["".join("A" if i == a else "B" if i == b else "C" for i in range(6))
             for a, b in permutations(range(6), 2)]
    def active(w):
        return sum(w[i] != w[i+1] for i in (0, 2, 4))
    def moves(w, start):
        if len(set(w[start:start+4])) == 3:
            for i, j in product((start, start+1), (start+2, start+3)):
                s = list(w)
                s[i], s[j] = s[j], s[i]
                t = "".join(s)
                if abs(active(w)-active(t)) == 1:
                    yield t
    left, right = [{w: list(moves(w, i)) for w in words} for i in (0, 2)]
    for bond in (left, right):
        assert all(bond[u].count(v) == bond[v].count(u) for u in words for v in words)
    def mirror(w):
        return w[4:]+w[2:4]+w[:2]
    rows = [('ACBCCC','ACCBCC',1), ('ACBCCC','CABCCC',-1), ('ACCCBC','CACCBC',1)]
    rows += [(mirror(p), mirror(q), -s) for p, q, s in rows]
    def unit(p):
        return {w: int(w == p) for w in words}
    def act(h, v, g):
        return {w: len(ns)*g*v[w]-sum(v[t] for t in ns) for w, ns in h.items()}
    # Each difference at power m is a polynomial in g of degree at most m.
    # Thirty distinct points suffice for all powers through 29.
    for g in range(30):
        for bond in (left, right):
            columns = [unit(p) for p, _, _ in rows]
            for m in range(30):
                assert sum(s*v[q] for v, (_, q, s) in zip(columns, rows)) == 0
                columns = [act(bond, v, g) for v in columns]
        def two(p):
            return act(right, act(left, unit(p), g), g)
        diff = 0
        for p, q, s in rows:
            u, v = two(p), two(q)
            diff += s*sum(u[w]*v[w] for w in words)
        assert Q(diff, 3) == -Q(4, 3)*(4*g*g+1)
    print("G28 passed for both 30-state bonds, powers 0..29 and the ordered product.")


def root(r):
    s = Q(isqrt(r.numerator), isqrt(r.denominator))
    assert s*s == r
    return s


def recoil():
    # Rational boosts. The mass shells determine the corrected product
    # without rounding the observed gaps or solving for either boost.
    tested = 0
    for M, N, d, a, b in product((Q(1), Q(3)), (Q(2), Q(5)), (Q(0), Q(1,3), Q(1)),
                                  (Q(1,2), Q(1), Q(3)), (Q(1,4), Q(1), Q(2))):
        E, p = M*(a+1/a)/2, M*(a-1/a)/2
        B, q = N*(b+1/b)/2, N*(b-1/b)/2
        assert E**2-p**2 == M*M and B**2-q**2 == N*N
        corrected = []
        for sign in (1, -1):
            k = (M*M-(M-d)**2)/(2*(E-sign*p))
            assert (E-k)**2-(p-sign*k)**2 == (M-d)**2
            corrected.append(((B+k)**2-(q+sign*k)**2-N*N)/(2*N))
        x, y = corrected
        assert M*(1-root(1-2*root(x*y)/M)) == d
        tested += 1
    print(f"G31 passed for {tested} rational mass-shell tests.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    bonds()
    recoil()
