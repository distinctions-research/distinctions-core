"""Exact modular minors for Retry.Krylov.from_residues, outside Lean.

Generate T from the incidence list with multiplicity. Restrict the search
to pairs i < j with distinct old answers since T is symmetric. Choose rows
by modular elimination, then independently compute the two determinants
by exact integer elimination. Output indices start at zero.
"""
import argparse
from worker_check import graph

MOD = 10009


def selected_rows(rows):
    """Row indices in pivot order. Also works on rectangular arrays."""
    a = [row.copy() for row in rows]
    idx = list(range(len(a)))
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        idx[k], idx[i] = idx[i], idx[k]
        a[k], a[i] = a[i], a[k]
        inv = pow(a[k][j], -1, MOD)
        for i in range(k + 1, len(a)):
            m = (a[i][j] * inv) % MOD
            if m:
                a[i] = [(x - m*y) % MOD for x, y in zip(a[i], a[k])]
        k += 1
    return idx[:k]


def det(rows):
    """Bareiss determinant over the integers."""
    a = [row.copy() for row in rows]
    n = len(a)
    assert n and all(len(row) == n for row in a)
    sign = prev = 1
    for j in range(n - 1):
        if not a[j][j]:
            k = next((k for k in range(j+1, n) if a[k][j]), None)
            if k is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[j][j]
        for k in range(j + 1, n):
            for i in range(j + 1, n):
                a[k][i], remainder = divmod(pivot*a[k][i] - a[k][j]*a[j][i], prev)
                assert not remainder
        prev = pivot
    return sign*a[-1][-1]


def certify(a, b):
    basis, nbr = graph()
    n = len(basis)
    bit = [int(w[1] != w[2] and s[1] != s[3]) for w, s in basis]
    diag = [10*len(nbr[i]) + a*s[0] + b*s[4] + 11*bit[i]
            for i, (_, s) in enumerate(basis)]
    pairs = [(i, j) for i in range(n) for j in range(i+1, n) if bit[i] != bit[j]]
    orbit = [[] for _ in basis]
    cross = [[] for _ in pairs]
    seed = list(range(1, n+1))
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(n):
        for row, u in zip(orbit, power):
            row.append(sum(x*y for x, y in zip(u, seed)) % MOD)
        if k > 0:
            for row, (i, j) in zip(cross, pairs):
                row.append(power[i][j])
        power = [[(diag[i]*power[i][j] - 10*sum(power[t][j] for t in nbr[i])) % MOD
                  for j in range(n)] for i in range(n)]
    pivots = selected_rows(cross)
    d = det(orbit) % MOD
    assert d
    if a == b:
        assert len(pivots) == n-2
        rev = [basis.index((w[::-1], s[::-1])) for w, s in basis]
        assert any(i != j for i, j in enumerate(rev))
        for i, j in enumerate(rev):
            assert bit[i] == bit[j] and diag[i] == diag[j]
            assert sorted(rev[k] for k in nbr[i]) == sorted(nbr[j])
        return (d, None), []
    assert len(pivots) == n-1
    e = det([cross[i] for i in pivots]) % MOD
    assert e
    return (d, e), [pairs[i] for i in pivots]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows', action='store_true', help='print the selected off-block pairs')
    args = parser.parse_args()
    expected = {(1, 1): (215, None), (1, 3): (8947, 7547),
                (3, 1): (2731, 2466), (3, 3): (981, None)}
    for a, b in expected:
        result, selected = certify(a, b)
        assert result == expected[a, b]
        print(a, b, 'orbit det', result[0], 'cross det', result[1] or 'reflection obstruction')
        if args.rows and selected:
            print(selected)
