"""Small checks for Long Cycles and the audit. Python 3.11+, stdlib.

No network calls. With --repo PATH also runs trusted Python from that
Distinctions checkout. Run without -O because checks use assertions.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt
from pathlib import Path
import subprocess
import sys


def bounds(n, scale=2):
    """Return K, bound on walk prob(L>K), uniform prob(L>K), TV bound."""
    m = 1 + isqrt(9*n-1)
    cutoff = scale*m
    term = Fraction(2*comb(n, m), factorial(m))
    tail = term
    for i in range(m+1, n+1):
        term *= Fraction(n-i+1, i*i)
        tail += term
    probs = [Fraction(1)]
    window = probs[0]
    for j in range(1, n+1):
        probs.append(window / j)
        window += probs[-1]
        if j >= cutoff:
            window -= probs[j-cutoff]
    uniform = 1-probs[-1]
    return cutoff, tail, uniform, uniform-tail


def check_table():
    rows = [
        (100, 60, "2.39e-7", "0.507507", "0.50750"),
        (256, 96, "5.06e-9", "0.903035", "0.90303"),
        (512, 136, "5.78e-11", "0.991070", "0.99106"),
        (1000, 190, "2.07e-13", "0.999825", "0.99982"),
    ]
    for n, k, top, approx, low in rows:
        cutoff, tail, uniform, tv = bounds(n)
        assert cutoff == k
        assert tail < Fraction(top) and tv > Fraction(low)
        assert abs(uniform-Fraction(approx)) < Fraction(1, 2_000_000)
        print(f"n={n}, K={k}, tail bound {float(tail):.13g}, "
              f"uniform {float(uniform):.13g}, TV bound {float(tv):.13g}")


def check_edge_example():
    # Work directly in ordered-edge coordinates, with zero-based labels.
    vertices = list(permutations(range(5)))
    generators = list(combinations(range(5), 2))
    d = len(generators)
    def right(vertex, swap):
        a, b = swap
        row = list(vertex)
        row[a], row[b] = row[b], row[a]
        return tuple(row)

    # Store amplitude times sqrt(d), multiplying the scale by d per reflection.
    state = {(g, right(g, s)): int(g == vertices[0])
             for g in vertices for s in generators}
    norm_squared = d
    for _ in range(2):
        for reg in (0, 1):
            totals = defaultdict(int)
            for edge, x in state.items():
                totals[edge[reg]] += x
            state = {edge: 2*totals[edge[reg]] - d*x
                     for edge, x in state.items()}
            norm_squared *= d*d
            assert sum(x*x for x in state.values()) == norm_squared
    g = (1, 2, 3, 4, 0)
    for s, wanted in [((0, 1), "0.0016384"), ((0, 2), "0.0005184")]:
        amp = state[g, right(g, s)]
        prob = Fraction(amp**2, norm_squared)
        assert prob == Fraction(wanted)
        print(f"cut ({s[0]+1} {s[1]+1}) has probability {prob} = {float(prob)}")


def check_transfers():
    motif = {(0,1), (0,2), (1,3), (2,4), (3,2), (3,5), (4,1), (4,5), (5,0)}
    p = (1, 0, 4, 5, 2, 3)
    assert {(p[a],p[b]) for a,b in motif} == {(b,a) for a,b in motif}
    # Invert union values on all incidence multisets up to this finite size.
    m, k = 4, 3
    full = (1 << m) - 1
    from itertools import combinations_with_replacement
    count = 0
    for cols in combinations_with_replacement(range(1 << m), k):
        union = {mask:sum(bool(mask & col) for col in cols) for mask in range(1 << m)}
        # contained[S] counts columns whose support is a subset of S.
        contained = [k-union[full ^ i] for i in range(1 << m)]
        for bit in range(m):
            for mask in range(1 << m):
                if mask & (1 << bit):
                    contained[mask] -= contained[mask ^ (1 << bit)]
        assert Counter(cols) == Counter({i:v for i,v in enumerate(contained) if v})
        count += 1
    assert count == 816
    print(f"Reversal of B and {count} coverage tables checked.")


def check_repo(path):
    series = path.resolve()/"distinctions-research"/"Series"
    for folder, scripts in (("12-Identification", ["collective8.py","readers8.py","rounds8.py"]),
                            ("09-Entropy", ["algebra5.py"])):
        for script in scripts:
            subprocess.run([sys.executable,"-B",script],cwd=series/folder,check=True)
    code = """
import algebra5 as a
signals, fds, roots = a.dependencies(*a.program())
assert (len(signals), len(fds), len(roots)) == (254,906,3)
assert all(d not in inputs and len(inputs)<=3 for d,inputs in fds)
assert all(a.verify(n)[0] == 906 for n in range(1,31))
print('Verified 27,180 dependency instances for the codimension-one construction.')
"""
    subprocess.run([sys.executable, "-B", "-c", code], cwd=series/"09-Entropy", check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, help="Root of a trusted Distinctions checkout")
    args = parser.parse_args()
    check_table()
    check_edge_example()
    check_transfers()
    if args.repo:
        check_repo(args.repo)
