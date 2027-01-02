"""Exhaustive small comparison certificates. Standard library, no role labels in the decoder."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def partitions(n):
    """Canonical labels in order of first use. Rival role counts are unrestricted."""
    def extend(prefix, k):
        if len(prefix) == n:
            yield prefix
        else:
            for a in range(k + 1):
                yield from extend((*prefix, a), max(k, a + 1))
    yield from extend((), 0)


def fits(f, t):
    a, b, c = map(f.__getitem__, t)
    return (a == b) + (a == c) + (b == c) == 1


def certificate(f):
    q = max(f) + 1
    reps = [f.index(i) for i in range(q)]
    words = [(a, a, b) for a, b in combinations(reps, 2)]
    for x, label in enumerate(f):
        if x not in reps:
            words.extend((x, reps[label], reps[(label + j) % q]) for j in (1, 2))
    assert len(words) == comb(q, 2) + 2 * (len(f) - q)
    assert all(fits(f, w) for w in words)
    return words


def kernel(words, n):
    """Exact elimination on counts of unordered pairs of positions."""
    cols = list(combinations_with_replacement(range(n), 2))
    basis = {}
    for w in words:
        row = [Fraction(0)] * len(cols)
        for a, b in combinations(w, 2):
            row[cols.index(tuple(sorted((a, b))))] += 1
        for i, b in basis.items():
            row = [x - row[i] * y for x, y in zip(row, b)]
        if any(row):
            pivot = next(i for i, y in enumerate(row) if y)
            row = [x / row[pivot] for x in row]
            for i, b in basis.items():
                basis[i] = [x - b[pivot] * y for x, y in zip(b, row)]
            basis[pivot] = row
    if len(basis) != len(cols) - 1:
        return len(basis), None
    k, = set(range(len(cols))) - basis.keys()
    D = {t: (-basis[i][k] if i != k else Fraction(1)) for i, t in enumerate(cols)}
    assert all(sum(D[tuple(sorted(pair))] for pair in combinations(w, 2)) == 0 for w in words)
    return len(basis), {t: value == D[t[0], t[0]] for t, value in D.items()}


def check():
    certified = 0
    for n in range(3, 8):
        rivals = list(partitions(n))
        for f in rivals:
            if max(f) < 2:
                continue
            words = certificate(f)
            assert [g for g in rivals if all(fits(g, w) for w in words)] == [f]
            certified += 1
        # With each mark in its own role, deleting any witness allows a merge.
        f = tuple(range(n))
        words = certificate(f)
        for i, (a, _, b) in enumerate(words):
            merged = tuple(a if x == b else x for x in f)
            assert [j for j, t in enumerate(words) if not fits(merged, t)] == [i]
    print("Comparison certificates on 3–7 marks:", certified)
    f = (0, 1, 2, 0, 1, 2)
    words = certificate(f)
    stream = [0, 1, 1, 1, 1, 0] + [x for t in words for x in t]
    answers = [(phase, g) for phase in range(3) for g in partitions(6)
               if all(fits(g, stream[i:i+3]) for i in range(phase, len(stream) - 2, 3))]
    assert answers == [(0, f)] and len(words) == 9
    rank, result = kernel(words, 6)
    assert rank <= 9 and result is None
    rich = [t for t in combinations_with_replacement(range(6), 3) if fits(f, t)]
    r, D = kernel(rich, 6)
    assert r == 20 and all(D[i, j] == (f[i] == f[j]) for i, j in D)
    print("Six marks, 203 rivals, 3 phases. Short sample rank", rank,
          "full support rank", r, "unique answer", answers[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
