"""Audit the local graph premises and edge costs of the twelve revision offers."""
from itertools import product

roots = {r for r in product((-1, 0, 1), repeat=4) if sum(map(abs, r)) == 2}
steps = list(product(range(2), roots))
diffs = [(x, y) for x, y in product(range(8), repeat=2) if (x+y) % 2 == 0]
jobs = list(product(diffs, repeat=2))
zero = (0, 0, 0, 0)


def move(z, i, r):
    p = list(z)
    a, b = p[i]
    p[i] = ((a+r[0]-r[2]) % 8, (b+r[1]-r[3]) % 8)
    return tuple(p)


def status(z):
    return z[0][0] % 2 + z[1][0] % 2


def due(z):
    (a, b), (c, d) = z
    return status(z) == 2 and (a-b-c+d) % 4 != 0


def offer(z, i, d, o):
    (a, b), (c, e) = z[i], z[1-i]
    if not o:
        return (2*d, 0, 0, 0) if a % 2 == 0 else zero
    return (d, o*d, 0, 0) if (a-c-o*(b-e)) % 4 == 0 else zero


def require(ok, details):
    if not ok:
        raise ValueError(details)


def main():
    require(len(steps) == 48 and len(jobs) == 1024, "state space")
    # Each root is a distinct outgoing edge, even for equal difference changes.
    neighbors = {z: {s: move(z, *s) for s in steps} for z in jobs}
    links = {(i, r): {(i, t) for t in roots if tuple(x-y for x, y in zip(t, r)) in roots}
             for i, r in steps}
    require(all(len(v) == 8 for v in links.values()), "common neighbors")
    for z in jobs:
        p = {s for s, w in neighbors[z].items() if due(w)}
        degrees = [len(links[s] & p) for s in p]
        row = (len(p), sum(degrees), max(degrees, default=0))
        require(row == [(0, 0, 0), (8, 16, 2), (8, 0, 0)][status(z)], (z, row))
    for i, d, o in product(range(2), (-1, 1), (-1, 0, 1)):
        delta = {z: offer(z, i, d, o) for z in jobs}
        revived = broken = 0
        for z, a in delta.items():
            w = move(z, i, a)
            require(not due(z) or a == zero, ("pending", z))
            require(offer(w, i, -d, o) == tuple(-x for x in a), ("inverse", z))
            revived += status(z) < 2 == status(w)
            for (j, r), y in neighbors[z].items():
                b = delta[y]
                if a != b:
                    broken += i != j or tuple(x+v-u for x, u, v in zip(r, a, b)) not in roots
        expected = (128, 20480) if o else (0, 12288)
        require((revived, broken) == expected, (i, d, o, revived, broken))
    print("1024 pairs, 48 root steps, 12 offers. Local counts and edge prices verified.")


if __name__ == "__main__":
    main()
