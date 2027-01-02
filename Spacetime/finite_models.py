"""Independent finite tests for MovingSign, LocalRepair and JunctionMoment."""
from collections import deque
from fractions import Fraction
from itertools import combinations, product


def moving_sign():
    # Low bit = constant coefficient, multiplication by X = left shift.
    def tick(r, s):
        return s, r ^ s ^ (s << 1)

    def undo(r, s):
        return s ^ r ^ (r << 1), r

    def origin(r, s):
        support = r | s
        shift = (support & -support).bit_length() - 1
        return r >> shift, s >> shift

    pulse = [0, 1]
    for n in range(1, 32):
        pulse.append(pulse[n - 1] ^ pulse[n] ^ (pulse[n] << 1))
    v = (1, 0)
    rows = []
    for n in range(1, 33):
        v = tick(*v)
        assert v == (pulse[n - 1], pulse[n])
        rows.append(v[1] ^ (v[1] << 1))
        assert rows[-1].bit_length() == n + 1
    for family in (rows[:12], [rows[6] << i for i in range(12)]):
        sums = {0}
        for mask in family:
            sums |= {x ^ mask for x in sums}
        assert len(sums) == 2 ** len(family)
    for x in product(range(32), repeat=2):
        if x == (0, 0):
            continue
        y = x
        seen = {origin(*x)}
        for _ in range(32):
            assert undo(*tick(*y)) == y
            y = tick(*y)
            seen.add(origin(*y))
        assert len(seen) == 33
    print("MovingSign: 1023 nonzero five-site masks, 32 steps, 12-age and 12-site independence")


def local_repair(n):
    vertices = range(n)
    pairs = tuple(combinations(vertices, 2))
    total = count = 0
    for mask in product(range(2), repeat=len(pairs)):
        total += 1
        neighbors = [0] * n
        distances = [[0 if i == j else 999 for j in vertices] for i in vertices]
        for bit, (i, j) in zip(mask, pairs):
            if bit:
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i
                distances[i][j] = distances[j][i] = 1
        for k, i, j in product(vertices, repeat=3):
            distances[i][j] = min(distances[i][j], distances[i][k] + distances[k][j])
        transitions = []
        for state in range(1 << (2 * n)):
            transitions.append([state ^ (1 << i) ^ ((neighbors[i] & state) << n)
                                for i in vertices])
        for start in range(len(transitions)):
            # Each move is an involution, so any path can be padded by two.
            assert all(transitions[v][i] == start for i, v in enumerate(transitions[start]))
            seen = {start}
            q = deque([(start, 0)])
            levels = {}
            while q:
                u, length = q.popleft()
                levels[u] = length
                for v in transitions[u]:
                    # Every move flips the parity of the low n bits.
                    assert ((u ^ v) & ((1 << n) - 1)).bit_count() == 1
                    if v not in seen:
                        seen.add(v)
                        q.append((v, length + 1))
            for i, j in pairs:
                goal = start ^ (((1 << i) | (1 << j)) << n)
                d = distances[i][j]
                assert levels.get(goal) == (None if d == 999 else 2 * (d + 1))
                count += 1
    return total, count


def fourth(side, internal, flip):
    # On an odd periodic plane scalar signs cannot give all negative faces.
    # Four internal states allow the signed permutation hops XI, ZX, ZZ.
    dim = 4 if internal else 1
    adj = {}
    for p in product(range(side), repeat=3):
        for b in range(dim):
            edges = {}
            for i, direction in product(range(3), (-1, 1)):
                q = list(p)
                q[i] = (q[i] + direction) % side
                q = tuple(q)
                if internal:
                    target = b ^ (1, 2, 0)[i]
                    exponent = (0, b & 1, b.bit_count())[i]
                else:
                    target, exponent = b, sum(p[:i])
                if flip and {p, q} == {(0, 0, 0), (1, 0, 0)}:
                    exponent += 1
                edges[q, target] = (-1) ** exponent
            adj[p, b] = edges
    total = 0
    for x, row in adj.items():
        two = {}
        for y, a in row.items():
            assert adj[y][x] == a
            for z, b in adj[y].items():
                two[z] = two.get(z, 0) + a * b
        assert two[x] == 6
        total += sum(a * a for a in two.values())
    return Fraction(total, len(adj))


def moments():
    for side, internal in [(5, False), (6, False), (5, True)]:
        base, changed = (fourth(side, internal, flip) for flip in (False, True))
        # On the scalar odd torus, this sign choice misses 3 * side² faces.
        assert base == (42 if internal or side % 2 == 0 else 42 + Fraction(48, side))
        assert changed - base == Fraction(64, side ** 3)
        print("JunctionMoment:", side, "per side,", "XI/ZX/ZZ" if internal else "scalar",
              "base", base, "one edge reversed", changed)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    moving_sign()
    print("LocalRepair: graphs and start/pair checks for n=2..4", [local_repair(n) for n in range(2, 5)])
    moments()
