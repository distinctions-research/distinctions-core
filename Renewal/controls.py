"""Finite cross-checks using binary words, trit histories and bit records."""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import factorial


def _check(condition):
    if not condition:
        raise AssertionError("finite control failed")


def _swap(bits, k):
    i = sum(bits[:k])
    _check(bits[k] != bits[k + 1])
    return bits[:k] + bits[k:k + 2][::-1] + bits[k + 2:], (i, k - i)


def _orders(start):
    """Discover possible first touches by actual swaps, allowing detours."""
    queue = deque([(start, (), ())])
    seen = {(start, ())}
    walks = {}
    while queue:
        bits, order, path = queue.popleft()
        if len(order) == 6:
            walks.setdefault(order, path)
            continue
        for k in range(4):
            if bits[k] == bits[k + 1]:
                continue
            step, cell = _swap(bits, k)
            new = order if cell in order else order + (cell,)
            if (step, new) not in seen:
                seen.add((step, new))
                queue.append((step, new, path + (k,)))
    return walks


def _loop(start, path, expected):
    bits, value, visits = start, 17, []
    for k in path:
        forward = bits[k]
        bits, cell = _swap(bits, k)
        visits.append(cell)
        a, b = 2 + cell[0], 4 + 3 * cell[1]
        value = (a * value + b if forward else (value - b) * pow(a, -1, 101)) % 101
    _check((bits, value) == (start, 17))
    _check(tuple(dict.fromkeys(visits)) == expected)
    return Counter(visits)


def _toggle():
    cells = tuple(product(range(2), range(3)))
    total = detours = paired = 0
    for bits in product(range(2), repeat=5):
        if sum(bits) != 2:
            continue
        ones = [i for i, b in enumerate(bits) if b]
        zeros = [i for i, b in enumerate(bits) if not b]
        inside = {(i, j) for i, j in cells if ones[i] < zeros[j]}
        required = []
        for x, y in permutations(cells, 2):
            if x[0] <= y[0] and x[1] >= y[1]:
                if x in inside and y in inside:
                    required.append((y, x))
                elif x not in inside and y not in inside:
                    required.append((x, y))
        predicted = {w for w in permutations(cells)
                     if all(w.index(x) < w.index(y) for x, y in required)}
        walks = _orders(bits)
        _check(predicted == set(walks))
        total += len(walks)
        detours += sum(len(w) > 6 for w in walks.values())
        # Reverse each path to close it, then exchange the two blocks.
        first = next(iter(walks))
        w = walks[first]
        for other, u in list(walks.items())[1:]:
            a, b = w + w[::-1], u + u[::-1]
            _check(_loop(bits, a + b, first) == _loop(bits, b + a, other))
            paired += 1
    _check((total, detours, paired) == (320, 310, 310))
    return f"2x3 grid, 10 cuts, {total} orders, {detours} require repeats, {paired} paired walks"


def _grid():
    """Explore each reachable cut and touched set without a depth bound."""
    edges = {}
    cells = tuple(product(range(3), repeat=2))
    for w in product(range(2), repeat=6):
        if sum(w) == 3:
            edges[w] = []
            for k in range(5):
                if w[k] != w[k + 1]:
                    v, z = _swap(w, k)
                    edges[w].append((v, 1 << cells.index(z)))
    states = orders = 0
    for start in edges:
        f = [i for i, b in enumerate(start) if b]
        h = [i for i, b in enumerate(start) if not b]
        blocked = [0] * 9
        for (i, j), (r, s) in permutations(cells, 2):
            if i <= r and j >= s:
                if f[r] < h[s]:
                    blocked[3*i+j] |= 1 << (3*r+s)
                if f[i] > h[j]:
                    blocked[3*r+s] |= 1 << (3*i+j)
        todo = [(start, 0)]
        seen = set(todo)
        for w, mask in todo:
            for v, bit in edges[w]:
                step = (v, mask | bit)
                if step not in seen:
                    seen.add(step)
                    todo.append(step)
        states += len(seen)
        available = {}
        for w, mask in seen:
            # Exhaust arbitrary detours using only previously crossed pairs.
            closure = {w}
            visit = [w]
            moves = 0
            for u in visit:
                for v, bit in edges[u]:
                    if not mask & bit:
                        moves |= bit
                    elif v not in closure:
                        closure.add(v)
                        visit.append(v)
            expected = sum(1 << i for i in range(9)
                           if not (mask >> i & 1) and not (blocked[i] & ~mask))
            _check(moves == expected)
            available[mask] = moves

        @lru_cache(None)
        def count(mask):
            if mask == 511:
                return 1
            return sum(count(mask | (1 << i)) for i in range(9)
                       if available[mask] >> i & 1)

        orders += count(0)
    _check((len(edges), states, orders) == (20, 8790, 21504))
    return f"3x3 grid, 20 cuts, {states} reachable states, {orders} orders"


def _license():
    trits = range(3)
    flanks = tuple(product(trits, repeat=2))
    scans = {z[:k] for z in flanks for k in range(3)}
    choices = ((1, 2), (2, 1))

    def recover(h, e, pair):
        n = e * (h - pair[1]) % 3
        return n, e * (pair[0] - h - e*n) % 3

    def possibilities(h, e):
        # Start from each possible prehistory and run both gates forward.
        table = {s: set() for s in scans}
        for initial, (n, f) in product(trits, flanks):
            middle = (initial + e * f) % 3
            if (middle - e * n) % 3 != h:
                continue
            pair = ((initial - e * f) % 3, (middle + e * n) % 3)
            _check(pair == ((h + e * (n + f)) % 3, (h - e * n) % 3))
            _check(recover(h, e, pair) == (n, f))
            for k in range(3):
                table[(n, f)[:k]].add(pair)
        return table

    for h, p, e in product(trits, trits, (-1, 1)):
        left = possibilities(h, e)
        right = possibilities((h + e * p) % 3, -e)
        counts = [0, 0]
        for x, y in product(scans, repeat=2):
            for d, pair in enumerate(choices):
                required = (recover(h, e, pair), recover((h + e*p) % 3, -e, pair))
                certain = (left[x] | right[y]) == {pair}
                _check(certain == ((x, y) == required))
                if len(x) < 2 or len(y) < 2:
                    _check(not certain)
                    continue
                # Try doing nothing or toggling either bit on return.
                undo = [mask for mask in (0, 1, 2)
                        if all((bits ^ (1 << d) ^ mask) == bits for bits in range(4))]
                for center, live_a, live_b in product(range(2), repeat=3):
                    live = (live_a, live_b)
                    granted = bool(center and live[d] and certain)
                    reversible = any(right[y] == {choices[m - 1]} and live[m - 1]
                                     for m in undo if m)
                    _check(granted == bool(center and live[d] and
                                           left[x] == {pair} and reversible))
                    counts[d] += granted
        _check(counts == [2, 2])
    for r in range(10):
        eligible = sum(sum(w) >= 2 for w in product(range(2), repeat=r))
        rate = Fraction(sum(counts), 8 * len(flanks)**2) * Fraction(eligible, 2**r)**2
        _check(rate == (1 - Fraction(r + 1, 2**r))**2 / 162)
    return "18 central trades, 169 scan pairs each, 4/648 complete offers, radii 0-9"


def _cuts():
    for n in range(8):
        signatures = {tuple(sum(1 << i for i, v in enumerate(w) if v == k)
                            for k in range(n)) for w in permutations(range(n))}
        _check(len(signatures) == factorial(n))
    seeds = tuple(product(range(2), repeat=2))
    for n in range(6):
        for word in product(seeds, repeat=n):
            for i0, j0, x in product(range(2), repeat=3):
                views = []
                for y in range(2):
                    path = [(i0, j0, x, y)]
                    for a, t in word:
                        b, c = a ^ x ^ t, x ^ y
                        i, j, k, v = path.pop()
                        path.extend([(i, j, k, t), (a, b ^ k ^ t, c ^ v, v)])
                    _check(path[-1][-1] == y)
                    views.append(path[:-1] + [path[-1][:-1]])
                _check(views[0] == views[1])
    return "one-hot signatures through 7! assignments, masked paths through 5 recruits"


def controls():
    """Return deterministic results or raise on any disagreement."""
    return "\n".join(("Toggle " + _toggle(), "Toggle " + _grid(),
                      "License " + _license(), "Cuts " + _cuts()))


if __name__ == "__main__":
    print(controls())
