"""Small exact replays of five examples. Each case checks a finite example against a saved output.

Run python3 -B tools/flagships.py to compare all five, or name one example.
Use --write to regenerate the selected results after reviewing changes.
"""

import argparse
import difflib
import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path


FIXTURE = Path(__file__).with_suffix(".json")
BITS = (0, 1)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def access():
    """WitnessAccess.endpoint. Exhibit all ten sharp, orthogonal real tests."""
    identity = ((1, 0), (0, 1))
    x = ((0, 1), (1, 0))
    z = ((1, 0), (0, -1))

    def tensor(a, b):
        return [[u * v for u in row for v in col] for row in a for col in b]

    def mul(a, b):
        return [[sum(u * v for u, v in zip(row, col)) for col in zip(*b)] for row in a]

    def trace(a):
        return sum(row[i] for i, row in enumerate(a))

    listed = [tensor(a, b) for a, b in product((identity, z, x), repeat=2)]
    unit = listed[0]
    hidden = mul(tensor(z, z), tensor(x, x))
    tests = listed + [hidden]
    dim = len(unit) * (len(unit) + 1) // 2
    require(len(tests) == dim, "incomplete real symmetric basis")
    for i, a in enumerate(tests):
        require(a == list(map(list, zip(*a))) and mul(a, a) == unit, "unsharp test")
        for j, b in enumerate(tests):
            require(trace(mul(a, b)) == 4 * (i == j), "incorrect Gram matrix")
    answers = []
    reports = []
    for sign in (-1, 1):
        # Four times rho. Sharpness of W makes I ± W twice a projection.
        rho4 = [[u + sign * v for u, v in zip(a, b)] for a, b in zip(unit, hidden)]
        hits = [trace(mul(rho4, a)) for a in tests]
        require(hits == [4] + [0] * 8 + [4 * sign], "sign sectors disagree on the list")
        answers.append(hits[-1] // 4)
        reports.append(hits[:-1])
    return {"axes_per_owner": 2, "listed_fraction": str(Fraction(len(listed), dim)),
            "without_identity": str(Fraction(len(listed)-1, dim-1)),
            "hidden_expectations": answers,
            "listed_differences": sum(x != y for x, y in zip(*reports))}


def carriers():
    """RallyCarriers.fair_side. Keep the common amplitude denominator implicit."""
    basis = tuple(product(BITS, repeat=2))

    def pass_once(psi, sign):
        # B = (F + sign i I) / sqrt(2). Store each numerator as two integers.
        out = {}
        for (a, b), (re, im) in psi.items():
            u, v = psi[b, a]
            out[a, b] = u - sign * im, v + sign * re
        return out

    schedules = 0
    left_curve = []
    for n in range(8):
        for signs in product((-1, 1), repeat=n):
            schedules += 1
            for side, bit in basis:
                hits = [0, 0]
                for other in BITS:
                    launch = (bit, other) if side == 0 else (other, bit)
                    psi = {pair: (int(pair == launch), 0) for pair in basis}
                    for sign in signs:
                        psi = pass_once(psi, sign)
                    mass = {p: u*u + v*v for p, (u, v) in psi.items()}
                    require(sum(mass.values()) == 2**n, "incorrect amplitude normalization")
                    for i in BITS:
                        hits[i] += sum(m for p, m in mass.items() if p[i] == bit)
                    if signs == (1, 1):
                        require(psi[launch[::-1]] == (0, 2), "two passes must give iF")
                    if signs == (1,)*4:
                        require(psi[launch] == (-4, 0), "four passes must give -I")
                success = Fraction(sum(hits), 4 * 2**n)
                require(success == Fraction(3, 4), "fair-side read failed")
                if side == bit == 0 and signs == (1,)*n:
                    left_curve.append(str(Fraction(hits[0], 2 * 2**n)))
    return {"schedules": schedules, "max_passes": len(left_curve)-1,
            "fair_side": str(success), "left_read_left_launch_constant_sign": left_curve}


def barrier():
    """RallyTwin.twin. Compare a shrinking line with a periodic copy of the cone."""
    def choose(q, seen):
        return (2*q + sum((j+1)*x for j, x in enumerate(seen))) % 5

    def update(q, near):
        return near[q % len(near)] ^ (near[0] & near[-1]) ^ (q % 2)

    results = []
    for radius, width, horizon in [(0, 3, 4), (1, 2, 3), (2, 1, 2)]:
        margin = radius * horizon
        size = width + 2 * margin
        diaries = set()
        for core in product(BITS, repeat=size):
            # The line has unrelated exterior values. Trim its outer radius
            # at each date so no artificial boundary value enters the test.
            halo = margin + 2
            line = (0,)*halo + core + (1,)*halo
            ring = core
            left = right = 1
            diary = []
            for t in range(horizon + 1):
                pad = margin - t * radius
                window = line[halo+pad:halo+pad+width]
                view = ring[margin:margin+width]
                require((left, window) == (right, view), "different adaptive transcripts")
                require(line[halo:-halo] == ring[margin-pad:margin+width+pad], "cone mismatch")
                diary.append((left, window))
                if t == horizon:
                    break

                left, right = choose(left, window), choose(right, view)
                line = tuple(update(left, line[i:i+2*radius+1])
                             for i in range(len(line)-2*radius))
                ring = tuple(update(right, [ring[(i+j) % size]
                                             for j in range(-radius, radius+1)])
                             for i in range(size))
            diaries.add(tuple(diary))
        results.append({"radius": radius, "width": width, "horizon": horizon,
                        "ring_size": size, "words": 2**size, "diaries": len(diaries)})
    return results


def echo():
    """SustainEcho. Bit x of each integer is the value at horizontal site x."""
    def collide(z):
        s, l, r, a, b = z
        # Exchange just 1100 and 0011 at height zero.
        flip = (l & r & ~(a[0] | b[0])) | (a[0] & b[0] & ~(l | r))
        return s, l ^ flip, r ^ flip, (a[0] ^ flip,) + a[1:], (b[0] ^ flip,) + b[1:]

    def advance(z, n):
        s, l, r, a, b = z
        left = (l >> 1) | ((l & 1) << (n-1))
        right = ((r << 1) % (1 << n)) | (r >> (n-1))
        return collide((s ^ r ^ left, left, right, a[-1:]+a[:-1], b[1:]+b[:1]))

    def reflect(z, n):
        s, l, r, a, b = z
        return collide((s ^ (2**n-1), r, l, b, a))

    def defect(z, n):
        s, l, r, _, _ = z
        previous = ((s << 1) % (1 << n)) | (s >> (n-1))
        return previous ^ s ^ l ^ r

    def mass(z):
        _, l, r, a, b = z
        return sum(bin(x).count("1") for x in (l, r, *a, *b))

    for q in product(BITS, repeat=4):
        l, r, a, b = q
        _, u, v, c, d = collide((0, l, r, (a,), (b,)))
        expected = (a, b, l, r) if l == r and a == b else q
        require((u, v, c[0], d[0]) == expected, "wrong local collision")

    states = 0
    for s, l, r, a, c, b, d in product(range(4), repeat=7):
        z = s, l, r, (a, c), (b, d)
        out = advance(z, 2)
        require(collide(collide(z)) == z and reflect(reflect(z, 2), 2) == z, "involution")
        require(reflect(advance(reflect(out, 2), 2), 2) == z, "time reflection")
        require(mass(z) == mass(out) and defect(z, 2) == defect(out, 2), "conservation")
        states += 1

    # Duplicate each visible bit. The height exceeds the replay time so
    # a record cannot return to the active row in this experiment.
    n, steps = 8, 6
    empty = (0,)*(steps+1)
    signals = [sum(3 << (2*j) for j in range(n//2) if x >> j & 1) for x in range(16)]
    receipts = 0
    for s, selectors in product(signals, repeat=2):
        walls = defect((s, 0, 0, empty, empty), n)
        z = s, walls & ~selectors, walls & selectors, empty, empty
        marks = []
        for _ in range(steps):
            _, l, r, _, _ = z
            pair = sum(1 << x for x in range(n)
                       if (l >> ((x+1) % n)) & (r >> ((x-1) % n)) & 1)
            marks.insert(0, pair)
            receipts += bin(pair).count("1")
            out = advance(z, n)
            require(reflect(advance(reflect(out, n), n), n) == z, "clean time reflection")
            require(defect(out, n) == 0 and out[1] & out[2] == 0, "broken wall law")
            for age, mark in enumerate(marks):
                require(out[3][age] == out[4][-age] == mark, "lost witness")
            z = out
    require(receipts > 0, "no witness exercised")
    return {"local_words": 16, "two_by_two_states": states, "clean_launches": len(signals)**2,
            "steps": steps, "paired_receipts": receipts}


def rings():
    """Can one launch answer both possible shift questions?"""
    def trace(read, direction):
        return tuple(read(t*direction) for t in range(3))

    directions = (-1, 1)
    line = [trace(lambda x: int(x == -2), sign) for sign in directions]
    table = []
    for n in range(1, 6):
        scores = []
        for state in product(BITS, repeat=n):
            pair = [trace(lambda x: state[x % n], sign) for sign in directions]
            scores.append(tuple(one == other for one, other in zip(line, pair)))
        possible = all(any(pair[i] for pair in scores) for i in range(2))
        best = max(map(sum, scores))
        require(possible == (n >= 3), 'wrong single-direction threshold')
        require((best == 2) == (n == 5), 'wrong fixed-launch threshold')
        # Guess "line" iff the data match its predicted history.
        success = Fraction(1, 2) + Fraction(2-best, 4)
        table.append(dict(sites=n, either_separately=possible, best_matches=best,
                          minimum_test_success=str(success)))
    return {'line': line, 'by_size': table}


REPLAYS = {f.__name__: f for f in (access, carriers, barrier, echo, rings)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", nargs="?", choices=REPLAYS)
    parser.add_argument("--write", action="store_true", help="update the selected fixtures")
    args = parser.parse_args()
    selected = [args.example] if args.example else REPLAYS
    actual = {name: REPLAYS[name]() for name in selected}
    raw = FIXTURE.read_text(encoding="utf-8") if FIXTURE.exists() else "{}"
    try:
        saved = json.loads(raw)
    except json.JSONDecodeError:
        if args.write and args.example:
            parser.error("Cannot merge invalid JSON. Use --write for all examples.")
        saved = None

    def render(data):
        return json.dumps(data, sort_keys=True, indent=2) + "\n"

    if args.write:
        if args.example:
            actual = {**saved, **actual}
        FIXTURE.write_text(render(actual), encoding="utf-8")
        print("Updated", FIXTURE.name, *selected)
        return 0
    if args.example and isinstance(saved, dict):
        saved = {k: v for k, v in saved.items() if k == args.example}
    before = render(saved) if saved is not None else raw
    if before != render(actual):
        sys.stderr.writelines(difflib.unified_diff(
            before.splitlines(True), render(actual).splitlines(True),
            fromfile=FIXTURE.name, tofile="replay"))
        return 1
    print("Verified", *selected)
    return 0


if __name__ == "__main__":
    sys.exit(main())
