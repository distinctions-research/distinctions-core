"""Exact parity replay of the prescribed 30 offers in core/cells.py.

Run python3 -B drive_ring.py PATH_TO_EXTRACTED_PORTABLE_PACKET. For each of two seeded
physical lifts we count all parity tapes for this proposal word and its
reverse. The odds compare the two tape probabilities conditional on their
respective proposal words. No stationary distribution is inferred.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from random import Random
import sys

root = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
assert (root / "core/cells.py").is_file(), "Supply path to the extracted System Theory archive"
sys.path.insert(0, str(root / "core"))
import cells

WORD = (0, 1, 2, 1, 1, 1, 0, 1, 1, 1, 2, 1, 0, 0)
LAP = ((6, "F"), (2, "P"), (6, "P"), (10, "P"), (6, "F"),
       (5, "T"), (4, "T"), (7, "T"), (8, "T"), (2, "P"),
       (10, "P"), (4, "T"), (5, "T"), (8, "T"), (7, "T"))
OFFERS = LAP * 2
Q, U, DRIVES = 3, 2, (0, -1, -2)


def weights(kind, v):
    """Fresh, spent masses. A front uses a fair parity."""
    power = {"P": U, "F": v, "T": 0}[kind]
    return Q**max(power, 0), Q**max(-power, 0)


@lru_cache(maxsize=None)
def proposal(state, op):
    """Read the endpoint from the signed proposed crossing.

    A front points toward the larger of its two slot values. Its choice
    of orientation has no effect on the unbiased crossing probability.
    """
    i, kind = op
    new, p, f = cells.apply(state, i, kind, True)
    before, after = cells.project(state), cells.project(new)
    assert (after, p, f) == cells.apply(before, i, kind)
    if new == state:
        assert p == f == 0
        return None
    assert cells.decoded(new) == cells.decoded(state)
    assert cells.legal(after[0])
    delta = cells.metrics(after[0])[2] - cells.metrics(before[0])[2]
    assert delta == 2*p - f
    sign = p if kind == "P" else f if kind == "F" else after[0][i] - before[0][i]
    assert sign
    return new, p, f, int(sign < 0)


def call(state, op, pair):
    """One reversible call. Keep the first raw bit and emit the new parity."""
    offer = proposal(state, op)
    if offer is None:
        return state, pair, 0, 0, "blocked"
    new, p, f, endpoint = offer
    first, second = pair
    spent = first ^ second
    dest, emitted = 1 - spent, 1 - endpoint
    out = (first, first ^ emitted)
    if dest == endpoint:
        assert out == pair
        return state, out, 0, 0, "rejected"
    return new, out, p, f, "accepted"


@lru_cache(maxsize=None)
def branches(state, op):
    """Check both parities and both possible fair bits at every reachable call."""
    results = []
    for u in (0, 1):
        for first in (0, 1):
            raw = (first, first ^ u)
            new, out, p, f, status = call(state, op, raw)
            assert call(new, op, out) == (state, raw, -p, -f, status)
            if status != "accepted":
                assert (state, raw, 0, 0) == (new, out, p, f)
            else:
                assert new != state and out != raw
            emitted = out[0] ^ out[1]
            for v in DRIVES:
                mass = weights(op[1], v)
                assert Fraction(mass[u], mass[emitted]) == Fraction(Q)**(U*p + v*f)
            outcome = (new, p, f, status)
            if first == 0:
                results.append(outcome)
            else:
                assert outcome == results[-1]
    assert sorted(row[-1] for row in results) in (
        ["accepted", "rejected"], ["blocked", "blocked"])
    return results


def replay(start, direction):
    """Construct the all-crossing tape, then rewind with every output pair."""
    state, p, f = start, 0, 0
    record = []
    ratios = [Fraction(1) for _ in DRIVES]
    for j, op in enumerate(OFFERS):
        u = proposal(state, op)[3]
        first = j % 2
        raw = (first, first ^ u)
        assert call(state, op, (first, raw[1] ^ 1)) == (
            state, (first, raw[1] ^ 1), 0, 0, "rejected")
        new, out, dp, df, status = call(state, op, raw)
        assert status == "accepted"
        record.append((op, raw, out, state, dp, df))
        for k, v in enumerate(DRIVES):
            mass = weights(op[1], v)
            ratios[k] *= Fraction(mass[u], mass[out[0] ^ out[1]])
        state, p, f = new, p + dp, f + df
        if j + 1 == len(LAP):
            assert cells.project(state) == cells.project(start) and state != start
    assert state == start and (p, f) == (-2*direction, -4*direction)
    for op, raw, out, old, dp, df in reversed(record):
        assert call(state, op, out) == (old, raw, -dp, -df, "accepted")
        state = old
    assert state == start
    assert ratios == [Fraction(Q)**(U*p + v*f) for v in DRIVES]
    return p, f, ratios


def census(start, offers):
    """Merge equal microscopic states and ledgers, retaining all multiplicities.

    Each row holds the tape count and three exact unnormalized masses.
    Blocked calls still take one input pair and return it unchanged.
    """
    size = 1 + len(DRIVES)
    rows = {(start, 0, 0, 0, 0): [1]*size}
    totals = [1]*size
    for op in offers:
        mass = [(1, 1)] + [weights(op[1], v) for v in DRIVES]
        totals = [z * sum(w) for z, w in zip(totals, mass)]
        nxt = defaultdict(lambda: [0]*size)
        for (state, p, f, rejected, blocked), counts in rows.items():
            for u, (new, dp, df, status) in enumerate(branches(state, op)):
                key = (new, p+dp, f+df, rejected+(status == "rejected"),
                       blocked+(status == "blocked"))
                ledger = nxt[key]
                for k in range(size):
                    ledger[k] += counts[k] * mass[k][u]
        rows = nxt
    assert totals == list(map(sum, zip(*rows.values())))
    assert totals[0] == 2**len(offers)
    rejected = sum(r * counts[0] for (_, _, _, r, _), counts in rows.items())
    blocked = sum(b * counts[0] for (_, _, _, _, b), counts in rows.items())
    assert 2*rejected + blocked == len(offers)*totals[0]
    closed = {(p, f, r, b): counts for (s, p, f, r, b), counts in rows.items()
              if s == start}
    return closed, rejected, blocked


def test(direction):
    start = cells.lifts(tuple(direction*x for x in WORD), Random(420), [0]*len(WORD))
    p, f, ratios = replay(start, direction)
    paths, rejected, blocked = census(start, OFFERS)
    reverse, _, _ = census(start, OFFERS[::-1])
    assert len(paths) == len(reverse)
    for (i, j, r, b), counts in paths.items():
        other = reverse[-i, -j, r, b]
        assert j == 2*i and counts[0] == other[0]
        for k, v in enumerate(DRIVES, 1):
            assert Fraction(counts[k], other[k]) == Fraction(Q)**(U*i + v*j)
    assert paths[p, f, 0, 0][0] == 1
    closed = sum(z[0] for z in paths.values())
    active = sum(z[0] for (i, _, _, _), z in paths.items() if i)
    assert closed == 27409860 and active == 1
    print(f"Loop (P,F)=({p},{f}), paired odds for v=0,-1,-2:",
          ", ".join(map(str, ratios)))
    print(f"  {closed} exact returns ({active} with nonzero P), "
          f"{rejected} rejected calls, {blocked} blocked calls.")
    branches.cache_clear()
    proposal.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Enable Python assertions.")
    print("Fixed 30 offers, q=3, u=2. All 2^30 parity tapes per lift and order.")
    for orientation in (1, -1):
        test(orientation)
    print("Counts use forward order. Reverse order and every raw-pair inverse checked.")
