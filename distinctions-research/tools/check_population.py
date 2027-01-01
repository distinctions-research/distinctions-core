"""Independent finite checks for the mixed population in SustainWindow.

Run with python3 tools/check_population.py. All comparisons use integers
or rational numbers. The long window is checked by bounding its risk,
without sampling billions of attempted exchanges.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product


SITES = 1024
LAUNCH = 8_000_000
RESERVE = 1024
CAP = RESERVE + 4 * LAUNCH
WINDOW = 2**32
AUDIT = 200_000
BILLED = WINDOW - AUDIT
GRID = 10**30
BITS = (0, 1)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sign(reader):
    return reader[0] ^ reader[1]


def address(pilots):
    u, v, w = pilots
    return u ^ w, v ^ w


def exchange(left, right, pilots, state):
    """Run the actual port comparison, moving payloads only on a hit."""
    outgoing, raw, charged, first, second = state
    probe = raw[0] if charged else sign(outgoing)
    u, v, w = pilots
    masked = u ^ sign(left), v ^ sign(right), w ^ probe
    if address(masked) != address(pilots):
        return state
    installed = raw[1], raw[0] ^ raw[1]
    released = sign(outgoing), outgoing[0]
    return installed, released, 1 - charged, second, first


def check_gate():
    readers = tuple(product(BITS, repeat=2))
    pilots = tuple(product(BITS, repeat=3))
    require(Counter(map(address, pilots)) == {key: 2 for key in readers}, "unequal port masses")
    tried = 0
    for left, right, old, raw in product(readers, repeat=4):
        for h, charged in product(pilots, BITS):
            before = old, raw, charged, "A", "B"
            after = exchange(left, right, h, before)
            require(exchange(left, right, h, after) == before, "irreversible exchange")
            want = raw[0] if charged else sign(old)
            if sign(left) == sign(right) == want:
                require(sign(after[0]) == raw[0], "wrong installed sign")
                require(after[1] == (sign(old), old[0]), "wrong exported record")
                require(after[2:] == (1 - charged, "B", "A"), "wrong job transfer")
            else:
                require(after == before, "a failed address changed the cell")
            tried += 1
    return tried


def masses(n, k, spent):
    """Integer weights indexed by (change in positive count, reserve change).

    For a spent fraction 1/spent each charged draw has weight spent-1.
    A triple has two possible fresh signs, including on the spent branch.
    """
    l = n - k
    pos = k * (k - 1) * (k - 2)
    neg = l * (l - 1) * (l - 2)
    forward = spent - 1
    total = 2 * spent * n * (n - 1) * (n - 2)
    counts = {
        (1, 2): forward * k * (k - 1) * l,
        (-1, 2): forward * l * (l - 1) * k,
        (0, 2): forward * (pos + neg),
        (1, -4): neg,
        (-1, -4): pos,
        (0, -4): pos + neg,
    }
    counts[0, -1] = total - sum(counts.values())
    require(min(counts.values()) >= 0, f"negative mass at n={n}, k={k}")
    return counts, total


def check_census():
    """Enumerate all labelled sign populations and all ordered draws through size eight."""
    tried = 0
    for n in range(3, 9):
        triples = tuple(permutations(range(n), 3))
        for signs in product(BITS, repeat=n):
            # Vary all private axes and pilots across the labelled draws.
            readers = [(i % 2, bit ^ (i % 2)) for i, bit in enumerate(signs)]
            spent_draws, charged_draws = Counter(), Counter()
            for y, z, x in triples:
                pilots = y % 2, z % 2, x % 2
                for a, charged in product(BITS, repeat=2):
                    raw = a, (x + y + z + a) % 2
                    state = readers[x], raw, charged, 0, 1
                    new, _, fuel, first, _ = exchange(readers[y], readers[z], pilots, state)
                    # Bill from actual transfer and its direction, independent of the formula.
                    debit = (2 if charged else -4) if first else -1
                    require(debit == 3 * (charged - fuel) - 1, "inconsistent receipt")
                    draws = charged_draws if charged else spent_draws
                    draws[sign(new) - signs[x], debit] += 1
                    tried += 1
            # Reweight the two charge branches for the two supply laws.
            for spent in (10, 64):
                expected, total = masses(n, sum(signs), spent)
                observed = spent_draws.copy()
                for pair, count in charged_draws.items():
                    observed[pair] += (spent - 1) * count
                if dict(observed) != {p: w for p, w in expected.items() if w}:
                    raise AssertionError(f"wrong transition for {signs} at spent rate 1/{spent}")
                require(sum(observed.values()) == total, "missing ordered draw")
    return tried


def check_histories():
    """Compare full and count-only dynamics after each of six attempts.

    A negative balance removes a path permanently. Surviving weights are
    exact integers with the same implicit denominator on both sides.
    """
    cap = 3
    for spent in (10, 64):
        for k in range(4):
            launch = tuple((0, int(i < k)) for i in range(3))
            full = Counter({(launch, cap): 1})
            reduced = Counter({(k, cap): 1})
            for t in range(6):
                grown = Counter()
                projected = Counter()
                for (r, cash), weight in full.items():
                    for x, y, z in permutations(range(3)):
                        for a, charged in product(BITS, repeat=2):
                            raw = a, (t + cash + x) % 2
                            state = r[x], raw, charged, 0, 1
                            pilots = t % 2, a, x % 2
                            new, _, fuel, _, _ = exchange(r[y], r[z], pilots, state)
                            balance = min(cap, cash + 3 * (charged - fuel) - 1)
                            if balance >= 0:
                                readers = r[:x] + (new,) + r[x + 1:]
                                grown[readers, balance] += weight * (spent - 1 if charged else 1)
                full = grown
                for (r, cash), weight in full.items():
                    projected[sum(map(sign, r)), cash] += weight

                advanced = Counter()
                for (positive, cash), weight in reduced.items():
                    counts, _ = masses(3, positive, spent)
                    for (step, bill), count in counts.items():
                        balance = min(cap, cash + bill)
                        if balance >= 0 and count:
                            advanced[positive + step, balance] += weight * count
                reduced = advanced
                require(projected == reduced, f"joint law diverged on attempt {t + 1}")


def check_receipts():
    """Exhaust all seven-attempt payment histories at three reserve caps."""
    for cap in (0, 3, 11):
        for initial in range(cap + 1):
            for bills in product((2, -4, -1), repeat=7):
                cash, discarded = initial, 0
                for bill in bills:
                    discarded += max(0, cash + bill - cap)
                    cash = min(cap, cash + bill)
                delivered = bills.count(2) - bills.count(-4)
                require(cash + discarded + len(bills) == initial + 3 * delivered,
                        "clipped balance disagrees with signed sales")
                if cash >= 0:
                    require(3 * delivered >= len(bills) - cap, "receipt floor failed")
    require(CAP == 32_001_024 and BILLED == 4_294_767_296, "wrong window parameters")
    require((BILLED - CAP + 2) // 3 == 1_420_922_091, "wrong signed sales guarantee")


def check_deficit():
    """Compute the weak-supply potential drift directly from all seven branches."""
    for n in (128, 129, SITES):
        # Scale both coefficients by ten at spent probability 1/10.
        target = 10 * n**2 - 4 * (n - 1) * (n - 2)
        price = 9 * (n - 2)
        for k in range(n + 1):
            counts, total = masses(n, k, 10)
            m = 2 * k - n
            drift = sum(w * (target * bill + price * ((m + 2 * step)**2 - m**2))
                        for (step, bill), w in counts.items())
            require(16 * drift <= -target * total, f"deficit at n={n}, k={k}")
            if k in (0, n):
                income = sum(w * bill for (_, bill), w in counts.items())
                require(20 * income == total, "unanimity should initially be profitable")
    require(16 * (CAP + 4) + 24 * SITES == 512_041_024, "weak lifetime bound")


def check_strong_supply():
    """Check all counts at the example size, including both service boundaries."""
    n = SITES
    for k in range(n + 1):
        counts, total = masses(n, k, 64)
        m = 2 * k - n
        if n // 16 < k < 15 * n // 16:
            inverse = sum(Fraction(w, (m + 2 * step)**2 + 12 * n)
                          for (step, _), w in counts.items())
            require(320 * n * (m**2 + 12 * n) * inverse <= (320 * n - 1) * total,
                    f"launch inequality at k={k}")
        if k >= 7 * n // 8:
            revenue = sum(w * Fraction(20, 21)**bill for (_, bill), w in counts.items())
            require(revenue <= total, f"reserve risk at k={k}")
            if k <= 15 * n // 16:
                net = sum(w * (1 if step == 1 else -2 if step == -1 else 0)
                          for (step, _), w in counts.items())
                require(net >= 0, f"orientation buffer at k={k}")
        # For a specified target, take k positive signs among its n-1 peers.
        if k < n:
            others = n - 1 - k
            same = k * (k - 1) + others * (others - 1)
            require(6 * n * 63 * same >= total, f"replacement rate at peer count {k}")


def upper_power(base, exponent):
    """Mirror the integer certificate, using the binary digits from left to right."""
    factor = (base.numerator * GRID) // base.denominator + 1

    def multiply(a, b):
        bound = a * b // GRID + 1
        require(0 < bound * GRID - a * b <= GRID, "rounding went downward")
        return bound

    upper = GRID
    for digit in bin(exponent)[2:]:
        upper = multiply(upper, upper)
        if digit == "1":
            upper = multiply(upper, factor)
    return upper


def check_risk():
    n = SITES
    launch = upper_power(1 - Fraction(1, 320 * n), LAUNCH)
    reserve = upper_power(Fraction(20, 21), RESERVE)
    unseen = upper_power(1 - Fraction(1, 6 * n), AUDIT)
    require((launch, reserve, unseen) == (24_951_186_169_963_983_521, 200_520_027,
                                          7_272_089_605_397_883), "power certificate mismatch")
    start = (1 + Fraction(n, 12)) * Fraction(launch, GRID)
    service = (WINDOW + 1) * (Fraction(1, 2**(n // 16)) + Fraction(reserve, GRID))
    turnover = n * Fraction(unseen, GRID)
    require(start + service + turnover < Fraction(24, 10**10), "joint risk budget exceeded")


if __name__ == "__main__":
    gates = check_gate()
    draws = check_census()
    check_histories()
    check_receipts()
    check_deficit()
    check_strong_supply()
    check_risk()
    print(f"{gates:,} gate inputs and {draws:,} labelled draws passed.")
    print("Seven branches and six-attempt history laws passed for both supplies.")
    print("Receipts, weak deficit and strong supply bounds passed.")
    print("Joint failure bound below 2.4 billionths at 1,024 sites.")
