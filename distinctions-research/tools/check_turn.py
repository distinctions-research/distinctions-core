"""Exact finite-cut checks for The Fourth Turn, spans 1 through 128.

Each column j starts at delay 2d+j with two free two-bit words (e,h).
The left edge supplies 2d further free control words. All 8d+4 bits
are independent and uniform. Counts refer to these initial assignments.
"""

from itertools import count, product


def route(d):
    """Build the observations as pairs of GF(2) linear forms (integer masks)."""
    bits = count()

    def fresh():
        return 1 << next(bits), 1 << next(bits)

    controls = [fresh() for _ in range(2*d)]
    outgoing, returning = [], []
    for j in range(d+1):
        e, h = fresh(), fresh()
        outgoing.append(e)
        if j == 0:
            wait = [e]
        labels = [None] * (2*d+j+1)
        labels[-1] = h
        for t in reversed(range(2*d+j)):
            u = controls[t]  # left label at the target date
            z = e[0] ^ h[0] ^ u[0], e[1] ^ h[1] ^ u[1]
            e, h = (e[1] ^ z[1], e[0] ^ z[0]), z
            labels[t] = h
            if j == 0:
                wait.append(e)
        returning.append(e)
        controls = labels

    # The physical path visits A,B,C. Leave D out of the selection.
    path = outgoing[:0:-1] + wait + returning[1:-1]
    turns = {0, d, 3*d}
    rows = [(a ^ b, int(i in turns)) for i, (a, b) in enumerate(path)]
    a, b, c, last = outgoing[-1], outgoing[0], returning[0], returning[-1]
    word = [a[i] ^ b[i] ^ c[i] ^ last[i] for i in range(2)]
    return next(bits), rows, last[0] ^ last[1], word


def solutions(n, equations):
    """Eliminate the highest remaining bit. Each free bit doubles the count."""
    basis = {}
    for mask, rhs in equations:
        while mask:
            pivot = mask.bit_length()
            if pivot not in basis:
                basis[pivot] = mask, rhs
                break
            row, value = basis[pivot]
            mask ^= row
            rhs ^= value
        else:
            if rhs:
                return 0
    return 1 << (n - len(basis))


def exhaustive(d):
    """Independent small-window check with concrete bits and no elimination."""
    # At span one use full words. For larger spans enumerate routing parities,
    # on which the bit swap is the identity.
    alphabet = range(4 if d == 1 else 2)
    total, restored = 0, 0
    for cut in product(alphabet, repeat=4*d+2):
        left = cut[:2*d]
        columns = []
        for j in range(d+1):
            i = 2*d + 2*j
            e, h = cut[i:i+2]
            visits, labels = [e], [h]
            for u in reversed(left):
                h ^= e ^ u
                e ^= h
                if d == 1:
                    e = (0, 2, 1, 3)[e]
                visits.append(e)
                labels.append(h)
            columns.append(visits)
            left = labels[::-1]
        path = ([v[0] for v in columns[:0:-1]] + columns[0]
                + [v[-1] for v in columns[1:]])
        if [i for i, x in enumerate(path[:-1]) if x in (1, 2)] != [0, d, 3*d]:
            continue
        if path[-1] not in (1, 2):
            raise AssertionError(f"span {d}: missing fourth turn")
        total += 1
        restored += (path[0] ^ path[d] ^ path[3*d] ^ path[-1]) == 0
    return total, restored


def check(d):
    n, rows, fourth, word = route(d)
    rank = 4*d + 1 - (d+2)//3
    total = solutions(n, rows)
    if n != 8*d+4 or len(rows) != 4*d or total != 1 << (n-rank):
        raise AssertionError(f"span {d}: wrong route rank or inconsistent cut")
    if solutions(n, rows + [(fourth, 0)]):
        raise AssertionError(f"span {d}: fourth turn is optional")
    counts = [solutions(n, rows + list(zip(word, pair)))
              for pair in product(range(2), repeat=2)]
    perfect = d >= 2 and (d & (d-1)) == 0
    expected = [total, 0, 0, 0] if perfect else [total//2, 0, 0, total//2]
    if counts != expected:
        raise AssertionError(f"span {d}: unexpected corner counts {counts}")
    if d <= 3:
        observed, restored = exhaustive(d)
        copies = 1 if d == 1 else 1 << (4*d+2)
        if copies * observed != total or (d == 1 and restored != counts[0]):
            raise AssertionError(f"span {d}: exhaustive check disagrees")


if __name__ == "__main__":
    for span in range(1, 129):
        check(span)
    print("Spans 1–128 passed rank, forced turn and corner counts.")
    print("Exhaustive checks passed for full words at 1 and parities at 2 and 3.")
