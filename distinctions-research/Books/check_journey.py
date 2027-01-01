"""Exact finite examples from the research history. No model training required."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def depth(rows):
    """Best worst-case number of single-column questions, chosen adaptively."""
    @cache
    def solve(subset):
        if len(subset) <= 1:
            return 0
        costs = []
        for col in range(len(rows[0])):
            yes = frozenset(i for i in subset if rows[i][col] == '1')
            if yes and yes != subset:
                costs.append(1 + max(solve(yes), solve(subset - yes)))
        return min(costs)
    return solve(frozenset(range(len(rows))))


def objects():
    all_rows = set(product(range(2), repeat=3))
    legal = {x for x in all_rows if sum(x) % 2 == 0}
    assert len(legal) == 4 and len(all_rows) == 8
    for i, j in combinations(range(3), 2):
        pairs = {(x[i], x[j]) for x in legal}
        assert len(pairs) == 4
        assert pairs == {(x[i], x[j]) for x in all_rows}
    cutoff = ['1' * i + '0' * (8 - i) for i in range(9)]
    single = [format(i, '08b') for i in [0] + [1 << j for j in range(8)]]
    assert (depth(cutoff), depth(single)) == (4, 8)


def wheel():
    # Every lamp sign is multiplied by the parity sign of a subset of the ten bits.
    # Different masks are orthogonal on uniformly weighted inputs.
    def mask(word):
        pos = 0
        bits = 0
        for letter in word:
            if letter == 'C':
                pos = (pos - 1) % 10
            bits ^= 1 << ((pos + (letter == 'B')) % 10)
            if letter != 'C':
                pos = (pos + 1) % 10
        return bits
    assert [len({mask(w) for w in product(keys, repeat=9)})
            for keys in ('AC', 'AB')] == [10, 512]
    histories = set()
    for lamp, value in product(range(2), range(1024)):
        histories.add(tuple(lamp ^ ((value & mask('A' * k)).bit_count() % 2)
                            for k in range(11)))
    assert len(histories) == 2048


def observation():
    cue = Fraction(1, 100)
    assert cue ** 3 == Fraction(1, 1_000_000)
    assert cue ** 2 == Fraction(1, 10_000)
    fixed = ['000000', '000001', '000010', '000011', '111100']
    left = fixed + ['110000', '101000', '100100']
    right = fixed + ['001100', '010100', '011000']
    def distances(rows):
        return [sum(a != b for a, b in zip(x, y)) for x, y in combinations(rows, 2)]
    assert distances(left) == distances(right)
    assert (depth(left), depth(right)) == (3, 4)
    for forward, backward, totals in [(2, 4, (6, 12)), (3, 3, (9, 9))]:
        assert forward + backward == 6
        assert max(forward, backward) <= 2 * min(forward, backward)
        assert (3 * forward, 3 * backward) == totals


if __name__ == '__main__':
    objects()
    wheel()
    observation()
    print("Journey checks passed for the prologue and episodes 1, 6 and 10.")
