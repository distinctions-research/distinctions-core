"""Replay the five-site lower bound and an explicit four-offer separator.

The finite checks here exercise two particular refusal policies. See
PhaseProbe.Active.four and PhaseProbe.Active.sharp for the quantifiers.
"""
from itertools import permutations

OFFERS = [(x, y, d) for x, y in permutations(range(5), 2) for d in (1, 2)]
WITNESS = [(0, 1, 2), (2, 3, 2), (0, 2, 1), (0, 3, 1)]


def example(d):
    return {(0, 1): d, (2, 3): 1, (2, 4): 1, (3, 4): 1}


def step(graph, offer, reverse):
    x, y, d = offer
    pair = (min(x, y), max(x, y))
    if pair not in graph and any(sum(i in e for e in graph) >= 2 for i in (x, y)):
        if reverse:
            return False, {e: (-z) % 3 if x in e else z for e, z in graph.items()}
        return False, graph
    nxt = dict(graph)
    nxt[pair] = (graph.get(pair, 0) + d) % 3
    if not nxt[pair]:
        del nxt[pair]
    return True, nxt


def agree(left, right, depth, reverse):
    if depth == 0:
        return 0
    count = 0
    for offer in OFFERS:
        a, lnext = step(left, offer, reverse)
        b, rnext = step(right, offer, reverse)
        assert a == b
        count += 1 + agree(lnext, rnext, depth - 1, reverse)
    return count


def trace(d, reverse):
    graph = example(d)
    bits = []
    for offer in WITNESS:
        yes, graph = step(graph, offer, reverse)
        bits.append(int(yes))
    return bits


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    for active in (False, True):
        n = agree(example(1), example(2), 3, active)
        assert n == 65640
        assert trace(1, active) == [1, 1, 1, 1]
        assert trace(2, active) == [1, 1, 1, 0]
        print('reverse signs' if active else 'idle', n, 'short words agree; separator gives 1111 vs 1110')
