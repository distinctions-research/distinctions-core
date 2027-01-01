"""Finite checks of the matched parity tasks. Python 3.10+, standard library.

Each integer is a binary column. Bit i indicates whether the corresponding
raw input participates in output parity i. Row addresses start at zero.
All codes here are linear, so equality on unit inputs suffices to test them
on the entire cube. The lower certificates allow arbitrary local decoding.
"""
from itertools import combinations
from math import comb


def rank(words):
    """Binary rank by eliminating the most significant occupied position."""
    basis = {}
    for x in words:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def rows(columns, d):
    """Transpose a list of d-bit words into one input mask per output."""
    return [sum(1 << j for j, v in enumerate(columns) if (v >> i) & 1)
            for i in range(d)]


def matched_pair(s):
    """Low and high broadcast tasks on y[0:s+2], h[0:s]."""
    assert s >= 1
    Y = (1 << (s+2)) - 1
    low = [1 << i for i in range(s)]
    high = low.copy()
    selected = []
    for i in range(s):
        y, h = 1 << i, 1 << (s+2+i)
        low.extend([Y ^ h, h, Y ^ y, Y ^ y])
        selected.append(len(high) + 1)  # the column supported on y_i and h_i
        high.extend([Y ^ y ^ h, y ^ h, Y, Y])
    selected.append(high.index(Y))
    for i in (s, s+1):
        low.append(Y ^ (1 << i))
        high.append(1 << i)
    return low, high, selected


def verify_public(columns, s, high):
    """Evaluate the broadcast and every local correction on each unit input.

    The low message is one common parity applying to all y outputs. The high
    message also sends h_i, which is added to both y_i and h_i. The only
    direct wires on the high side are singleton y columns.
    """
    Y = (1 << (s+2)) - 1
    width = 1+s if high else 1
    messages = []
    for v in columns:
        if high:
            # The added h_i labels occur on both the large and pair columns.
            h = v >> (s+2)
            common = int((v & Y).bit_count() > 1)
            message = (h << 1) | common
            direct = v if v.bit_count() == 1 else 0
        else:
            message = int(v.bit_count() > 1)
            direct = (v ^ Y) if message else v
        assert 0 <= message < (1 << width)
        assert direct.bit_count() <= 1
        h_bits = message >> 1
        public = (Y if message & 1 else 0) ^ h_bits ^ (h_bits << (s+2))
        assert public ^ direct == v
        messages.append(message)
    assert rank(messages) == width


def verify_profiles(columns, s):
    """Check the common closed-form histogram on every ordered pair i < j."""
    d = 2*s+2
    n = 5*s+2
    assert len(columns) == n and all(0 < x < (1 << d) for x in columns)
    assert rank(columns) == d
    masks = rows(columns, d)
    sizes = [m.bit_count() for m in masks]
    assert sizes == [3*s+1]*(s+2) + [2]*s
    for i, j in combinations(range(d), 2):
        both = (masks[i] & masks[j]).bit_count()
        if j < s+2:
            expected = 3*s - int(i < s) - int(j < s)
        elif i < s+2:
            expected = 1
        else:
            expected = 0
        assert both == expected
        # These four counts fix the full two-row profile up to input renaming.
        counts = (n-sizes[i]-sizes[j]+both, sizes[i]-both, sizes[j]-both, both)
        assert min(counts) >= 0 and sum(counts) == n
        # All y rows touch all other rows, h rows have disjoint supports.
        assert (both == 0) == (i >= s+2)


def verify_separation(s):
    low, high, selected = matched_pair(s)
    for is_high, matrix in enumerate((low, high)):
        verify_profiles(matrix, s)
        verify_public(matrix, s, is_high)
    # A flip with multiple effects excludes a zero-bit low protocol.
    assert max(v.bit_count() for v in low) > 1
    # The independent h supports permit zero private rate for all s h readers.
    # Every other simultaneously exact set is a single y or a subset of h.
    # Thus a minimum of (2s+2)-s readers each need one private bit.
    Y = (1 << (s+2)) - 1
    chosen = [high[i] for i in selected]
    assert chosen == [(1 << i) | (1 << (s+2+i)) for i in range(s)] + [Y]
    # Distinct points on this subcube cannot use the same message. Every
    # nonzero difference of raw weight k produces output weight strictly > k.
    # Check each difference through s=16, then check all weight classes.
    if s <= 16:
        totals = [0]*(s+2)
        for subset in range(1, 1 << (s+1)):
            output = 0
            mask = subset
            while mask:
                bit = mask & -mask
                output ^= chosen[bit.bit_length()-1]
                mask ^= bit
            k = subset.bit_count()
            assert output.bit_count() == (s+2 if subset >> s else 2*k)
            assert output.bit_count() > k
            totals[k] += 1
        assert totals[1:] == [comb(s+1, k) for k in range(1,s+2)]
    for pairs in range(s+1):
        difference = ((1 << pairs)-1) * (1 + (1 << (s+2)))
        assert difference.bit_count() == 2*pairs
        assert pairs == 0 or difference.bit_count() > pairs
        assert (difference ^ Y).bit_count() == s+2 > pairs+1


def verify_even_odd(r):
    """Check both powers-of-two constructions, including the upper codes."""
    m = 1 << r
    units = [1 << i for i in range(m)]
    parity_sets = [set(), set()]
    for v in range(1 << m):
        parity_sets[v.bit_count() % 2].add(v)
    even, odd = parity_sets
    assert len(even) == len(odd) == (1 << (m-1))
    # Flipping any omitted coordinate bijects the original column lists while
    # fixing all observed rows. The added unit columns match by identity.
    for unit in units:
        assert all((v ^ unit) in odd for v in even)
    for parity, base in enumerate(parity_sets):
        matrix = sorted(base) + units
        assert rank(matrix) == m
        checks = [j | (m if parity else 0) for j in range(m)]
        assert rank(checks) == r+parity
        single = {check: 1 << j for j, check in enumerate(checks)}
        kernel = []
        for v in matrix:
            syndrome = 0
            u = v
            while u:
                bit = u & -u
                syndrome ^= checks[bit.bit_length()-1]
                u ^= bit
            # With the extra parity check the syndrome is (1,j). For the
            # ordinary check, a zero syndrome needs no direct correction.
            if syndrome:
                assert syndrome in single
                direct = single[syndrome]
                assert checks[direct.bit_length()-1] == syndrome
            else:
                direct = 0
            common = v ^ direct
            assert direct.bit_count() <= 1 and (common ^ direct) == v
            kernel.append(common)
        bits = m-r-parity
        assert rank(kernel) == bits
        # A radius-one ball contains at most m words of the selected parity.
        # The message used at input zero must have an all-zero center and
        # therefore covers only one even word. This forces a strict gap.
        n = 1 << (m-1)
        assert (n + m-1)//m == 1 << (m-r-1)
        if parity == 0:
            assert 1 + ((1 << (bits-1))-1)*m < n
        else:
            assert (1 << bits)*m == n


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for s in range(1, 101):
        verify_separation(s)
    print("Linear-size pairs: s=1..100, both ranks, every profile, every unit input.")
    print("s=100: 502 active inputs, 202 outputs, private cost 102, public costs 1 and 101.")
    cases = sum((1 << (s+1))-1 for s in range(1,17))
    print(f"Expanding subcubes: {cases:,} nonzero differences for s=1..16.")
    print("All difference weight classes checked through s=100.")
    for r in range(1,5):
        verify_even_odd(r)
        m = 1 << r
        print(f"Parity lists: m={m}, even cost {m-r}, odd cost {m-r-1}.")
    print("All price checks passed.")


if __name__ == "__main__":
    main()
