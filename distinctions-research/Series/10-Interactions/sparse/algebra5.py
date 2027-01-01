"""A Fano-plane construction for binary operator identities.

Run 'python3 algebra5.py' with path5.py, last_bit.py and cycle4.py alongside.
The generic front end takes free operator names, a straight-line program
of sums and compositions, and a list of operators required to vanish.
For each batch length the test uses binary row masks, not sampled inputs.
"""
from collections import Counter
from itertools import permutations

ROOTS = ('X', 'Y', 'Z')
FANO = ('X', 'Y', 'Z', 'U', 'V', 'W', 'R')
LINES = ('XYU', 'XZV', 'YZW', 'UVW', 'XWR', 'YVR', 'ZUR')
PAIR = {frozenset(line[:2]): line[2] for line in LINES[:3]}


def signal(H, E, F):
    """The identity operator needs no new signal."""
    if H == 'I':
        return PAIR[frozenset((E, F))]
    return f'A({H},{E},{F})'


def dependencies(free, gates, zeros):
    """Return the ordered signal names, functional dependencies and roots.

    A gate (L, '+', H, K) means L = H + K.
    A gate (L, '*', H, K) means L = H after K.
    'I' is reserved for the identity. Every gate introduces a fresh name.
    """
    symbols = list(free)
    known = set(symbols) | {'I'}
    if len(known) != len(symbols) + 1:
        raise ValueError('Duplicate free name or use of reserved I')
    for L, operation, H, K in gates:
        if operation not in ('+', '*') or L in known or not {H, K} <= known:
            raise ValueError((L, operation, H, K))
        known.add(L)
        symbols.append(L)
    if not set(zeros) <= known:
        raise ValueError('Unknown operator in a zero constraint')

    names = list(FANO)
    fds = []
    seen = set()

    def require(target, *given):
        # A functional dependency depends on the set, not the order of inputs.
        key = (target, frozenset(given))
        if key not in seen:
            seen.add(key)
            fds.append((target, list(given)))

    for line in LINES:
        for point in line:
            require(point, *[u for u in line if u != point])
    for H in symbols:
        for E, F in permutations(ROOTS, 2):
            x = signal(H, E, F)
            names.append(x)
            require(x, E, F)
            require(E, x, F)
        for E, F, L in permutations(ROOTS):
            require(signal('I', E, L), signal(H, E, F), signal(H, L, F))
            require(signal(H, E, F), signal(H, E, L), signal('I', F, L))

    for L, operation, H, K in gates:
        T = f'T({L})'
        names.append(T)
        # The second coefficient of T is K for addition, L for composition.
        other = K if operation == '+' else L
        require(T, signal(H, 'X', 'Y'), 'Z')
        require(T, signal(other, 'X', 'Z'), 'Y')
        require('X', T, 'Y', 'Z')
        if operation == '+':
            require(T, signal(L, 'X', 'Y'), 'W')
        else:
            require(T, 'X', signal(K, 'Y', 'Z'))
    for H in zeros:
        require(signal(H, 'X', 'Y'), 'X')

    assert len(set(names)) == len(names)
    assert all(t in names and set(inside) <= set(names) and t not in inside
               for t, inside in fds)
    return names, fds, list(ROOTS)


def program():
    """The aligned system from The Last Bit, §16, including five inverse tests."""
    free = 'A B T C D U R1 R2 R3 S1 S2 S3'.split()
    gates = []
    zeros = []
    for H, K in [('D', 'A'), ('U', 'T'), ('S1', 'R1'), ('S2', 'R2'), ('S3', 'R3')]:
        product_name = H + K
        residual = product_name + '_plus_I'
        gates.extend([(product_name, '*', H, K), (residual, '+', product_name, 'I')])
        zeros.append(residual)
    gates.extend([
        ('A2', '*', 'A', 'A'),
        ('B2', '*', 'B', 'B'),
        ('B3', '*', 'B', 'B2'),
        ('E1', '+', 'A2', 'B3'),
        ('E1R1', '*', 'E1', 'R1'),
        ('TA', '*', 'T', 'A'),
        ('BT', '*', 'B', 'T'),
        ('E2', '+', 'TA', 'BT'),
        ('E2R2', '*', 'E2', 'R2'),
        ('AB', '*', 'A', 'B'),
        ('BA', '*', 'B', 'A'),
        ('sum', '+', 'AB', 'BA'),
        ('Csum', '*', 'C', 'sum'),
        ('E3', '+', 'Csum', 'I'),
        ('E3R3', '*', 'E3', 'R3'),
    ])
    zeros.extend(['E1R1', 'E2R2', 'E3R3'])
    return free, gates, zeros


def compile_program(free, gates, zeros):
    """Return the matrix as row masks and the integer N supplied by path5."""
    from path5 import compile_fds
    return compile_fds(*dependencies(free, gates, zeros))


def task():
    return compile_program(*program())


def canonical(n):
    """Linear forms of all signals on the 3n bits of X, Y, Z (before restriction)."""
    from last_bit import add, identity, mul, witness

    free, gates, zeros = program()
    operators = witness(n)
    assert set(operators) == set(free)
    operators['I'] = identity(n)
    for L, operation, H, K in gates:
        fn = add if operation == '+' else mul
        operators[L] = fn(operators[H], operators[K])
    # These tests are about the actual aligned compositions, not just their ranks.
    assert {v for L in zeros for v in operators[L]} <= {0, 1}
    assert any(any(operators[L]) for L in zeros)
    X, Y, Z = [tuple(1 << (k*n+j) for j in range(n)) for k in range(3)]
    values = dict(X=X, Y=Y, Z=Z, U=add(X, Y), V=add(X, Z), W=add(Y, Z), R=add(X, Y, Z))
    for H, matrix in operators.items():
        for E, F in permutations(ROOTS, 2):
            value = add(values[E], mul(matrix, values[F]))
            name = signal(H, E, F)
            if H == 'I':
                assert values[name] == value
            else:
                values[name] = value
    for L, operation, H, K in gates:
        second = K if operation == '+' else L
        values[f'T({L})'] = add(X, mul(operators[H], Y), mul(operators[second], Z))
    return values


def verify(n):
    from last_bit import rank
    free, gates, zeros = program()
    names, fds, roots = dependencies(free, gates, zeros)
    values = canonical(n)
    assert set(names) == set(values)
    mask = ~(1 << n)  # Zero the coefficient of Y's first bit in every form.
    assert rank([bit & mask for k in roots for bit in values[k]]) == 3*n-1
    allowed_failures = {(signal(H, 'X', 'Y'), ('X',)) for H in zeros[-3:]}
    defects = 0
    for target, given in fds:
        known = [bit for source in given for bit in values[source]]
        together = known + list(values[target])
        gap = rank(together) - rank(known)
        if gap:
            assert gap == 1 and (target, tuple(given)) in allowed_failures
            defects += 1
        assert rank([bit & mask for bit in together]) == rank([bit & mask for bit in known]), (
            n, target, given)
    assert 1 <= defects <= 3
    return len(fds), defects


def main():
    if not __debug__:
        raise SystemExit('Run without -O.')
    free, gates, zeros = program()
    signals, fds, roots = dependencies(free, gates, zeros)
    assert (len(free), len(gates), len(zeros)) == (12, 25, 8)
    assert (len(signals), len(fds), len(roots)) == (254, 906, 3)
    arities = Counter(len(inputs) for _, inputs in fds)
    assert arities == {1: 8, 2: 873, 3: 25}
    known = set(roots)
    while True:
        following = known | {name for name, inside in fds if set(inside) <= known}
        if following == known:
            break
        known = following
    assert known == set(signals)
    print(f'{len(free)} free operators, {len(gates)} intermediate operators, '
          f'{len(zeros)} zero checks, {len(signals)} signals, {len(fds)} dependencies.')
    counts = [verify(n) for n in range(1, 11)]
    print('Dimensions 1–10:', sum(v for v,_ in counts), 'functional dependencies verified '
          'at rank 3n−1 with the first bit of Y fixed.')
    print('Unrestricted rank-one failures by dimension:', [v for _,v in counts])
    rows, N = task()
    assert isinstance(rows, tuple) and (len(rows), N) == (9111, 5467)
    columns = [0]*len(rows)
    for i, row in enumerate(rows):
        assert row >> i == 1 and row.bit_count() <= 3
        while row:
            low = row & -row
            columns[low.bit_length()-1] += 1
            row ^= low
    assert min(columns) >= 1 and max(columns) == 3
    print(f'{sum(len(t) for _, t in fds)} input occurrences, '
          f'{len(rows)} rows, N={N}. Unit triangular, row and column weights at most three.')


if __name__ == '__main__':
    main()
