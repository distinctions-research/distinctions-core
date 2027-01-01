"""Compile functional dependencies to sparse unit triangular binary tasks.

Use compile_fds(signals, fds, roots). Each dependency is (target, inputs).
The returned matrix is a tuple of integer row masks, least significant bit
first. N counts noncheck coordinates minus the number of designated roots.

For the counting bound the roots must generate every signal by repeated
application of the dependencies. The compiler itself also accepts systems
where this additional property does not hold.
"""
from collections import Counter


def _layout(signals, fds, roots):
    """Keep the construction data for the finite protocol checks below."""
    signals, roots = tuple(signals), tuple(roots)
    fds = [(target, tuple(inputs)) for target, inputs in fds]
    if len(set(signals)) != len(signals) or len(set(roots)) != len(roots):
        raise ValueError("Signal names and root names must each be distinct.")
    instances = {signal: [] for signal in signals}
    if not set(roots) <= set(signals):
        raise ValueError("Every root must be a signal.")
    for occ, (target, inputs) in enumerate(fds):
        if target not in instances or not inputs or not set(inputs) <= set(signals):
            raise ValueError("Each dependency needs a known target and nonempty known inputs.")
        instances[target].append(occ)
    if not all(instances.values()):
        raise ValueError("Every signal must be a target at least once.")

    # Occurrence j has input ports 2*j (definition) and 2*j+1 (link).
    # Its outgoing uses will be placed on the path connecting these ports.
    f = len(fds)
    paths = [[2*j] for j in range(f)]
    ends = [2*j+1 for j in range(f)]
    rows = [1 << j for j in range(2*f)]
    # Reserve partial sums before allocating any owner of an accumulator
    # step. The zero starting sum has no raw coordinate.
    sums = []
    for j, (_, inputs) in enumerate(fds):
        partial = []
        for _ in inputs[:-1]:
            partial.append(len(rows))
            rows.append(1 << len(rows))
        sums.append(partial + [2*j])

    gates = {}

    def add_gate(source, left, right, key):
        """An interior reader requests the sum of two consecutive states."""
        wire = len(rows)
        request = 1 << right
        if left is not None:
            request ^= 1 << left
        rows.append((1 << wire) ^ request)
        paths[source].append(wire)
        gates[wire] = key

    # Each definition reads from the first occurrence of its named inputs.
    for j, (_, inputs) in enumerate(fds):
        left = None
        for t, name in enumerate(inputs):
            right = sums[j][t]
            add_gate(instances[name][0], left, right, (j, t))
            left = right

    # Follow each occurrence by the next one cyclically. Keeping the
    # one-occurrence case gives a uniform size formula.
    for cycle in instances.values():
        for prev, dest in zip(cycle, cycle[1:] + cycle[:1]):
            add_gate(prev, None, ends[dest], None)

    core = len(rows)
    for path, end in zip(paths, ends):
        path.append(end)
        for x, y in zip(path, path[1:]):
            rows.append((1 << len(rows)) | (1 << x) | (1 << y))

    arity = sum(len(inputs) for _, inputs in fds)
    assert core == 2*arity + 2*f and len(rows) == 3*arity + 4*f
    root_ports = {name: 2*instances[name][0] for name in roots}
    return tuple(rows), core, root_ports, paths, sums, gates


def compile_fds(signals, fds, roots):
    """Return (tuple of binary row masks, noncheck count minus root count)."""
    rows, core, ports, *_ = _layout(signals, fds, roots)
    return rows, core-len(ports)


def _check_shape(rows):
    degrees = [0]*len(rows)
    for j, row in enumerate(rows):
        assert row >> j == 1 and row.bit_count() <= 3
        while row:
            bit = row & -row
            degrees[bit.bit_length()-1] += 1
            row ^= bit
    assert all(1 <= t <= 3 for t in degrees)


def _rank(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return len(basis)


def _test_counting():
    """At length one all local tables are affine, including constants.

    Thus optimizing fixed-message success amounts to trying all diagonal
    linear parts. A constant offset cannot give more solutions.
    """
    names = ["x", "y"]
    deps = [("y", ["x"]), ("x", ["y"])]
    rows, N = compile_fds(names, deps, ["x"])
    _check_shape(rows)
    d = len(rows)
    assert d == 14 and N == 7
    minimum = min(_rank(row ^ (diagonal & (1 << i)) for i, row in enumerate(rows))
                  for diagonal in range(1 << d))
    assert minimum == N
    # Declaring both names free gives the same matrix but an unattainable
    # count since the two words must be recoverable from one another.
    same, smaller = compile_fds(names, deps, names)
    assert same == rows and minimum == smaller+1

    # At equality all noncheck coordinates have the same intended value x.
    # Test every raw input and count the preimages of every deviation message.
    _, core, ports, _, _, gates = _layout(names, deps, ["x"])
    messages = Counter()
    for raw in range(1 << d):
        x = raw >> ports["x"] & 1
        delta = (raw ^ (-x)) & ((1 << core)-1)
        assert not (delta >> ports["x"] & 1)
        messages[delta] += 1
        for i, row in enumerate(rows):
            own = raw >> i & 1
            restored = own ^ (delta >> i & 1)
            prediction = 0 if i in gates else restored
            prediction ^= (delta & row).bit_count() & 1
            assert prediction == (raw & row).bit_count() & 1
    assert len(messages) == 1 << N and set(messages.values()) == {1 << (d-N)}
    print(f"Counting: {1 << d} diagonals and {1 << d} inputs, N={N}, "
          f"{len(messages)} equal-sized message classes")


def _test_mixing():
    """Use a genuine two-bit word transformation and repeated definitions."""
    names = ["x", "y", "z"]
    deps = [("z", ["x", "y"]), ("z", ["y", "x"]),
            ("x", ["z", "y"]), ("y", ["z", "x"])]
    roots = ["x", "y"]
    rows, N = compile_fds(names, deps, roots)
    matrix, core, ports, paths, sums, gates = _layout(names, deps, roots)
    assert rows == matrix and N == core-2
    _check_shape(rows)
    d = len(rows)

    def swap(word):
        return ((word & 1) << 1) | (word >> 1)

    # z = x + swap(y), so the fourth definition uses swap(z) + swap(x).
    def action(key, word):
        if key is None:
            return word
        j, t = key
        return swap(word) if j == 3 or deps[j][1][t] == "y" else word

    def apply(row, raw):
        total = 0
        while row:
            bit = row & -row
            total ^= raw[bit.bit_length()-1]
            row ^= bit
        return total

    # Linearity permits checking all unit inputs instead of the entire cube.
    for basis_bit in range(2*d):
        raw = [0]*d
        raw[basis_bit//2] = 1 << (basis_bit % 2)
        ideal = raw.copy()
        values = {name: raw[p] for name, p in ports.items()}
        values["z"] = values["x"] ^ swap(values["y"])
        for j, (target, inputs) in enumerate(deps):
            for pos in paths[j]:
                ideal[pos] = values[target]
            total = 0
            for t, name in enumerate(inputs):
                total ^= action((j, t), values[name])
                if t+1 < len(inputs):
                    ideal[sums[j][t]] = total
            assert total == values[target]
        delta = [a ^ b for a, b in zip(raw, ideal)]
        assert not any(delta[core:]) and not any(delta[p] for p in ports.values())
        for i, row in enumerate(rows):
            own = raw[i] ^ delta[i]
            prediction = own ^ (action(gates[i], own) if i in gates else 0)
            assert prediction ^ apply(row, delta) == apply(row, raw)
    print(f"Mixing: d={d}, N={N}, {2*d} basis inputs, all row and column weights at most 3")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    _test_counting()
    _test_mixing()
