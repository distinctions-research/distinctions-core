"""Independent exact finite checks for the resident reader. Run with Python 3."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Checks require Python assertions. Omit -O.")


def involutions(n):
    """Label the minus and plus ports of site i by 2i and 2i+1."""
    gate = list(range(2*n))

    def visit(free):
        if not free:
            yield tuple(gate)
            return
        i, *rest = free
        yield from visit(rest)  # fixed port
        for j in rest:
            gate[i], gate[j] = j, i
            yield from visit([k for k in rest if k != j])
            gate[i], gate[j] = i, j

    yield from visit(gate)


def connected(gate):
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for b in (0, 1):
            j = gate[2*i+b] // 2
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen) == len(gate)//2


def stationary(gate, p):
    """Solve (T^t-I)x=0, replacing the last row by normalization."""
    n = len(gate)//2
    rows = [[F(-int(i == j)) for j in range(n)] + [F(0)] for i in range(n)]
    for k, dest in enumerate(gate):
        rows[dest//2][k//2] += p if k % 2 else 1-p
    rows[-1] = [F(1)] * (n+1)
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [a-rows[i][j]*b for a, b in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def current(gate, p, weights):
    """Check stationarity and return incoming minus outgoing plus mass."""
    assert min(weights) > 0 and sum(weights) == 1
    pushed = [F(0)] * len(weights)
    out = F(0)
    for k, dest in enumerate(gate):
        mass = weights[k//2] * (p if k % 2 else 1-p)
        pushed[dest//2] += mass
        if dest % 2:
            out += mass
    assert pushed == weights
    return p-out


def distance(x, y):
    return sum(abs(a-b) for a, b in zip(x, y))/2


def small(r):
    p = F(r, r+1)
    counts, minima, both = [], [], []
    for n in range(1, 5):
        errors = []
        for gate in involutions(n):
            if not connected(gate):
                continue
            x, y = stationary(gate, p), stationary(gate, 1-p)
            j = current(gate, p, x)
            assert current(gate, 1-p, y) == -j
            d = distance(x, y)
            assert j >= 0 and d+j/(2*p-1) <= 1
            errors.append((1-d)/2)
            if j and d:
                both.append(n)
        counts.append(len(errors))
        minima.append(min(errors))
        assert minima[-1] == F(r**(n//2)+r**((n+1)//2)-2, 2*(r**n-1))
    assert min(both) == 3
    print(f"{r}:1 connected gates {counts}, minimum errors",
          ", ".join(map(str, minima)), "first positive D and J at 3 states")


def ladder(i, word):
    out = []
    for b in word:
        dest = min(7, max(0, i+2*b-1))
        out.append(b+i-dest)
        i = dest
    return i, tuple(reversed(out))


def paths():
    checked = 0
    for length in range(9):
        for word in product((0, 1), repeat=length):
            for i in range(8):
                j, back = ladder(i, word)
                assert ladder(j, back) == (i, word)
                assert sum(word)-sum(back) == j-i
                for a, b in [(9, 1), (1, 9)]:
                    def weight(level, bits):
                        return a**level*b**(7-level)*a**sum(bits)*b**(length-sum(bits))
                    assert weight(i, word) == weight(j, back)
                checked += 1
    print(checked, "ladder paths through length 8")


def deadline():
    target = F(154472, 10**9)
    errors = {25: [], 26: []}
    for sign in (0, 1):
        for start in range(8):
            mass = [int(i == start) for i in range(8)]
            for t in range(1, 27):
                nxt = [0]*8
                for i, count in enumerate(mass):
                    for b in (0, 1):
                        j = ladder(i, [b])[0]
                        nxt[j] += count * (9 if b == sign else 1)
                mass = nxt
                assert sum(mass) == 10**t
                if t in errors:
                    bad = sum(m for i, m in enumerate(mass) if (i >= 4) != sign)
                    errors[t].append(F(bad, 10**t))
    assert max(errors[25]) >= target > max(errors[26])
    for t, vals in errors.items():
        assert vals[:8] == vals[8:][::-1]
        print(f"Worst error after {t} offers {float(max(vals)):.14g}")


def blocks(k):
    m = 6*2**k
    p, q = F(2, 3), F(1, 3)
    beta = q/p
    x = (1+beta)*(1-beta**k)/(beta**k-beta**m)
    z = m-k+2*x*(1-beta**m)/(1-beta)
    pos = [(1+x*beta**i)/z for i in reversed(range(m))]
    neg = [(-1+(1+beta+x)*beta**i)/z for i in range(k)]
    direct, flipped = pos+neg, pos[::-1]+neg[::-1]
    gate = [None]*(m+k)*2
    c = (p-q)/z
    for i in range(m+k):
        j = (i+1) % (m+k)
        u, v = 2*i+int(i < m), 2*j+int(j >= m)
        gate[u], gate[v] = v, u
        a, b = (p if u % 2 else q), (p if v % 2 else q)
        assert a*direct[i]-b*direct[j] == c
        assert (1-a)*flipped[i]-(1-b)*flipped[j] == -c
    j = current(gate, p, direct)
    assert current(gate, q, flipped) == -j and j == (m-k)*c
    d = distance(direct, flipped)
    share = j/(p-q)
    assert d+share <= 1
    print(f"m={m:4} k={k} D={float(d):.8f} J/(p-q)={float(share):.8f} "
          f"slack={float(1-d-share):.8f}")


if __name__ == "__main__":
    small(9)
    small(2)
    paths()
    deadline()
    for k in (2, 4, 6, 8):
        blocks(k)
    print("PASS")
