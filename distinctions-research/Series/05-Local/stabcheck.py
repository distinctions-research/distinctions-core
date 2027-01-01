"""Finite checks for §§10–14.3. Python 3.10+, standard library.

Small cubes use exhaustive integer counts. Large parameters in §14.3 use
scalar bounds, not full truth tables. The checks do not replace the proofs.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, exp, factorial


def walsh(values):
    """Unnormalized Walsh transform on a truth table indexed by input masks."""
    a = list(values)
    step = 1
    while step < len(a):
        for base in range(0, len(a), 2*step):
            for j in range(base, base+step):
                a[j], a[j+step] = a[j]+a[j+step], a[j]-a[j+step]
        step *= 2
    assert sum(x*x for x in a) == len(a)**2
    return a


def influences(f):
    return [sum(v != f[x ^ (1 << i)] for x, v in enumerate(f))
            for i in range(len(f).bit_length()-1)]


def optimal_mistakes(f, keep):
    totals = [0]*len(f)
    for x, value in enumerate(f):
        totals[x & keep] += value
    return (len(f) - sum(map(abs, totals)))//2


def all_pairs():
    """Every ordered pair on three inputs. Count masses in units of 1/N²."""
    N = 8
    faces = [[x for x in range(N) if x & fixed == values]
             for fixed in range(N) for values in range(N) if values & ~fixed == 0]
    tables = []
    for mask in range(1 << N):
        f = [1 - 2*((mask >> x) & 1) for x in range(N)]
        a = [v*v for v in walsh(f)]
        inf = influences(f)
        assert [sum(a[s] for s in range(N) if s & (1 << i))
                for i in range(3)] == [N*c for c in inf]
        err = [N*optimal_mistakes(f, keep) for keep in range(N)]
        loss = [sum(a[s] for s in range(N) if s & ~keep) for keep in range(N)]
        assert all(2*e <= w <= 4*e for e, w in zip(err, loss))
        for k in (2, 3):
            keep = 0
            for i in range(3):
                low = sum(v for s, v in enumerate(a) if s & (1 << i) and s.bit_count() <= k)
                if (low << (9*k)) > N*N:
                    keep |= 1 << i
                else:
                    assert low*(1 << k) <= inf[i]*N
            assert 2*err[keep] <= N*sum(inf)*(F(1, k+1)+F(1, 1 << k))
        # Number of plus outcomes per face, including constant and full faces.
        counts = [sum(f[x] == 1 for x in face) for face in faces]
        tables.append((err, loss, inf, counts))
    # For independent calls to the two edge oracles, verify the race bound.
    for a, b in product(range(N+1), repeat=2):
        stop = (a+b)*N-a*b
        if stop:
            assert a*N <= stop
            assert 2*N*a*b >= min(a,b)*stop
    exact = 0
    for i, (e, w, a, u) in enumerate(tables):
        for j, (g, v, b, z) in enumerate(tables):
            # A pair of retained spectral families has disjoint unions.
            # Enumerating input allocations computes the minimum deleted mass.
            best = min(x+y for x, y in zip(e, reversed(g)))
            cut = min(x+y for x, y in zip(w, reversed(v)))
            share = sum(min(x, y) for x, y in zip(a,b))
            assert 2*best <= cut <= 4*best and 2*best <= N*share
            # Convention plus iff the corresponding bit of the mask is zero.
            both = tables[i | j][3]
            independent = all(len(face)*c == x*y
                              for face, c, x, y in zip(faces, both, u, z))
            assert independent == (share == 0) == (best == 0)
            exact += independent
    print(f"Three inputs: {len(tables)**2:,} ordered pairs, {exact:,} independent on every face.")


def constants():
    """Exact finite arithmetic for the constants in §§11–13."""
    for k in range(2, 129):
        L, M = 32*k, 64*k
        assert 3**(2*(k-1)) <= 2**(6*k)
        for r in (L, M):
            assert (4*r)**r <= (16**r)*factorial(r)
        assert (1 << (323*k-66*k-8*L)) - 1 >= F(2*(2*L+2), 1 << (12*(L+1)-323*k))
        assert (2*L+1) <= (1 << (7*k))
        assert (F(4, 1 << (600*k-4*M-330*k))
                + F(2, 1 << (10*(M+1)-4*M-330*k))) < 1
    print("Two interpolation bounds: k=2..128, exact arithmetic.")


def blocks(h, n):
    """Exhaust every input allocation and every fair face for two parities."""
    m = 1 << h
    N = m**n
    def sign(x, goal):
        return (-1)**sum(((x >> (h*j)) & (m-1)) == goal for j in range(n))
    for target in (0, m-1):
        f = [sign(x, target) for x in range(N)]
        assert influences(f) == [2*N//m]*(n*h)
        for mask in range(N):
            r = sum(((mask >> (h*j)) & (m-1)) != m-1 for j in range(n))
            assert N-2*optimal_mistakes(f, mask) == (m-2)**r * m**(n-r)
    # For one block, store the sums of the first sign, second sign and
    # their product, followed by the number of completions on that face.
    faces = []
    for face in product((0,1,None), repeat=h):
        size = 1 << face.count(None)
        p, q = int(1 not in face), int(0 not in face)
        faces.append((size-2*p, size-2*q, size-2*(p+q), size))
    maximum = F(0)
    for fs in product(faces, repeat=n):
        a = b = c = d = 1
        for x, y, z, w in fs:
            a, b, c, d = a*x, b*y, c*z, d*w
        maximum = max(maximum, F(abs(c*d - a*b), 2*d*d))
    assert F(2,m*m) <= maximum <= F(2*n,m*m)
    print(f"Parity h={h}, n={n}: {N} allocations, {len(faces)**n} faces, max TV={maximum}.")


def oracles():
    """Check both lower-bound gadgets, including p=1 and h=0."""
    for h in range(4):
        gate = (1 << h)-1
        for r in range(3):
            m = 1 << r
            N = 1 << (m+h+r)
            private = 1 << (h+r)
            # Low positions are gate, then address, then data positions.
            f = [1-2*((x >> (h+r+((x >> h) & (m-1)))) & 1)
                 if x & gate == gate else 1 for x in range(N)]
            w = [c*c for c in walsh(f)]
            assert sum(w[private:]) == N*N >> h
            for s in range(private, N):
                expected = (N//private)**2 if (s >> (h+r)).bit_count() == 1 else 0
                assert w[s] == expected
            assert all(2*optimal_mistakes(f, private-1 + private*mask)*private
                       == N*(m-mask.bit_count()) for mask in range(1 << m))
            # The replacement wire is the first bit of the first parity.
            N = 1 << (2*m+h)
            original = ((1 << m)-1) << (m+h)
            changed = original ^ (1 << (m+h)) ^ (1 << h)
            def parity(mask):
                return [(-1)**((x & mask).bit_count()) if x & gate == gate else 1
                        for x in range(N)]
            base, alt = map(influences, (parity(original), parity(changed)))
            assert [i for i, (a,b) in enumerate(zip(base,alt)) if a != b] == [h,m+h]
            assert base[m+h] == alt[h] == N >> h
    print("Oracle gadgets: h=0..3, m=1,2,4, all Fourier weights and gate sensitivities.")


def dispatch():
    """Address intervals, active fraction, and scalar bounds for J=8."""
    for s in (6, 8):
        count = 0
        for x, y in product(range(1 << s), repeat=2):
            difference = x ^ y
            if difference.bit_count() <= 1:
                count += 1
                continue
            # The four corners made by changing just two differing bits
            # are a subinterval. Both constant answers occur on it.
            i = difference & -difference
            j = (difference ^ i) & -(difference ^ i)
            assert {1,2} <= {z.bit_count() % 3 for z in (x,x^i,x^j,x^i^j)}
        assert count == (1 << s)*(1+s)
    J = 8
    c = 1-exp(-2)
    error = (1-exp(-J*c/8))/2
    assert error > .25
    for h in range(3,129):
        m, s = 1 << h, 2*h
        active = sum(comb(s, j) for j in range(0,s+1,3))
        assert 4*active >= (1 << s)
        tv = F(2*J*m,m*m)
        bad = F(J*(1+s),1 << s)
        assert tv == F(J,1 << (h-1))
        assert bad <= F(J*(1+s+comb(s,2)),1 << s)
        assert J*(s+F(active,1 << s)*m*h*F(2,m)) <= J*(s+2*h)
        if h <= 14:
            for r in range(m+1):
                assert (1-2/m)**r <= exp(-2*r/m)+1e-14 <= 1-c*r/m+2e-14
        if h in (8,16,32,64):
            print(f"J={J}, h={h}: TV <= {tv}, bad <= {bad}, I <= {J*(s+2*h)}.")
    print(f"Address intervals: s=6,8. Scalar checks: h=3..128. Error bound ≈ {error:.8f}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    all_pairs()
    constants()
    for h, n in ((2,2),(3,2),(4,2),(3,3)):
        blocks(h,n)
    oracles()
    dispatch()
    print("All stability checks passed.")
