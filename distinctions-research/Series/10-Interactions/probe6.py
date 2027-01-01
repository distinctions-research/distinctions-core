"""Finite checks of the five-reader task and probe theorems (Python 3.10+).

Rows of binary matrices and columns of task choices use integer masks.
The grid calculation uses exact rational primal and dual certificates.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, lcm, prod


def check_tasks(p, q):
    """Exhaust every input. Each revelation fiber must be pairwise confusable."""
    n = p + q
    mask, first = (1 << n)-1, (1 << p)-1
    cost = 3*n - min(p, q)
    decoders = [{} for _ in range(5)]
    fibers = defaultdict(list)
    messages = set()
    matrices = ((3,4,2,8,30), (11,4,2,8,30))
    assert sum((x^y).bit_count() for x,y in zip(*matrices)) == 1
    for M in matrices:
        assert len({tuple((r & u).bit_count() % 2 for r in M) for u in range(32)}) == 32
    for inputs in product(range(1 << n), repeat=5):
        a,b,c,z,d = inputs
        t = b ^ c ^ z
        out = (a ^ b ^ (z & (mask ^ first)), c, b, z, d ^ t)
        for j in range(n):
            col = sum(((v >> j) & 1) << i for i,v in enumerate(inputs))
            assert all((r & col).bit_count() % 2 == out[i] >> j & 1
                       for i,r in enumerate(matrices[int(j >= p)]))
        # Zero padding pairs two unequal lists and sends unmatched bits directly.
        msg = (t, b & first, c >> p, (b >> p) ^ (c & first))
        messages.add(msg)
        for D,x,y in zip(decoders, inputs, out):
            assert D.setdefault((msg,x), y) == y
        reveal = (a,d,b >> p if q <= p else c & first)
        fibers[reveal].append((inputs, out))
    assert len(messages) == 1 << cost
    comparisons = 0
    for group in fibers.values():
        assert len(group) == len(messages)
        for (x,u), (y,v) in combinations(group,2):
            assert any(a == b and c != d for a,b,c,d in zip(x,y,u,v))
            comparisons += 1
    return len(fibers) * len(messages), comparisons


def split(c, S):
    # Both orientations of a restricted column have the same canonical form.
    return min(c & S, S ^ (c & S))


def uniform_saving(c, S):
    j = (c & S).bit_count()
    return min(j, S.bit_count()-j)


def profiles(m, k):
    """All column multisets modulo column permutations and complements."""
    full = (1 << m)-1
    columns = range(1 << (m-1))
    tests = sorted(range(1, full+1), key=int.bit_count)
    even = [S for S in tests if S.bit_count() % 2 == 0]
    units = {(c,S): uniform_saving(c,S) for c in columns for S in even}
    restrictions = {(c,S): split(c,S) for c in columns for S in tests}
    signatures = [{} for _ in range(m//2+1)]
    count = 0
    for cols in combinations_with_replacement(columns,k):
        count += 1
        sig = []
        for i in range(m//2+1):
            sig += [sum(units[c,S] for c in cols) for S in even if S.bit_count()==2*i]
            obs = tuple(tuple(sorted(restrictions[c,S] for c in cols))
                        for S in tests if S.bit_count() in (2*i,2*i+1))
            assert signatures[i].setdefault(tuple(sig),obs) == obs
    levels = [len(family) for family in signatures]
    assert count == comb((1 << (m-1))+k-1,k)
    first = 2*levels.index(count)
    assert first == min(2*(m//2), 2+2*((k.bit_length()-1)//2))
    print(f'{m} types and {k} blocks: {count} lists, probe classes at orders 0,2,... {levels}.')


def weighted_difference(s, w):
    # Compute the savings on each parity list, with the first sign fixed.
    sums = [(0,0)]
    for x in w[1:]:
        sums += [(y+x,1-b) for y,b in sums]
    n = sum(w)
    return abs(sum((-1 if b else 1)*min(y,n-y) for y,b in sums))


def parity(s, limit):
    full = (1 << s)-1
    groups = [[c for c in range(0,1 << s,2) if c.bit_count()%2 == j] for j in (0,1)]
    assert len(groups[0]) == len(groups[1]) == 1 << (s-2)
    for i in range(s):
        S = full ^ (1 << i)
        assert Counter(split(c,S) for c in groups[0]) == Counter(split(c,S) for c in groups[1])
    C = comb(s-2,s//2-1)
    assert weighted_difference(s,[1]*s) == C and 2*C >= s
    total = 0
    # Sorting the weights suffices by permutation symmetry.
    for w in combinations_with_replacement(range(limit+1),s):
        gap = weighted_difference(s,w)
        assert gap <= C*min(w)
        assert (s*gap == C*sum(w)) == (min(w)==max(w))
        total += 1
    return total


def table_example():
    left = [int(row,2) for row in ('1000','0100','0010','0001')]
    right = [int(row,2) for row in ('0000','0011','0101','0110')]
    def price(rows,w):
        distances = [sum(a*(x^y).bit_count() for x,a in zip(rows,w)) for y in range(16)]
        return 12*sum(w) - min(distances)
    assert all((a^b).bit_count() == 2 for family in (left,right) for a,b in combinations(family,2))
    assert [price(f,[1]*4) for f in (left,right)] == [44,42]
    for w in product(range(5),repeat=4):
        if not min(w):
            assert price(left,w) == price(right,w)


def folded_grid(m,t):
    """Find matching primal and dual values on the grid using even polynomials."""
    points = sorted({abs(Q(2*j-m,m)) for j in range(m+1)})
    r = t//2
    best = Q(0)
    for S in combinations(points,r+2):
        # Interpolation at the squared nodes gives a signed relation on powers 0..r.
        v = [1/prod(x*x-y*y for y in S if x!=y) for x in S]
        scale = sum(map(abs,v))
        value = sum(x*c for x,c in zip(S,v))/scale
        if abs(value) > best:
            best = abs(value)
            dual = {x:c/scale*(1 if value>0 else -1) for x,c in zip(S,v)}
    assert best > 0
    assert sum(map(abs,dual.values())) == 1
    assert all(sum(c*x**(2*j) for x,c in dual.items()) == 0 for j in range(r+1))
    assert sum(c*x for x,c in dual.items()) == best
    # Interpolate the signed contact values at all but the last node.
    nodes = list(dual)[:-1]
    def P(x):
        return sum((a-(best if dual[a]>0 else -best))*
                   prod((x*x-b*b)/(a*a-b*b) for b in nodes if b!=a) for a in nodes)
    assert max(abs(x-P(x)) for x in points) == best
    return best,dual


def grid_lists(m,t,expected):
    best,dual = folded_grid(m,t)
    assert best == expected
    # Unfold by assigning equal mass to opposite signs, then clear denominators.
    coeff = []
    for j in range(m+1):
        x = abs(Q(2*j-m,m))
        coeff.append(dual.get(x,Q(0)) * (1 if x else 2)/comb(m,j))
    k = lcm(*(c.denominator for c in coeff))
    copies = [int(k*c) for c in coeff]
    assert sum(abs(c)*comb(m,j) for j,c in enumerate(copies)) == 2*k
    if (m,t) == (8,4):
        assert copies == [12,-5,0,3,-4,3,0,-5,12]
    # Each specific r-bit pattern of weight s has exactly this signed count.
    for r in range(t+1):
        for s in range(r+1):
            assert sum(copies[j+s]*comb(m-r,j) for j in range(m-r+1)) == 0
    gap = abs(sum(c*comb(m,j)*min(j,m-j) for j,c in enumerate(copies)))
    assert Q(gap,k*m) == best
    print(f'Grid m={m}, order {t}, exact gap {gap}/({k}x{m}) = {best}.')


def sign(u, S):
    return -1 if (u & S).bit_count() % 2 else 1


def coefficients(m):
    # Fourier coefficient of a saving on r names, for one l-name monomial.
    # The coefficient depends on l, not on the choice of these l names.
    result = {}
    for r in range(2,m+1,2):
        for l in range(0,r+1,2):
            total = sum((-1)**i * comb(l,i)*comb(r-l,j)*min(i+j,r-i-j)
                        for i in range(l+1) for j in range(r-l+1))
            result[r,l] = Q(total, 1 << r)
        assert abs(result[r,r]) == Q(comb(r-2,r//2-1),1 << (r-1))
    return result


def character_basis(P, x):
    # Echelon reduction over the rationals. Row order is graded lexicographic.
    pivots, chosen = {}, {}
    for size in range(x):
        for names in combinations(range(1,x),size):
            S = sum(1 << j for j in names)
            row = [sign(u,S) for u in P]
            v = [Q(t) for t in row]
            for j in range(len(v)):
                if not v[j]:
                    continue
                if j in pivots:
                    v = [a-v[j]*b for a,b in zip(v,pivots[j])]
                else:
                    assert all(S ^ (1 << i) in chosen for i in names)
                    assert 1 << size <= len(P)
                    pivots[j] = [a/v[j] for a in v]
                    chosen[S] = row
                    break
            if len(chosen) == len(P):
                return chosen
    raise AssertionError('Characters do not span the observed patterns.')


def solve_system(rows, rhs):
    A = [[Q(t) for t in row]+[Q(y)] for row,y in zip(rows,rhs)]
    for i in range(len(A)):
        j = next(t for t in range(i,len(A)) if A[t][i])
        A[i],A[j] = A[j],A[i]
        A[i] = [a/A[i][i] for a in A[i]]
        for j,row in enumerate(A):
            if j != i and row[i]:
                A[j] = [a-row[i]*b for a,b in zip(row,A[i])]
    assert all(row[-1].denominator==1 for row in A)
    return [int(row[-1]) for row in A]


def reconstruct(m,k,price_per_instance):
    # The hidden list is accessible only through the price oracle.
    limit = min(2*(m//2), 2+2*((k.bit_length()-1)//2))
    coeff = coefficients(m)
    counts = {0:k}
    for x in range(1,m):
        bit = 1 << x
        P = sorted(counts)
        basis = character_basis(P,x)
        moments = {}
        for S in basis:
            probe = bit | S | (1 if S.bit_count()%2==0 else 0)
            r = probe.bit_count()
            assert not r%2 and 2 <= r <= limit
            reported = (3*k-price_per_instance(probe))*r
            known_part, lower_moments = Q(0), 0
            T = probe
            while T:
                T = (T-1) & probe
                if T.bit_count()%2:
                    continue
                if T & bit:
                    value = moments[T & ~(bit|1)]
                else:
                    value = sum(counts[u]*sign(u,T) for u in P)
                known_part += coeff[r,T.bit_count()]*value
                lower_moments += value
            estimate = (reported-known_part)/coeff[r,r]
            step = 1 << (r-1)
            moments[S] = step*round((estimate+lower_moments)/step)-lower_moments
        imbalance = solve_system(basis.values(), moments.values())
        new = {}
        for u,d in zip(P,imbalance):
            assert abs(d) <= counts[u] and (counts[u]-d)%2==0
            for t,c in ((u,(counts[u]+d)//2),(u|bit,(counts[u]-d)//2)):
                if c:
                    new[t] = c
        assert sum(new.values()) == k
        counts = new
    return counts


def adaptive_tests():
    from random import Random
    rng = Random(5)
    cases = []
    for m,k in [(3,3),(4,3),(4,4)]:
        cases.extend((m,c) for c in combinations_with_replacement(range(0,1 << m,2),k))
    for m in (6,8):
        for b in (0,1):
            cases.append((m,[s for s in range(0,1 << m,2) if s.bit_count()%2==b]))
    for m,k in [(8,7),(10,12),(12,16),(16,20)]:
        for _ in range(4):
            cases.append((m,[rng.randrange(1 << m) & ~1 for _ in range(k)]))
    calls = 0
    for m,C in cases:
        queries = set()
        def noisy_price(S):
            assert S not in queries
            queries.add(S)
            price = 3*len(C) - Q(sum(uniform_saving(c,S) for c in C),S.bit_count())
            return price + rng.choice((-1,1))*Q(249,1000)
        answer = reconstruct(m,len(C),noisy_price)
        assert answer == Counter(C)
        assert len(queries) <= len(C)*(m-1)
        calls += len(queries)
    print(f'Adaptive inversion: {len(cases)} lists, {calls} probe answers perturbed by ±0.249 bit per instance.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    checks = [check_tasks(p,n-p) for n in (1,2) for p in range(n+1)]
    print(f'Five-reader task: {sum(a for a,b in checks)} inputs, {sum(b for a,b in checks)} pair conflicts.')
    table_example()
    for m,k in [(3,3),(4,3),(4,4),(5,4),(6,3)]:
        profiles(m,k)
    counts = [parity(s,b) for s,b in ((2,25),(4,10),(6,7),(8,5),(10,3),(12,2))]
    print(f'Balanced comparison: {sum(counts)} unordered weight vectors through 12 types.')
    for m,t,gap in [(4,2,Q(1,8)),(4,3,Q(1,8)),(6,4,Q(1,16)),(8,4,Q(1,15)),(10,6,Q(11,250)),(12,6,Q(835,18954))]:
        grid_lists(m,t,gap)
    adaptive_tests()
