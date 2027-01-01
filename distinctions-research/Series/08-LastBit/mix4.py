"""Integer checks for the near-endpoint results. Python 3.10+, standard library.

A binary row or word is an integer. Index zero names its low bit.
The exact affine search is reduced by simultaneous permutation of positions.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, prod


def polynomial(n,base=(1,0,0,3,7,4,0,1,0)):
    coeff = [1]
    for _ in range(n//2):
        acc = [0]*(len(coeff)+len(base)-1)
        for i,x in enumerate(coeff):
            for j,y in enumerate(base):
                acc[i+j] += x*y
        coeff = acc
    return coeff


def dual(n,tables):
    # Gaussian elimination on all 4n linear output rows. Each free relation
    # contributes one generator of the space of masks of zero row sum.
    pivots = {}
    free = []
    for i in range(4):
        for j in range(n):
            v = tables[i][j] << (i*n)
            for k in ((1,2,3),(0,2),(0,3),(0,1))[i]:
                v |= 1 << (k*n+j)
            w = 1 << (i*n+j)
            while v:
                k = v.bit_length()
                if k not in pivots:
                    pivots[k] = v,w
                    break
                a,b = pivots[k]
                v ^= a
                w ^= b
            else:
                free.append(w)
    return free


def enumerator(gens,n):
    weights = [0]*(4*n+1)
    v = 0
    weights[0] = 1
    for j in range(1,1 << len(gens)):
        v ^= gens[(j & -j).bit_length()-1]
        weights[v.bit_count()] += 1
    return weights


def check_pair():
    counts = Counter()
    H = (0,3,1,2)
    assert all((H[H[x]] ^ H[x]) == x for x in range(4))
    for a,b,c,d in product(range(4),repeat=4):
        u = b ^ c ^ d ^ H[a]
        v = a ^ c ^ H[b]
        w = a ^ d ^ H[c]
        r = a ^ b ^ H[d]
        assert w == u ^ H[H[v]] and r == H[u ^ v]
        counts[u,v,w,r] += 1
    assert len(counts)==16 and set(counts.values())=={16}
    physical = [0]*9
    for words in counts:
        physical[sum(x.bit_count() for x in words)] += 1
    assert physical == enumerator(dual(2,[[3,1]]*4),2) == polynomial(2)
    print("Pair: all 256 inputs, physical and dual enumerators agree.")


def check_cubic_rows():
    # Each row is a two-bit sign function up to a global sign.
    # Use absolute values to upper-bound all choices of omitted signs.
    rows = []
    for mask in range(8):
        row = tuple(abs(sum((-1)**(((x & i).bit_count() + (mask >> x & 1))%2)
                            for x in range(4))) for i in range(4))
        assert sum(z*z for z in row) == 16
        rows.append(row)
    assert len(rows)==8
    # Reader 1 can be optimized row by row. Its relevant frequencies are
    # 0 and 3. A character can choose either, a nonlinear row splits equally.
    assert all(z[0]+z[3]<=4 for z in rows)
    patterns = 0
    for F in product(rows,repeat=6):
        bound = 0
        for a in range(2):
            values = []
            for b in range(2):
                t = (1 << a) ^ (1 << b)
                values.append(sum(F[2*i+a][t]*F[2*((i-1)%3)+b][1 << a]
                                  for i in range(3)))
            bound += max(values)
        assert bound <= 3*16
        if bound==3*16:
            patterns += 1
            assert all(max(row)==4 for row in F)
    print(f"Cubic bound: 262,144 row tuples up to signs. {patterns} maximize the absolute bound.")


def cycle(n):
    F = [[0]*n for _ in range(4)]
    tails = {1}
    for j in range(n):
        k = (j+1) % n
        F[0][j] = (1 << j) ^ (1 << k)
        for i in tails:
            F[i][j] = F[0][j]
            F[1+(i+1)%3][k] = 1 << j
        tails = {1,2,3}-{1+(i+1)%3 for i in tails}
    assert tails=={1} and all(all(row) for row in F)
    return F


def check_cycles():
    for n in range(6,121,6):
        generators = dual(n,cycle(n))
        assert len(generators)==3*n//2
        if n<=12:
            assert enumerator(generators,n)==polynomial(n,(1,0,0,3,1,0,2,1,0))
    print("Cycles: ranks for multiples of 6 through 120, full dual enumerators at 6 and 12.")


def all_quadratic(n):
    # Extend H on an invariant subspace by the least missing vector x and
    # its image y. Necessarily y lies outside the span of that subspace and x.
    # Conversely every such extension with Hy=x+y is valid and unique.
    def extend(H):
        if len(H)==1 << n:
            yield tuple(H[1 << j] for j in range(n))
            return
        x = next(j for j in range(1 << n) if j not in H)
        for y in range(1 << n):
            if y in H or x ^ y in H:
                continue
            nxt = H.copy()
            for v,w in H.items():
                nxt[v ^ x] = w ^ y
                nxt[v ^ y] = w ^ x ^ y
                nxt[v ^ x ^ y] = w ^ x
            yield from extend(nxt)
    yield from extend({0:0})


def tabulate(basis):
    H = [0]
    for v in basis:
        H.extend([x ^ v for x in H])
    return H


def check_affine(n):
    # Simultaneously permuting input and output positions preserves weight.
    perms = [(perm,tabulate([1 << j for j in perm]))
             for perm in permutations(range(n))]
    expected = polynomial(n)
    seen = set()
    found = classes = winners = 0
    distinct = set()
    for basis in all_quadratic(n):
        found += 1
        if basis in seen:
            continue
        H = tabulate(basis)
        assert all(H[H[x]] == x ^ H[x] for x in range(1 << n))
        classes += 1
        orbit = set()
        for perm,table in perms:
            relabeled = [0]*n
            for i,v in enumerate(basis):
                relabeled[perm[i]] = table[v]
            orbit.add(tuple(relabeled))
        seen.update(orbit)
        # With u,v free, the other two errors are u+H²v and H(u+v).
        physical = [0]*(4*n+1)
        for u,v in product(range(1 << n),repeat=2):
            a,b = u ^ H[H[v]], H[u ^ v]
            physical[sum(x.bit_count() for x in (u,v,a,b))] += 1
        # H acts on column words. Convert its columns to local table rows.
        rows = [sum(((b >> i)&1) << j for j,b in enumerate(basis)) for i in range(n)]
        # The dual system has local matrix I + H transpose.
        dual_rows = [b ^ (1 << j) for j,b in enumerate(basis)]
        assert len(dual(n,[rows]*4))==2*n
        assert enumerator(dual(n,[dual_rows]*4),n)==physical
        distinct.add(tuple(physical))
        # Coefficients of (1+x)^(4n) (P(x/(1+x))^(n/2) - W(x/(1+x))).
        bern = [sum((expected[j]-physical[j])*comb(4*n-j,i-j) for j in range(i+1))
                for i in range(4*n+1)]
        assert min(bern)>=0
        if physical==expected:
            winners += len(orbit)
    number = prod((1 << n)-(1 << j) for j in range(n))//prod(
        (1 << n)-(1 << j) for j in range(0,n,2))
    assert found==number==len(seen)
    print(f"Exact affine n={n}: {found:,} matrices, {classes} permutation classes,"
          f" {len(distinct)} enumerators, {winners} ties with pairing.")


def constants():
    assert 26245*8 <= 210000
    eps = F(1,10**7)
    assert 1-210000*eps > F(98,100)**2
    assert 35*15*16*110000 < 10**9
    c = F(1,10**12)
    ratio = 4*c
    assert 2*10**7*4**4*c/(1-ratio)<1
    assert 10**9*c + 2*110000*4**4*c*c/(1-ratio)<1
    assert 4*c/(1-4*c)<F(1,100)
    print("Endpoint inequalities verified by rational arithmetic.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    check_pair()
    check_cubic_rows()
    check_cycles()
    constants()
    for n in (2,4,6):
        check_affine(n)
    print("All pooled checks passed.")
