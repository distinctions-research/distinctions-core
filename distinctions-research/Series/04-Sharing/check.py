"""Finite checks for Who needs to see which inputs? Standard library only."""
from itertools import combinations, product
from collections import Counter
from math import log2, comb
from random import Random
from tasks import (Pair, rank, small_columns, split_hamming, linear_word,
                   avoid_short_relations, ball)


def H(histogram):
    n = sum(histogram.values())
    return sum(-v/n * log2(v/n) for v in histogram.values() if v)


def check_losses():
    d = 3
    n = 1 << d
    table = {}
    err, dist, loss, hats = [], [], [], []
    for f in range(1 << n):
        vals = [(f >> i) & 1 for i in range(n)]
        co = [sum((1-2*y) * (-1)**((i&a).bit_count()) for i,y in enumerate(vals))
              for a in range(n)]
        assert sum(c*c for c in co) == n*n
        errors, resampled, entropy = [], [], []
        for s in range(n):
            counts = Counter((i & s, y) for i,y in enumerate(vals))
            entropy.append(H(counts)-s.bit_count())
            e = sum(min(counts[u,0],counts[u,1]) for u in range(n))
            den = 1 << (d-s.bit_count())
            delta = sum(vals[x] != vals[y] for x in range(n) for y in range(n)
                        if not (x ^ y) & s)
            assert 2*n*n*delta == sum(c*c for a,c in enumerate(co) if a & ~s)*n*den
            assert e*den <= delta <= 2*e*den
            errors.append(e)
            resampled.append(delta*n//den)
        for s,t in product(range(n),repeat=2):
            assert entropy[s]+entropy[t]+1e-10 >= entropy[s|t]+entropy[s&t]
            assert resampled[s]+resampled[t] >= resampled[s|t]+resampled[s&t]
        err.append(errors)
        dist.append(resampled)
        loss.append(entropy)
        hats.append(co)
    # Joint entropy identity for every pair and each of the eight partitions.
    nz=0
    for f,g in product(range(1 << n),repeat=2):
        best_err = min(err[f][i]+err[g][n-1-i] for i in range(n))
        best_d = min(dist[f][i]+dist[g][n-1-i] for i in range(n))
        assert n*best_err <= best_d <= 2*n*best_err
        if best_d == 0:
            nz += 1
        joint = H(Counter((f>>x & 1,g>>x & 1) for x in range(n)))
        tc = loss[f][0]+loss[g][0]-joint
        for i in range(n):
            a = n-1-i
            # Compute the posterior KL independently by cell counts.
            kl = 0.
            for x in range(n):
                u,v = f>>x & 1, g>>x & 1
                def count(z):
                    key = z
                    if key not in table:
                        h,m = z
                        table[key] = Counter((y&m,h>>y & 1) for y in range(n))
                    return table[key]
                joint_count = sum((u,v)==(f>>y&1,g>>y&1) for y in range(n))
                q1 = count((f,i))[x&i,u]/count((f,0))[0,u]
                q2 = count((g,a))[x&a,v]/count((g,0))[0,v]
                kl += log2(1/(joint_count*q1*q2))/n
            assert abs(tc+kl-loss[f][i]-loss[g][a]) < 1e-10
    print(f"Losses: 65,536 ordered function pairs, 524,288 allocations. {nz:,} zero-cost pairs incl. constants.")


def check_graphs():
    cases = 0
    for d in range(2,6):
        pairs = list(combinations(range(d),2))
        for mask in range(1 << len(pairs)):
            edges = [e for i,e in enumerate(pairs) if mask >> i & 1]
            cover = min(c.bit_count() for c in range(1<<d)
                        if all(c>>a & 1 or c>>b & 1 for a,b in edges))
            # Every assigned edge can be sent to an endpoint without penalty.
            price = d
            for route in range(1 << len(edges)):
                missing = {e[route>>i & 1] for i,e in enumerate(edges)}
                price = min(price,len(missing))
            assert cover == price
            cases += 1
    print(f"Parity graphs: {cases:,} labeled graphs on 2 through 5 vertices, all endpoint allocations.")


def check_small():
    for d in range(3,11):
        a,b = (small_columns(d,t) for t in (False,True))
        assert len(a)==len(b) and rank(a)==rank(b)==d
        for j,k in combinations(range(d),2):
            def profile(m):
                return Counter((v>>j&1,v>>k&1) for v in m)
            assert profile(a)==profile(b)
        assert len(set(b))==2**d
        residual, common = zip(*(split_hamming(x,d) for x in b))
        assert all(x.bit_count()<=1 for x in residual)
        assert all(u^v==w for u,v,w in zip(residual,common,b))
        assert rank(common) == d-((d+1).bit_length()-1)
        assert 2**rank(common)*(1+d) >= 1 << d
    print("All-column family: d=3..10, all pair profiles and exact broadcast decompositions.")


def check_sphere():
    # Enumerate every one-message local map for all 3-bit to 2-bit linear targets.
    D,d=3,2
    local=set()
    for m in range(1<<D):
        indexes = [sorted({x&mask for x in range(1<<D)}) for mask in (m,7^m)]
        for pre in product(*(range(1<<len(ix)) for ix in indexes)):
            bits = [{k:(v>>i)&1 for i,k in enumerate(ix)} for ix,v in zip(indexes,pre)]
            local.add(tuple(bits[0][i&m]+2*bits[1][i&(7^m)] for i in range(1<<D)))
    checks=0
    for A in product(range(4),repeat=3):
        table=[0]
        for col in A:
            table += [v ^ col for v in table]
        z=len(set([0,*A]))
        for dec in local:
            good=sum(a==b for a,b in zip(table,dec))
            assert good*z<=ball(d,1)*(1<<D)
            checks+=1
    print(f"Counting bound: {checks:,} linear target / unrestricted local decoder pairs (3 to 2).")


def check_poly():
    rng=Random(9001)
    for r in range(4,11):
        task=Pair(r)
        d,q=task.d,task.q
        assert task.affine(0)==task.full
        assert min(task.affine(i).bit_count() for i in range(1<<r)) >= q+1
        assert rank(task.affine(i) for i in range(1<<r))==r+1
        assert task.summary()["high_lower"]<=task.summary()["high_upper"]
        # Verify translation separately on each output basis vector and on random masks.
        for target in [0, task.full, *(1<<i for i in range(min(20,d))),
                       *(rng.getrandbits(d) for _ in range(32))]:
            I=task.intervention(target,rng)
            assert len(I)<=task.radius
            assert task.change(I,0)==0 and task.change(I,1)==target
        if r<=6:
            cols = [[task.column(i,w) for i in range(task.n)] for w in (False, True)]
            assert 0 not in cols[0] and 0 not in cols[1]
            # Integer bitsets represent entire rows. Check weights and intersections.
            def rows(M):
                out=[bytearray((len(M)+7)//8) for _ in range(d)]
                for i,x in enumerate(M):
                    while x:
                        j=(x&-x).bit_length()-1
                        out[j][i>>3] |= 1 << (i&7)
                        x &= x-1
                return [int.from_bytes(v,"little") for v in out]
            lo,hi=map(rows,cols)
            assert [(x.bit_count()) for x in lo]==[(x.bit_count()) for x in hi]
            for j,k in combinations(range(d),2):
                assert (lo[j]&lo[k]).bit_count()==(hi[j]&hi[k]).bit_count()>0
        if r==4:
            for z in range(1<<d):
                changes=task.intervention(z)
                assert len(changes)<=task.radius
                assert task.change(changes,False)==0 and task.change(changes,True)==z
        print("Polynomial family:", task.summary())
    for d,t in ((11,3),(10,4),(15,3)):
        labels=avoid_short_relations(d,t)
        r=max(labels).bit_length()
        assert (1<<r) <= 2*sum(comb(d-1,j) for j in range(t))
        words=[linear_word(labels,i) for i in range(1<<r)]
        for a in combinations(range(d),t):
            counts=Counter(w&sum(1<<i for i in a) for w in words)
            assert len(counts)==(1<<t) and len(set(counts.values()))==1
            # Translation permutes the histogram of projected words.
    print("Higher-order profiles: every triple on 11 and 15 outputs, every quadruple on 10.")


def check_cover():
    for q in range(2,11):
        for a in range(0,q+1):
            universe=set(range(1<<q))
            missing={v for v in universe if v.bit_count()>a}
            gens=[]
            while missing:
                old=len(missing)
                g=min(universe,key=lambda v:sum((x^v) in missing for x in missing))
                gens.append(g)
                missing={x for x in missing if (x^g) in missing}
                assert len(missing)*(1<<q)<=old**2
            C=[0]
            for g in gens:
                C += [x^g for x in C]
            assert all(min((x^c).bit_count() for c in C)<=a for x in universe)
            assert len(C)*ball(q,a) >= 1<<q
    print("Linear covering: every radius for lengths 2..10, including all cosets.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check_losses()
    check_graphs()
    check_small()
    check_sphere()
    check_poly()
    check_cover()
    print("All finite checks passed.")
