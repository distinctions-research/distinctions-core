"""Exact finite checks for the unweighted threshold theorem, Python 3.10+.

A vote is a yes/no flag on a word. Two flags on one word never both say yes.
Small integer capacities encode probabilities without rounding. No finite
check below establishes the asymptotic theorem.
"""
from collections import deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod, sqrt
from random import Random


def count_pairs(a,b,c,r):
    # a first-only words, b second-only words and c shared words.
    # Exactly r of the shared words must cast a vote.
    pairs = {(x,y) for x in range(a+1) for y in range(b+1)}
    for j in range(c):
        options = [(1,0),(0,1)] + ([(0,0)] if j>=r else [])
        pairs = {(x+dx,y+dy) for x,y in pairs for dx,dy in options}
    return pairs


def feasibility():
    cases = 0
    for a,b,c in product(range(11),repeat=3):
        if not c or a+b+c>10:
            continue
        for r in range(c+1):
            pairs = count_pairs(a,b,c,r)
            residual = []
            if r:
                residual.append(count_pairs(a,b,c-1,r-1))
            if r<c:
                residual.append(count_pairs(a,b,c-1,r))
            for k,l in product(range(1,a+c+1), range(1,b+c+1)):
                if len({(x>=k,y>=l) for x,y in pairs})<4:
                    continue
                for P in residual:
                    assert (k-1,l-1) in P
                    cases += 1
    print(f"Joint pivot: {cases:,} feasible threshold/removal cases through ten words.")


def layers():
    # Every increasing set on four bits, checked under all 81 product laws
    # with coordinate probabilities in {1/4,1/2,3/4}.
    n = 4
    subsets = range(1 << n)
    levels = [[x for x in subsets if x.bit_count()==j] for j in range(n+1)]
    increasing = [mask for mask in range(1 << (1 << n))
                  if all((mask >> x & 1) <= (mask >> (x | (1 << i)) & 1)
                         for x in subsets for i in range(n))]
    assert len(increasing)==168
    checked = 0
    for probs in product((1,2,3),repeat=n):
        mass = [prod(p if (x >> j & 1) else 4-p for j,p in enumerate(probs))
                for x in subsets]
        level_mass = [sum(mass[x] for x in level) for level in levels]
        assert sum(level_mass)==4**n
        assert all(level_mass[j]**2 >= level_mass[j-1]*level_mass[j+1]
                   for j in range(1,n))
        for mask in increasing:
            mass_yes = [sum(mass[x] for x in level if mask >> x & 1)
                        for level in levels]
            assert all(mass_yes[j]*level_mass[j+1] <= mass_yes[j+1]*level_mass[j]
                       for j in range(n))
            checked += 1
    print(f"Conditional support growth: {checked:,} increasing-event/product-law pairs.")


def demonstrate_failure(states,targets,shared,l):
    # Each cell consists of two bits. A word with p first yes values and q
    # second yes values has the disjoint intervals [0,p) and [4-q,4).
    first = [j for j in shared if states[j]<targets[j][0]]
    chosen = first[:1]
    y = sum(x>=4-q for x,(_,q) in zip(states,targets))
    for j,(_,q) in enumerate(targets):
        if len(chosen)==l-y:
            break
        if q and j!=chosen[0] and states[j]<4-q:
            chosen.append(j)
    assert len(chosen)==l-y
    start = sum(x << (2*j) for j,x in enumerate(states))
    flips = 0
    for j in chosen:
        q = targets[j][1]
        mask = min((states[j] ^ v for v in range(4-q,4)),key=int.bit_count)
        flips |= mask << (2*j)
    def counts(x):
        u = [(x >> (2*j)) & 3 for j in range(len(states))]
        return (sum(v<p for v,(p,q) in zip(u,targets)),
                sum(v>=4-q for v,(p,q) in zip(u,targets)))
    x,_ = counts(start)
    u,v = counts(start ^ flips)
    assert u<x and v==l
    # Every strict submask fails to attain the second threshold.
    z = flips
    while z:
        z = (z-1) & flips
        assert counts(start ^ z)[1] < l


def charges():
    # Up to relabeling words, these are all nonconstant single-sided or
    # shared probability pairs on two-bit cells. Exclude unused words.
    choices = [(p,q) for p,q in product(range(4),repeat=2) if 0<p+q<=4]
    charged = comparisons = 0
    for cells in combinations_with_replacement(choices,3):
        shared = [j for j,(p,q) in enumerate(cells) if p*q]
        if not shared:
            continue
        data = []
        for point in product(range(4),repeat=3):
            first = [v<p for v,(p,q) in zip(point,cells)]
            second = [v>=4-q for v,(p,q) in zip(point,cells)]
            data.append((point,sum(first),sum(second),any(first[j] for j in shared)))
        all_u = sum(u for _,x,y,u in data)
        for k,l in product(range(1,4),repeat=2):
            if len({(x>=k,y>=l) for _,x,y,u in data})<4:
                continue
            at = [(pt,y,u) for pt,x,y,u in data if x==k]
            below = [(y,u) for _,x,y,u in data if x<k]
            below_g = sum(y<l for y,u in below)
            at_g = sum(y<l for _,y,u in at)
            at_u = sum(u for _,y,u in at)
            le_u = at_u + sum(u for _,u in below)
            both = [pt for pt,y,u in at if u and y<l]
            assert len(both)*len(at) >= at_g*at_u
            assert at_g*len(below) >= below_g*len(at)
            assert at_u*(len(at)+len(below)) >= len(at)*le_u
            assert le_u*len(data)**2 >= len(below)*all_u*(len(at)+len(below))
            for point in both:
                demonstrate_failure(point,cells,shared,l)
            charged += len(both)
            comparisons += 1
    print(f"Three two-bit words: {comparisons:,} tests of conditional probabilities.")
    print(f"Direct minimal-edit witnesses: {charged:,}, including every strict submask.")


@lru_cache(None)
def mass(probs,m):
    w = [1]
    for p in probs:
        out = [0]*(len(w)+1)
        for j,v in enumerate(w):
            out[j] += (m-p)*v
            out[j+1] += p*v
        w = out
    return tuple(w)


def capacities(probs,k,m):
    n = len(probs)
    # Common denominator m**(n+1) for resampling and deterministic errors.
    den = m**(n+1)
    arcs = [2*p*(m-p)*mass(probs[:i]+probs[i+1:],m)[k-1]
            for i,p in enumerate(probs)]
    for keep in range(1 << n):
        seen = mass(tuple(p for i,p in enumerate(probs) if keep >> i & 1),m)
        hidden = mass(tuple(p for i,p in enumerate(probs) if not keep >> i & 1),m)
        err = 0
        for j,count in enumerate(seen):
            yes = sum(hidden[max(0,k-j):])
            err += m*count*min(yes,sum(hidden)-yes)
        assert err <= min(den,sum(x for i,x in enumerate(arcs) if not keep >> i & 1))
    return arcs


def solve(A,B,den):
    # Uniform masses on each side. Integral augmenting paths in the layered
    # network, then compare against every whole-word assignment.
    n = len(A[0])
    t = 5+n
    cap = [[0]*(t+1) for _ in range(t+1)]
    for a in range(2):
        cap[0][1+a] = cap[3+a][t] = den
        for i in range(n):
            cap[1+a][5+i] = A[a][i]
            cap[5+i][3+a] = B[a][i]
    while True:
        prev = [-1]*(t+1)
        prev[0] = 0
        queue = deque([0])
        while queue:
            v = queue.popleft()
            for w,c in enumerate(cap[v]):
                if c and prev[w]<0:
                    prev[w] = v
                    queue.append(w)
        if prev[t]<0:
            break
        j = t
        amount = den
        while j:
            amount = min(amount,cap[prev[j]][j])
            j = prev[j]
        j = t
        while j:
            cap[prev[j]][j] -= amount
            cap[j][prev[j]] += amount
            j = prev[j]
    f = [[cap[5+i][1+a] for i in range(n)] for a in range(2)]
    g = [[cap[3+a][5+i] for i in range(n)] for a in range(2)]
    cols = [sum(c) for c in zip(*f)]
    assert cols == [sum(c) for c in zip(*g)]
    cuts = []
    for keep in range(1 << n):
        cuts.append(sum(min(den,sum(r[i] for i in range(n) if not keep >> i & 1)) for r in A)
                    +sum(min(den,sum(r[i] for i in range(n) if keep >> i & 1)) for r in B))
    assert sum(cols)==min(cuts)
    assert all(sum(row)<=den for row in f+g)
    assert all(x<=c for row,capac in zip(f+g,A+B) for x,c in zip(row,capac))
    col2 = sum(c*c for c in cols)
    assert sum(cols)**2 <= n*col2
    assert col2 == sum(sum(x*y for x,y in zip(u,v)) for u in f for v in g)


def networks():
    rng = Random(614)
    n,m = 7,8
    den = m**(n+1)
    for _ in range(100):
        # Split each cell alphabet into disjoint sides for all private states.
        split = [rng.randrange(2,m-1) for _ in range(n)]
        probabilities = [tuple(rng.randrange(1,t+1) for t in limits)
                         for limits in (split,split,[m-t for t in split],[m-t for t in split])]
        caps = []
        for probs in probabilities:
            k = rng.randrange(1,n+1)
            c = capacities(probs,k,m)
            s = 1 + sqrt(sum(p*(m-p) for p in probs))/m
            assert all(s*x <= 5*den*p/m for x,p in zip(c,probs))
            caps.append(c)
        solve(caps[:2],caps[2:],den)
    print("100 integer threshold networks. Prediction costs and cuts for all 128 word allocations.")


def split_law(table, biases, theta):
    """Return (mixture weight, product distribution) at an exact rational level."""
    one = F(1)
    def law(b):
        return tuple(prod(p if x >> i & 1 else 1-p for i,p in enumerate(b))
                     for x in range(1 << len(b)))
    def measure(b):
        return sum(v for x,v in enumerate(law(b)) if table >> x & 1)
    def walk(b,w):
        q = measure(b)
        assert 0 <= q <= theta
        if q==0 or q==theta:
            yield w,law(b)
            return
        i = next(i for i,p in enumerate(b) if 0<p<1)
        left = b[:i]+(F(0),)+b[i+1:]
        right = b[:i]+(one,)+b[i+1:]
        lo,hi = measure(left),measure(right)
        if lo>hi:
            lo,hi,left,right = hi,lo,right,left
        if hi<theta:
            yield from walk(left,w*(1-abs(b[i]-left[i])))
            yield from walk(right,w*abs(b[i]-left[i]))
        else:
            bias = left[i]+(right[i]-left[i])*(theta-lo)/(hi-lo)
            stop = b[:i]+(bias,)+b[i+1:]
            z = (q-lo)/(theta-lo)
            yield from walk(stop,w*z)
            yield from walk(left,w*(1-z))
    terms = list(walk(biases,one))
    original = law(biases)
    assert sum(w for w,p in terms)==one
    assert all(sum(w*p[x] for w,p in terms)==v for x,v in enumerate(original))
    assert sum(w for w,p in terms if any(v and (table >> x & 1) for x,v in enumerate(p))) == measure(biases)/theta


def stopping():
    checked = 0
    for b in product((F(1,5),F(4,5)),repeat=3):
        for table in range(1,255):
            probs = [prod(p if x >> i & 1 else 1-p for i,p in enumerate(b))
                     for x in range(8)]
            q = sum(w for x,w in enumerate(probs) if table >> x & 1)
            split_law(table,b,(1+q)/2)
            checked += 1
    print(f"Exact stopped mixtures: {checked:,} three-bit tables and product laws.")



def correlation_bound():
    # p=a/m, q=b/m and e=w/m². For fixed marginals, test the greatest
    # positive and negative covariance allowed by the scalar arguments.
    m = 64
    checked = 0
    for a in range(1,m//2+1):
        for b in range(1,a+1):
            pq = a*b
            den = a*b*(m-a)*(m-b)
            for w in range(1,m*m//4+1):
                target = 4*w*den
                assert min(w,pq)**2*m*m <= target
                pos = min(w,b*(m-a))
                if pos*pos*m*m > target:
                    # Here the stopping argument caps r by 2 sqrt(e p q).
                    # Integer form of 2m sqrt(w*pq) <= m*pq + sqrt(target).
                    assert pq<w and b*m*m >= 4*w*a
                    diff = 4*m*m*w*pq - m*m*pq*pq - target
                    assert diff<=0 or diff*diff <= 4*m*m*pq*pq*target
                checked += 1
    print(f"Correlation bound: {checked:,} rational scalar triples, both covariance signs.")

def tensor():
    # Each entry gives the unnormalized binary joint weights 00, 01, 10, 11.
    pairs = [(5,2,1,4),(1,4,3,2),(6,2,3,1)]
    def corr2(a,b,c,d):
        return F((a*d-b*c)**2,(a+b)*(a+c)*(b+d)*(c+d))
    bound = max(corr2(*u) for u in pairs)
    joint = [[prod(u[2*((x >> j)&1)+((y >> j)&1)] for j,u in enumerate(pairs))
              for y in range(8)] for x in range(8)]
    total = sum(map(sum,joint))
    events = [[x for x in range(8) if mask >> x & 1] for mask in range(1,255)]
    second = [sum(row[y] for row in joint for y in event) for event in events]
    maximum = F(0)
    for event in events:
        col = [sum(joint[x][y] for x in event) for y in range(8)]
        p = sum(col)
        for other,q in zip(events,second):
            r = sum(col[y] for y in other)
            maximum = max(maximum,corr2(total-p-q+r,q-r,p-r,r))
    assert maximum==bound
    print(f"Tensor bound attained: {len(events)**2:,} pairs of nonconstant bit functions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    feasibility()
    layers()
    charges()
    networks()
    stopping()
    correlation_bound()
    tensor()
    print("All threshold checks passed.")
