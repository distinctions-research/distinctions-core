"""§§3.5–3.7. Test balancing on arbitrary small cores and enumerate triple profiles."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random
from math import comb
from pricecheck import rank


def balanced(p,q,seed):
    # Small analogues of the asymptotic parameters. No hardness assumption needed.
    d=p*p
    rgen=Random(seed)
    S=[]
    for g in range(p):
        for l in range(p//q):
            S.extend(rgen.randrange(1<<q)<<(g*p+l*q) for _ in range(q))
    cols=Counter(x for x in S if x)
    lam=2*q
    for g in range(p):
        for i,j in combinations(range(p),2):
            pair=(1<<(p*g+i))|(1<<(p*g+j))
            used=sum(n for c,n in cols.items() if c&pair==pair)
            assert lam-used>=q
            cols[pair]+=lam-used
    for a in range(p):
        for b in range(p):
            line=sum(1<<(g*p+(a*g+b)%p) for g in range(p))
            cols[line]+=lam
    excess=lambda:sum((c.bit_count()-1)*n for c,n in cols.items())
    E0=excess()
    rem=(E0-(d-1)*lam)%(d-2)
    for k in range(rem):
        g,i=divmod(k,p)
        tri=[1<<(g*p+(i+j)%p) for j in range(3)]
        for x,y in combinations(tri,2):
            assert cols[x|y]>0
            cols[x|y]-=1
        cols[sum(tri)]+=1
    E=excess()
    assert E==E0-rem and E>=d*lam
    r=(E-(d-1)*lam)//(d-2)
    x=E-d*lam
    mask=(1<<d)-1
    low=Counter({mask^(1<<j):r for j in range(d)})
    high=cols.copy()
    high[mask]+=x
    def degree(H,j):
        return sum(n for c,n in H.items() if c&(1<<j))
    for j in range(d):
        delta=degree(low,j)-degree(high,j)
        low[1<<j]+=max(0,-delta)+1
        high[1<<j]+=max(0,delta)+1
    assert low.total()==high.total() and all(c>0 for c in low|high)
    assert rank(low)==rank(high)==d
    assert all(high[c]>=n for c,n in Counter(v for v in S if v).items())
    def moments(H):
        z=Counter()
        for c,n in H.items():
            rows=[j for j in range(d) if c>>j&1]
            for i in rows:
                z[i]+=n
            for pair in combinations(rows,2):
                z[pair]+=n
        return z
    assert moments(low)==moments(high)
    assert all(c.bit_count()==1 or (c^mask).bit_count()<=1 for c in low)
    print(f"p={p}, q={q}, d={d}: {low.total():,} active inputs, {rem} triangle substitutions.")


def triples():
    # On four rows every proper moment is determined by D and the differences
    # under each single deletion. Exhaust all lists of eight active columns.
    d=4
    masks=range(1,1<<d)
    feasible=[sum(1<<s for s in range(1<<d)
                  if c.bit_count()==1 or (s^c).bit_count()<=1) for c in range(1<<d)]
    # A collision requires all even or all odd columns by §3. Also compare the
    # actual restricted lists directly, by packed positional histograms.
    proj=[sum(1<<(4*(16*j+(x&~(1<<j)))) for j in range(4)) for x in range(16)]
    profiles=set()
    count=0
    for columns in combinations_with_replacement(masks,8):
        u=(1<<16)-1
        sig=0
        for c in columns:
            u&=feasible[c]
            sig+=proj[c]
        assert sig not in profiles
        profiles.add(sig)
        count+=int(bool(u))
    assert len(profiles)==comb(22,8)
    assert sum(proj[x] for x in masks if x.bit_count()%2)==sum(proj[x] for x in range(16) if x.bit_count()%2==0)
    print(f"Four rows, eight active inputs: {len(profiles):,} distinct triple profiles, {count:,} lists admit a one-bit protocol.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for p,q in ((5,2),(7,3),(11,3),(13,4)):
        balanced(p,q,20261225)
    triples()
