"""Finite checks for sparse recovery from balanced orthogonality.
Python >=3.10, standard library only. Output is deterministic.
"""
from math import comb, log, log1p, exp, pi, sqrt
from itertools import combinations
from random import Random


def shell_counts(h):
    """Exact common-neighbor counts, using a polynomial square via integer packing."""
    assert h >= 6 and h % 2 == 0
    m = h // 2
    D = comb(h,m)**2 // 2
    v = comb(2*h,h)//2
    # The sum of coefficients in A(x)^2 is comb(h,h/2)^2 < 2^(2h).
    width = (2*h+7)//8
    a = int.from_bytes(b''.join((comb(m,j)**2).to_bytes(width,'little') for j in range(m+1)), 'little')
    coeff = (a*a).to_bytes((h+1)*width,'little')
    shells = []
    for k in range(1, m+1):
        s = int.from_bytes(coeff[k*width:(k+1)*width], 'little')
        b = comb(h,k)**2
        mult = b//(2 if k==m else 1)
        common, rem = divmod(D*s,b)
        assert rem==0 and 2*common<=D and (k==1 or 25*common<=11*D)
        shells.append((mult,common))
    assert 1+sum(n for n,c in shells)==v
    assert D+sum(n*c for n,c in shells)==D*D
    return v,D,shells


def predicted(h,t=0):
    v,D,shells = shell_counts(h)
    p = D/v
    r = round((log(v)+t)/p)
    actual = r*p-log(v)
    # Work in logs because v can be huge.
    values = [exp(log(n*v//2)+r*log1p(-2*(D-c)/v)) for n,c in shells]
    mu = lambda x: exp(-2*x+32*log(2)/(3*pi))/2
    return r, actual, sum(values), sum(values)/mu(actual), exp(-mu(actual)), values[0]


def questions(h):
    # Each side contains row 0, so it appears once.
    return [1+sum(1<<i for i in side) for side in combinations(range(1,2*h),h-1)]


def histogram_check(h):
    cols = questions(h)
    v,D,shells = shell_counts(h)
    x=cols[0]
    yes=[z for z in cols if (x&z).bit_count()==h//2]
    for k,(_,c) in enumerate(shells,1):
        y=next(z for z in cols if (x&z).bit_count()==h-k)
        assert sum((y&z).bit_count()==h//2 for z in yes)==c
    assert len(yes)==D


def experiment(h,ntrials):
    from collections import Counter
    rng = Random(h+907)
    v,D,_ = shell_counts(h)
    r = predicted(h)[0]
    cols = questions(h)
    # Precompute the true neighbor bits for each probe only as needed.
    rows = {}
    def probe(z):
        if z not in rows:
            rows[z] = bytes(int((x&z).bit_count()==h//2) for x in cols)
        return rows[z]
    freq = Counter()
    for _ in range(ntrials):
        lists = [probe(rng.choice(cols)) for i in range(r)]
        cnt = Counter(zip(*lists))
        freq[sum(q*(q-1)//2 for q in cnt.values())]+=1
    avg = sum(k*n for k,n in freq.items())/ntrials
    se = sqrt(sum(n*(k-avg)**2 for k,n in freq.items())/(ntrials-1)/ntrials)
    print(f'h={h}, r={r}, trials={ntrials}, mean pairs {avg:.4f}, SE {se:.4f}, exact {predicted(h)[2]:.4f}, zero fraction {freq[0]/ntrials:.4f}')


def check_transport(h):
    # Exercise the grid propagation step on the complete exchange graph.
    # The current decoder only sees scrambled names in its observed graph.
    cols = questions(h)
    rng = Random(640+h)
    obs = cols.copy()
    rng.shuffle(obs)
    ix = {x:i for i,x in enumerate(obs)}
    full = (1<<(2*h))-1
    def orient(x): return x if x&1 else full^x
    def adj(x):
        return {orient(x^(1<<i)^(1<<j)) for i in range(2*h) if (x>>i)&1
                    for j in range(2*h) if not (x>>j)&1}
    J = {ix[x]:{ix[y] for y in adj(x)} for x in obs}
    def grid(x):
        return {x}|adj(x)
    def decode_closed(x, known):
        # x is the central canonical division. known contains labels of x
        # and a full row and column of its neighbor grid, crossing at parent.
        K = set(known)-{x}
        missing = adj(x)-K
        rem = J[known[x]]-{known[u] for u in K}
        # A remaining cell is the unique point adjacent to the two known
        # cells on the axes sharing its row and column.
        tab = {frozenset(J[w]&{known[u] for u in K}):w for w in rem}
        assert len(tab)==len(missing)
        return known | {v:tab[frozenset(known[u] for u in K&adj(v))] for v in missing}
    start = cols[0]
    # Fix the common row permutation by choosing a correct initial grid.
    # Its uniqueness up to that permutation follows from the two clique axes.
    queue = [start]
    labels = {start:{z:ix[z] for z in grid(start)}}
    for x in queue:
        for y in adj(x):
            if y in labels: continue
            overlap = {z:labels[x][z] for z in grid(y)&labels[x].keys()}
            assert len(overlap)==2*h
            labels[y]=decode_closed(y,overlap)
            assert labels[y]=={z:ix[z] for z in grid(y)}
            queue.append(y)
    assert len(labels)==len(obs)
    print(f'h={h}: transported {len(labels)} closed grids, all exact')


if __name__ == '__main__':
    print('h, r, t observed, E collisions, ratio to asymptotic, asymptotic P(no collisions), distance-1 term')
    for h in [6,8,10,16,32,64,128,256,512,1024,2048]:
        r,*rest = predicted(h)
        print(h, r, *(f'{z:.6g}' for z in rest))
    for h in [6,8,10]: histogram_check(h)
    check_transport(6)
    experiment(6,3000)
    experiment(8,600)
