"""Checks for §§3–9 and 14.5–14.6. Standard library only."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, log2
from random import Random
from pricecheck import rows,rank


def skew(L):
    if L==1:
        return [[1]]
    H=skew(L//2)
    J=[r+r for r in H]+[[-x for x in r]+list(r) for r in zip(*H)]
    return J


def swap(L,q,rng,small=False):
    d=L*q
    H=skew(L)
    f=H[0]
    H=[[f[g]*v*f[a] for a,v in enumerate(row)] for g,row in enumerate(H)]
    for g,h in product(range(L),repeat=2):
        assert H[g][h]+H[h][g]==2*(g==h)
        assert sum(x*y for x,y in zip(H[g],H[h]))==L*(g==h)
    units=[1<<i for i in range(q)]
    R=[]
    for g in range(L):
        if not small:
            R.append([rng.randrange(1<<q) for _ in units])
        else:
            while True:
                # Make U=I+R have odd row sums, final row e_q and unit diagonal.
                A=[rng.randrange(1<<(q-1)) & ~(1<<i) for i in range(q-1)]
                A.append(0)
                for u in A[:-1]:
                    A[-1]^=u
                if rank([x^y for x,y in zip(A,units)])==q:
                    R.append(A)
                    break
    lists=[[],[]]
    for a,t,b in product(range(L),range(q),range(2)):
        for k in range(2):
            c=0
            for g in range(L):
                sign=(H[g][a]<0) if small or k else ((g&a).bit_count()%2)
                group=((1<<q)-1)*sign
                if b^(k and a==g):
                    group^=R[g][t]
                c |= group<<(q*g)
            if small:
                c ^= 1<<(a*q+t)
            lists[k].append(c)
    for triple in [0,1]:
        pair=[]
        for A in lists:
            M=(1<<d)-1
            pair.append(A+([x^M for x in A] if triple else []))
        if not small:
            blocked=set(pair[0]+pair[1])
            off=next(v for v in range(1<<d) if v not in blocked)
            pair=[[v^off for v in side]+[1<<i for i in range(d)]+[M] for side in pair]
        else:
            assert all(rank(side[::2])==d for side in lists)
        assert all(rank(side)==d and min(side)>0 for side in pair)
        # All moments through the requested order determine the pattern counts.
        table=[rows(side,d) for side in pair]
        for r in range(1,3+triple):
            for S in combinations(range(d),r):
                def moment(A):
                    v=0
                    for i in S:
                        v^=A[i]
                    return v.bit_count()
                assert moment(table[0])==moment(table[1])
        if not small:
            assert rank(pair[0][:-d-1])<=q+int(log2(L))+2
        else:
            assert rank([v^(1<<(i//2)) for i,v in enumerate(lists[0])])<=q+L


def momentcheck():
    # Enumerate all ranks of all matrices through 4x4, using the rank factor
    # and exact probability of r independent images for a fixed output tuple.
    for q,k in product(range(1,5),repeat=2):
        counts=[0]*(min(q,k)+1)
        for X in product(range(1<<q),repeat=k):
            counts[rank(X)]+=1
        for r,n in enumerate(counts):
            assert n<=4*(1<<(r*(q+k-r)))
        assert sum(F(n,1<<(q*r)) for r,n in enumerate(counts)) <= 4*(k+1)*(2**(k*k/4))


def volume(n,r):
    return sum(comb(n,i) for i in range(min(n,r)+1))


def covers():
    count=0
    for q in range(1,41):
        V=[[volume(j,r) for r in range(q+1)] for j in range(q+1)]
        for a in range(q+1):
            for e in range(q-a+1):
                options=[V[m][a]*V[q-m][e] for m in range(q+1)]
                assert sum(options)>=V[q][a+e]
                assert max(options)*(q+1)>=V[q][a+e]
                count+=1
    print(f"Cut bound: {count:,} (q,a,e) triples through q=40.")
    # Construct subspaces deterministically, independently checking the squared
    # uncovered-fraction recurrence. Search all possible translates.
    for n in range(1,10):
        space=set(range(1<<n))
        for r in range(n+1):
            U=set(x for x in space if x.bit_count()>r)
            dim=0
            while U:
                before=len(U)
                U=min((U.intersection(x^w for x in U) for w in space),key=len)
                assert len(U)*len(space)<=before**2
                dim+=1
            assert dim<=n and dim<=log2(len(space)/volume(n,r)*(1+n*0.6931471805599453))+1
    print("Greedy subspace covers: every radius through length 9.")


def obstruction():
    # Enumerate every possible family of size-e residuals on the smallest cubes.
    for a,e in [(1,1),(2,1),(1,2)]:
        q=2*(a+e)+1
        sets=lambda k: [sum(1<<i for i in T) for T in combinations(range(q),k)]
        edges=sets(e)
        bits=lambda T: sum(1<<i for i,u in enumerate(edges) if u&T==u)
        hit=[bits(T) for T in sets(a+e)]
        local=[(bits(S),{bits(C) for C in sets(2*e) if S&C==C}) for S in sets(a+2*e)]
        # If a local core is forced on the first S, enumerate only compatible
        # families. This is an exact pruning step.
        inside,cores=local[0]
        free=[i for i in range(len(edges)) if not inside>>i & 1]
        for v in range(1<<len(free)):
            outside=sum(1<<i for k,i in enumerate(free) if v>>k & 1)
            for core in cores:
                f=core|outside
                if all(f&t for t in hit):
                    assert not all(f&m in allowed for m,allowed in local)
        print(f"Perfect-cover obstruction q={q}, a={a}, e={e}: no compatible residual family.")


def guards():
    from itertools import combinations as subsets
    # One guarded parity block. For every start and each output check the
    # complete antichain of minimal edits to that output.
    for h in [2,3,4]:
        m=(1<<h)-1
        def label(x):
            u,v,w=x&m,(x>>h)&m,x>>(2*h)
            return int(v.bit_count()==1 or (v==0 and u==0)) | (int(w.bit_count()==1 or (w==0 and u==m))<<1)
        y=list(map(label,range(1<<(3*h))))
        bad=[]
        for x,z in enumerate(y):
            for flag,private in [(1,m<<h),(2,m<<(2*h))]:
                edits=[]
                dims=[j for j in range(3*h) if (m|private)>>j & 1]
                for n in range(1,len(dims)+1):
                    for s in subsets(dims,n):
                        step=sum(1<<j for j in s)
                        diff=y[x^step]^z
                        if diff&flag and not any(t&step==t for t in edits):
                            edits.append(step)
                            if diff==3:
                                bad.append(x)
        assert set(bad)=={0,m}
    for h in range(2,6):
        for p in product((F(1,5),F(1,2),F(4,5)),repeat=h):
            u=v=F(1)
            for t in p:
                u*=t
                v*=1-t
            assert u*v*((1<<h)-1)**2<=(1-u)*(1-v)
    print("Guarded blocks: exactly two bad starts for h=2,3,4. Odds bound on a product grid through h=5.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    rng=Random(20261225)
    for L,q in [(2,4),(4,4),(4,6),(8,6),(8,8)]:
        for small in [False,True]:
            swap(L,q,rng,small)
    print("Swaps: ten pairs through d=64, all ranks, single and pair views, complemented triples.")
    momentcheck()
    print("Rank count and moment inequality: all shapes from 1x1 to 4x4.")
    covers()
    obstruction()
    guards()
