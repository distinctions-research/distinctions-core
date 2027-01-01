"""Run with Python 3.10+ standard library. No inputs. Use -u for live progress.
Exact rank-threshold checks for the examples in Recursive cuts.
The two graph-state encodings are distinct. This is classical computation.
"""
from itertools import combinations
from collections import Counter
from math import log, log1p, ceil
from functools import lru_cache

def check(condition):
    if not condition:
        raise AssertionError("test failed")

def capped_rank(rows):
    """Return min(3, real rank) of a set of distinct, nonzero binary rows.
    For two different such vectors u,v both lying in a 2-plane, choose
    two pivot columns. Projection to these two coordinates is injective
    on their span, so it contains <=3 nonzero 0/1 rows. If three occur,
    their 2-bit projections are 10,01,11, so one is the disjoint sum of
    the others. Binary rows are Python integers, one bit per column.
    """
    if len(rows)!=3:
        return min(3,len(rows))
    u,v,w=sorted(rows)
    return 2 if u+v==w and not u&v else 3

def tree(n):
    """An alternating tree with n leaves. No output column in the table."""
    if n==1:
        return 0
    def rec(a,b):
        if a+1==b:
            return a
        m=(a+b)//2
        return (rec(a,m), rec(m,b))
    return rec(0,n)

def shape_tests(n,node):
    # Generate the support table. Bit x is the feasibility of world x.
    full=(1<<(1<<n))-1
    mask=[full//((1<<(1<<i))+1) for i in range(n)]
    clades=set()
    def build(q,is_and=True):
        if isinstance(q,int):
            m=1<<q
            ans=full^mask[q]
        else:
            u,a=build(q[0],not is_and)
            v,b=build(q[1],not is_and)
            ans=(u&v) if is_and else (u^v)
            m=a|b
        clades.add(m)
        return ans,m
    forbidden,root=build(node)
    clades.remove(root)
    edges=clades | {m^root for m in clades}
    # Scan every oriented nonempty proper subset, independently of the tree.
    # Splitting on bit i keeps the two slices aligned in the low positions.
    counts=Counter()
    def visit(block,start,rows):
        for i in range(start-1,-1,-1):
            k=1<<i
            s=block|k
            if s==root:
                continue
            new=set()
            for v in rows:
                new.add(v&mask[i])
                new.add((v>>k)&mask[i])
            new.discard(0)
            r=capped_rank(new)
            check((len(new)==2)==(s in clades))
            check(r>=2 and (r==2)==(s in edges))
            counts[r]+=1
            if i:
                visit(s,i,new)
    visit(0,n,{full^forbidden})
    check(sum(counts.values())==2**n-2)
    check(counts[2]==2*(2*n-3))
    return (full^forbidden).bit_count(), counts[2]//2, counts[3]//2

def shapes(i,n):
    if n==1:
        yield i
        return
    for k in range(1,n):
        for u in shapes(i,k):
            for v in shapes(i+k,n-k):
                yield (u,v)

def alternating():
    total=0
    for n in range(2,9):
        for t in shapes(0,n):
            shape_tests(n,t)
            total+=1
    print("Passed all",total,"ordered full binary trees on 2 to 8 leaves.")
    for n in (4,8,16):
        live,low,high=shape_tests(n,tree(n))
        print(f"{n} leaves, {live} live strings. Unordered splits: {low} rank 2, {high} rank >=3.")

@lru_cache(None)
def subsets(mask):
    if not mask:
        return (0,)
    bit=mask&-mask
    old=subsets(mask^bit)
    return old+tuple(x|bit for x in old)

def graph_checks(n):
    """Test every graph and every oriented nontrivial cut.
    For the graph state, all amplitudes have equal magnitude and the sign
    is (-1)^number_of_induced_edges. After removing local signs, rows are
    Walsh characters labeled by XORs of external neighbor masks. Distinct
    labels are exactly orthogonal. For the independent-set state we form
    rows directly from the truth table of legal sets.
    """
    edges=list(combinations(range(n),2))
    U=(1<<n)-1
    total=0
    for code in range(1<<len(edges)):
        N=[0]*n
        for j,(u,v) in enumerate(edges):
            if (code>>j)&1:
                N[u]|=1<<v
                N[v]|=1<<u
        valid=[True]*(U+1)
        char=[0]*(U+1)
        for s in range(1,U+1):
            bit=s&-s
            k=bit.bit_length()-1
            valid[s]=valid[s^bit] and not (N[k]&s)
            char[s]=char[s^bit]^N[k]
        for S in range(1,U):
            T=U^S
            rows=set()
            for a in subsets(S):
                if valid[a]:
                    row=0
                    for j,b in enumerate(subsets(T)):
                        if valid[a|b]:
                            row|=1<<j
                    rows.add(row)
            graph_rank=len({char[a]&T for a in subsets(S)})
            check((len(rows)<=2)==(graph_rank<=2)==(capped_rank(rows)<=2))
            total+=1
    return 1<<len(edges),total

# Each integer k below denotes exp(i*pi*k/3). A dash denotes a zero amplitude.
# Rows are (a,b), columns are (c,d), both lexicographic. Common factor 1/sqrt(12).
PHASES = [
    "0000 0--0 0--0 0000",
    "3013 3--0 5--5 0313",
    "3220 4--4 4--1 0250",
]

def three_states():
    # Exact arithmetic in Z[w], w = exp(i*pi/3), w^2 = w - 1.
    from itertools import permutations
    zero=(0,0)
    one=(1,0)
    units=[one,(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    def times(a,b):
        r,s=a
        t,u=b
        return (r*t-s*u,r*u+s*t+s*u)
    def add(a,b):
        return (a[0]+b[0],a[1]+b[1])
    def det(m,R,C):
        z=zero
        for pi in permutations(C):
            odd=sum(pi[j]<pi[i] for j in range(len(pi)) for i in range(j))%2
            p=(-1,0) if odd else one
            for i,j in zip(R,pi):
                p=times(p,m[i][j])
            z=add(z,p)
        return z
    def rank(m):
        for n in [4,3,2,1]:
            sets=list(combinations(range(4),n))
            if any(det(m,R,C)!=zero for R in sets for C in sets):
                return n
        return 0
    def matrix(v,order):
        m=[[zero]*4 for _ in range(4)]
        for i,val in enumerate(v):
            abcd=format(i,'04b')
            j=int(''.join(abcd[p] for p in order),2)
            m[j//4][j%4]=val
        return m
    def inner(v,u):
        z=zero
        for (r,s),q in zip(v,u):
            z=add(z,times((r+s,-s),q))
        return z
    vectors=[[zero if x=='-' else units[int(x)] for x in s.replace(' ','')] for s in PHASES]
    orders=[(0,1,2,3),(0,2,1,3),(0,3,1,2)]
    for i,v in enumerate(vectors):
        check(len(v)==16)
        for j,z in enumerate(v):
            a,b,c,d=format(j,'04b')
            check((z!=zero)==(a==b or c==d))
        for j,u in enumerate(vectors):
            check(inner(v,u)==((12,0) if i==j else zero))
        matrices=[matrix(v,o) for o in orders]
        ranks=[rank(m) for m in matrices]
        check(ranks==[2 if i==j else 4 for j in range(3)])
        print('State',i+1,'Schmidt ranks',ranks,
              'determinants in (1,w) basis',[det(m,range(4),range(4)) for m in matrices])
    print('Same probabilities in the bit basis, normalized Gram matrix I_3. Exact check passed.')

def detection():
    for r in (0,8,16):
        q=1/(6*2**r)
        p=log1p(-q)
        print(f"Masking depth {r}, 5% equal-prior error. Passive rows {ceil(log(.1)/p)}, optimal quantum copies {ceil(log(.19)/(2*p))}.")

if __name__=='__main__':
    three_states()
    detection()
    alternating()
    counts=[graph_checks(n) for n in range(2,7)]
    print("All labeled graphs, 2 to 6 vertices:",sum(a for a,b in counts),
          "graphs,",sum(b for a,b in counts),"oriented cuts.")
    print("PASS")
