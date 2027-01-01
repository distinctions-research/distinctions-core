"""Exact hierarchy costs. Python 3.10+, standard library. No input files.

python3 hierarchy_cost.py            # cross-checks and optimizations through 12 bits
python3 hierarchy_cost.py --full     # also compute the 15-bit case
python3 hierarchy_cost.py --json     # include trees and cost breakdowns as JSON

python3 hierarchy_cost.py --tables tasks.json
    File format: a list of truth tables, each a list of integers. Example
    [[0,1,1,0],[0,0,0,1]] gives the XOR and AND of two binary inputs.
    Prints optima, trees and compiled, exhaustively verified local programs.
    Use small tables (e.g. <=10 variables). No data-dependent grouping.

Public entry point: optimize_tables(tables). Each truth table has length 2**n.
The least significant bit is input 0. The root emits the answer, not a message.
Optimize over all rooted full binary trees, one leaf per variable. Runtime
exponential. Cost counts the largest message alphabet, not the tables themselves.
"""
from itertools import combinations
from math import ceil, log2
from functools import lru_cache
import argparse, json

def ensure(ok):
    if not ok:
        raise AssertionError('failed check')

def bits(alphabet):
    return (alphabet-1).bit_length()

def positions(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask ^= b

def divide(s):
    # Unique orientation for every unordered division.
    pivot=s & -s
    a=s ^ pivot
    while a:
        yield a,s^a
        a=(a-1)&(s^pivot)

def optimize(cost):
    """Minimize the maximum edge cost, with explicit backpointers.
    cost[S] is a nonnegative integer for a subtree with leaf mask S."""
    N=len(cost)
    ensure(N>=4 and N&(N-1)==0)
    dp=cost[:]
    dp[0]=dp[-1]=0
    cut=[0]*N
    for s in range(1,N):
        if s&(s-1)==0: continue
        best=None
        for a,b in divide(s):
            value=max(dp[a],dp[b],dp[s])
            if best is None or value<best:
                best,cut[s]=value,a
                if value==dp[s]: break
        dp[s]=best
    def read(s):
        if cut[s]:
            return [read(cut[s]),read(s^cut[s])]
        return s.bit_length()-1
    return dict(width=dp[-1],tree=read(N-1))

def cost_tables(tables):
    """Independent enumerator for arbitrary finite discrete outputs.
    Suitable for small n. Compare complete residual truth tables, including
    all-zero rows. The selector is not a data leaf."""
    N=len(tables[0])
    ensure(N>=4 and N&(N-1)==0 and all(len(t)==N for t in tables))
    @lru_cache(None)
    def subs(s):
        if not s:return (0,)
        bit=s&-s
        old=subs(s^bit)
        return old+tuple(bit+x for x in old)
    separate=[[0]*N for _ in tables]
    late=[0]*N
    for s in range(1,N-1):
        ext=subs(N-1-s)
        sig={tuple(tuple(tab[a|b] for b in ext) for tab in tables)
             for a in subs(s)}
        late[s]=bits(len(sig))
        for i,row in enumerate(separate):
            row[s]=bits(len({x[i] for x in sig}))
    return separate,late

def report(separate,late):
    fixed=[max(z) for z in zip(*separate)]
    return dict(early=[optimize(q) for q in separate],fixed=optimize(fixed),late=optimize(late))

def optimize_tables(tables):
    """Solve all three timing models for two or more complete truth tables."""
    return report(*cost_tables(tables))

def compile_tree(tables,tree):
    """Construct and verify the exact local messages for the given hierarchy.
    Inputs are bit positions. Records in postorder. Each merge is a small
    lookup table indexed by the two child labels. The final record decodes
    the selected outputs as a tuple. All-zero rows are legitimate data.
    Runtime is exponential in the number of inputs. For one known task pass
    [table]. For messages formed before the choice pass every table."""
    N=len(tables[0]); n=N.bit_length()-1
    ensure(1<<n==N and all(len(t)==N for t in tables))
    root=N-1
    ops=[]
    @lru_cache(None)
    def subsets(s):
        if s==0:return (0,)
        j=s&-s; v=subsets(s^j)
        return v+tuple(k|j for k in v)
    def build(part):
        if type(part) is int:
            ensure(0<=part<n)
            block=1<<part
        else:
            l,a,ca=build(part[0])
            r,b,cb=build(part[1])
            ensure((a&b)==0)
            block=a|b
        outside=subsets(root^block)
        ids={}
        code={}
        for u in subsets(block):
            sig=tuple(t[u|v] for t in tables for v in outside)
            code[u]=ids.setdefault(sig,len(ids))
        node={'positions':list(positions(block)),'bits':bits(len(ids)) if block!=root else 0}
        if type(part) is int:
            node.update(bit=part,emit=[code[0],code[block]])
        else:
            lut=[[None]*(1+max(cb.values())) for _ in range(1+max(ca.values()))]
            for u,label in code.items():
                i,j=ca[u&a],cb[u&b]
                ensure(lut[i][j] in (None,label))
                lut[i][j]=label
            node.update(left=l,right=r,merge=lut)
        if block==root:node['decode']=list(ids)
        ops.append(node)
        return len(ops)-1,block,code
    ensure(build(tree)[1]==root)
    for x in range(N):
        ensure(evaluate(ops,x)==tuple(t[x] for t in tables))
    return ops

def evaluate(ops,x):
    """Evaluate the compiled program. Each raw bit is inspected at most once."""
    values=[]
    for op in ops:
        if 'bit' in op:
            v=op['emit'][(x>>op['bit'])&1]
        else:
            v=op['merge'][values[op['left']]][values[op['right']]]
        values.append(v)
    return tuple(ops[-1]['decode'][values[-1]])

def programs(tables,solution):
    def make(tabs,tree):
        return compile_tree(tabs,tree)
    def peak(ops):return max(op['bits'] for op in ops)
    x=[make([t],z['tree']) for t,z in zip(tables,solution['early'])]
    y=[make([t],solution['fixed']['tree']) for t in tables]
    z=make(tables,solution['late']['tree'])
    ensure([peak(k) for k in x]==[a['width'] for a in solution['early']])
    ensure(max(map(peak,y))==solution['fixed']['width'])
    ensure(peak(z)==solution['late']['width'])
    return dict(early=x,fixed=y,late=z)

def grid(n):
    rows=[sum(1<<(i*n+j) for j in range(n)) for i in range(n)]
    cols=[sum(1<<(i*n+j) for i in range(n)) for j in range(n)]
    return [[int(all((v&line).bit_count()%2==0 for line in lines)) for v in range(1<<(n*n))]
            for lines in (rows,cols)]

def triples(n,order):
    ensure(sorted(order)==list(range(n)) and n%3==0)
    return [order[j:j+3] for j in range(0,n,3)]

def triplet_table(n,part):
    return [sum(((v>>b)&1) & ((v>>a)^(v>>c)) for a,b,c in part)%2 for v in range(1<<n)]

def neighbors(part,n):
    adj=[0]*n
    for a,b,c in part:
        adj[a]=adj[c]=1<<b
        adj[b]=(1<<a)|(1<<c)
    return adj

def labels(n,part):
    # For each subset of ones, encode the internal phase bit and all linear coefficients.
    adj=neighbors(part,n)
    t=[0]*(1<<n)
    for x in range(1,len(t)):
        j=x&-x
        p=adj[j.bit_length()-1]
        t[x]=t[x^j]^(p<<1)^((x&p).bit_count()&1)
    return t

def bond(signatures):
    """Exact rank of the concatenated, flagged amplitude matrix via a signed graph.
    Each row contains a signed pair of Walsh characters. Distinct characters
    are linearly independent on each flag sector. After changing exterior basis,
    each equation for the right kernel relates two scalars up to a sign.
    A consistent connected component contributes one free scalar."""
    g={}
    for l,r in signatures:
        u,v=l>>1,-1-(r>>1)
        flip=(l^r^1)&1
        g.setdefault(u,[]).append((v,flip))
        g.setdefault(v,[]).append((u,flip))
    mark={}; nullity=0
    for x in g:
        if x in mark: continue
        ok=True; mark[x]=0; stack=[x]
        while stack:
            u=stack.pop()
            for v,f in g[u]:
                pred=mark[u]^f
                if v not in mark: mark[v]=pred; stack.append(v)
                elif mark[v]!=pred: ok=False
        nullity+=int(ok)
    return len(g)-nullity

def gauss(rows,p=1000003):
    """Finite-field check only on six-bit matrices, whose minors
    are too small for a nonzero determinant to vanish mod p."""
    pivots={}
    for row in rows:
        r=list(row)
        for j in range(len(r)):
            if r[j]%p==0:continue
            if j in pivots:
                r=[(x-r[j]*y)%p for x,y in zip(r,pivots[j])]
            else:
                inv=pow(r[j],-1,p)
                pivots[j]=[(x*inv)%p for x in r]
                break
    return len(pivots)

def triple_run(n,order):
    P,Q=triples(n,list(range(n))),triples(n,order)
    N=1<<n
    a,b=labels(n,P),labels(n,Q)
    K,ttn,late=[0]*N,[0]*N,[0]*N
    sep=[[0]*N for _ in range(2)]
    if n<=9: tabs=[triplet_table(n,z) for z in (P,Q)]
    for s in range(1,N-1):
        t=N-1-s
        keep=(t<<1)|1
        sig=set()
        x=s
        while x:
            sig.add((a[x]&keep,b[x]&keep))
            x=(x-1)&s
        sig.add((0,0))
        ks=[]
        for i,part in enumerate((P,Q)):
            z={v[i] for v in sig}
            sep[i][s]=bits(len(z))
            count=sum(0<sum(s>>j&1 for j in triple)<3 for triple in part)
            ensure(len({v>>1 for v in z})==1<<count)
            ks.append(count)
        K[s]=max(ks)
        late[s]=bits(len(sig))
        ttn[s]=bond(sig)
        ensure(2**K[s]<=ttn[s]<=min(2**(K[s]+1),len(sig)))
        if n==6:
            M=[[1-2*tab[u|v] for tab in tabs for v in range(N) if v&t==v]
               for u in range(N) if u&s==u]
            # Rank at most 8 by the two three-bit components per sector.
            # Every nonzero minor needed has |det| <= 8^4 by Hadamard.
            ensure(gauss(M)==ttn[s])
    if n<=9: ensure((sep,late)==cost_tables(tabs))
    res=report(sep,late)
    res['K']=optimize(K)
    res['flag_bond']=optimize(ttn)
    res['flag_bond']['width']=max(2,res['flag_bond']['width'])
    res['partitions']=[P,Q]
    return res

def scores(r):
    d={k:v['width'] for k,v in r.items() if isinstance(v,dict)}
    return dict(early=max(x['width'] for x in r['early']),**d)

def certificate(n=6000):
    """Probability and error bounds for the two random partitions."""
    H=lambda a:-a*log2(a)-(1-a)*log2(1-a)
    alpha=1/20
    c=(H(1/3)-2*(H(alpha)+alpha*log2(3)))/3
    ensure(n>=300 and n%3==0)
    q=n//60+1
    return dict(n=n,exponent=c,bad_pair_probability_bound=(n+1)**2*2**(-n*c),
                minimum_K=q,minimum_90pct_bits=ceil(q+2*log2(.6)),
                log2_bond_min_for_90pct_squared_fidelity=q+log2(.8))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true')
    ap.add_argument('--json',action='store_true')
    ap.add_argument('--tables',help="input JSON file with complete truth tables")
    args=ap.parse_args()
    if args.tables:
        with open(args.tables,encoding='utf-8') as fp:
            tabs=json.load(fp)
        if not isinstance(tabs,list) or not tabs or not all(isinstance(t,list) and
                len(t)==len(tabs[0]) and len(t)>=4 and len(t)&(len(t)-1)==0
                and all(type(v) in (bool,int) for v in t) for t in tabs):
            ap.error('need integer tables of equal power-of-two length >= 4')
        sol=optimize_tables(tabs)
        print(json.dumps(dict(scores=scores(sol),solution=sol,programs=programs(tabs,sol)),indent=2))
        return
    records={}
    for n in (2,3):
        r=optimize_tables(grid(n))
        programs(grid(n),r)
        ensure(list(scores(r).values())==([1,2,2] if n==2 else [1,3,4]))
        records['grid'+str(n)]=r
    tests={'aligned9':list(range(9)),
           'six':[0,3,1,4,2,5], 'nine':[0,3,6,1,4,7,2,5,8],
           'twelve':[0,3,6,1,4,9,2,7,10,5,8,11]}
    if args.full: tests['fifteen']=[0,3,6,1,4,9,2,7,12,5,10,13,8,11,14]
    for desc,order in tests.items():
        records[desc]=triple_run(len(order),order)
        if len(order)<=9:
            programs([triplet_table(len(order),p) for p in records[desc]['partitions']],records[desc])
    if args.json:print(json.dumps(dict(models=records,certificate=certificate()),indent=2))
    else:
        for name,r in records.items():print(name,scores(r))
        print('Theorem estimates (not a simulated instance)',certificate())
        print('All checks passed.')
if __name__=='__main__':main()
