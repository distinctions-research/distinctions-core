"""Finite checks for How many exchanges reveal a network? Standard Python 3.10+.
Bits and edges use zero-based indices. Graphs are local synthetic examples.
"""
from itertools import product, combinations_with_replacement
from random import Random
from collections import defaultdict, Counter

rng = Random(78204)

def rank(rows):
    piv = {}
    for x in rows:
        while x:
            j=x.bit_length()
            if j not in piv:
                piv[j]=x
                break
            x ^= piv[j]
    return len(piv)

def multicast():
    # Construct binary slot contents for prescribed path families.
    codes=shared=0
    for _ in range(1000):
        n=rng.randrange(3,10)
        m=rng.randrange(1,10)
        meetings=[rng.randrange(n) for i in range(m)]
        paths=[]
        slots=defaultdict(lambda:[[],[]])
        for b in range(2):
            for i,v in enumerate(meetings):
                path=[u for u in range(v) if rng.randrange(2)] + [v]
                paths.append(path)
                for x,y in zip(path,path[1:]):slots[x,y][b].append(i+m*b)
                slots[v,n+i][b].append(i+m*b)
        frontier=[1<<i for i in range(2*m)]
        local=[{1<<j for j,p in enumerate(paths) if p[0]==i} for i in range(n)]
        public=[]
        for x,y in sorted(slots):
            left,right=slots[x,y]
            for j in range(max(len(left),len(right))):
                use=left[j:j+1]+right[j:j+1]
                shared += len(use)==2 and y<n
                assert all(frontier[z] in local[x] for z in use)
                candidates=[frontier[z] for z in use]
                if len(use)==2:candidates.append(candidates[0]^candidates[1])
                for c in candidates:
                    new=list(frontier)
                    for z in use:new[z]=c
                    if all(rank([(u>>(b*m))&((1<<m)-1) for u in new[b*m:b*m+m]])==m for b in range(2)):
                        break
                else:raise AssertionError("no common vector")
                frontier=new
                if y<n:local[y].add(c)
                else:public.append(c)
        assert len(public)==m
        for shift in [0,m]:
            assert rank([(c>>shift)&((1<<m)-1) for c in public])==m
        codes+=1
    print(f"Binary slot construction: {codes} path families, {shared} shared private transmissions.")

def options(nodes,edges,sites):
    # Enumerate ALL directed paths to every meeting, tracking positive-price edges.
    out=defaultdict(list)
    for x,y,c in edges:out[x].append((y,c))
    def reach(i):
        R=defaultdict(set)
        todo=[(i,0)]
        while todo:
            u,s=todo.pop()
            if s in R[u]:continue
            R[u].add(s)
            for v,c in out[u]:todo.append((v,s|c))
        return R
    R=[reach(i) for i in sites]
    def meet(i,j):
        P={(a,b) for k in R[i].keys()&R[j].keys() for a in R[i][k] for b in R[j][k]}
        return tuple(sorted((a,b) for a,b in P if not any(
            (a,b)!=(c,d) and a&c==c and b&d==d for c,d in P)))
    assert all(len(U)<=nodes for U in R)
    return {(i,j):meet(i,j) for i in range(len(sites)) for j in range(len(sites))}

def plans(P,A,B):
    # Enumerate partial matching paths. Each item records cost-edge masks.
    if not A or not B:
        yield ()
        return
    yield from plans(P,A[1:],B)
    for k,b in enumerate(B):
        if k and B[k-1]==b:continue
        for arc in P[A[0],b]:
            for rest in plans(P,A[1:],B[:k]+B[k+1:]):
                yield (arc,)+rest

def bills(P,A,B,cost):
    W={}
    for opt in plans(P,A,B):
        m=len(opt)
        z=sum(v*max(sum(int(bool(a>>e&1)) for a,b in opt),
                    sum(int(bool(b>>e&1)) for a,b in opt)) for e,v in enumerate(cost))
        W[m]=min(z,W.get(m,z))
    return W

def cuts():
    # Exhaust all three-color cuts, and independently all integral path choices.
    for _ in range(300):
        n=rng.randrange(2,7)
        E=[(u,v) for u in range(n) for v in range(u+1,n) if rng.randrange(3)==0]
        q=[rng.randrange(3) for e in E]
        P=options(n,[(u,v,1<<i) for i,(u,v) in enumerate(E)],range(n))
        A,B=[tuple(sorted(rng.choices(range(n),k=3))) for j in range(2)]
        def cut(C):
            return (sum(C[i]!=1 for i in A)+sum(C[i]!=2 for i in B)
                    +sum(c for (x,y),c in zip(E,q) if C[x] and C[x]!=C[y]))
        def valid(X):
            return all(sum((p[b]>>i)&1 for p in X)<=c for i,c in enumerate(q) for b in [0,1])
        assert min(map(cut,product(range(3),repeat=n)))==max(
            len(X) for X in plans(P,A,B) if valid(X))
    print("Three-color cuts and integral path optima agree on 300 small acyclic networks.")

def chain(L,entrance):
    # vertices 0,1 = r,t. 2i,2i+1 = p_i,q_i. Private copies are distinct terminals.
    r,t=0,1
    p=lambda i:2*i
    q=lambda i:2*i+1
    n=2*L+2
    u=lambda i:n+2*(i-1)
    v=lambda i:u(i)+1
    end=lambda i:n+2*L+i
    edges=[(v(L),end(0),0),(t,end(0),0),(r,end(0),1<<L)]
    if entrance:edges.append((r,u(1),0))
    for i in range(1,L):edges.append((v(i),u(i+1),0))
    fresh=end(L)+1
    def free(a,b):
        nonlocal fresh
        edges.extend([(a,fresh,0),(b,fresh,0)])
        fresh+=1
    for i in range(1,L+1):
        edges.extend([(p(i),u(i),0),(u(i),v(i),1<<(i-1)),(v(i),end(i),0),(q(i),end(i),0)])
        for j in range(i+1,L+1):
            free(p(i),p(j));free(p(i),q(j))
        free(r,p(i));free(r,q(i));free(p(i),t)
    return options(fresh,edges,range(n))

def hierarchy():
    trials=seps=0
    for L in range(1,10):
        U=chain(L,True)
        V=chain(L,False)
        assert all(U[x]==V[x] for x in U if x not in [(0,1),(1,0)])
        for k in range(1,L+1):
            cost=[1]*L+[L-k+1]
            if L<=3:
                tests=[X for i in range(k+1) for X in combinations_with_replacement(range(2*L+2),i)]
                for A,B in combinations_with_replacement(tests,2):
                    if not ((0 in A and 1 in B) or (1 in A and 0 in B)):continue
                    assert bills(U,A,B,cost)==bills(V,A,B,cost)
                    trials+=1
            A=(0,)+tuple(2*i+1 for i in range(1,L+1))
            B=(1,)+tuple(2*i for i in range(1,L+1))
            # For large L only inspect the forced matching.
            for T,expected in [(U,L),(V,2*L-k+1)]:
                assert all(not T[A[i],B[0]] for i in range(1,L+1))
                assert all(not T[A[i],B[j]] for i in range(1,L+1) for j in range(i+1,L+1))
                assert all(T[A[i],B[i]]==((0,1<<(i-1)),) for i in range(1,L+1))
                assert min(L+(s>>L)*cost[L] for s,t in T[0,1])==expected
                if L<=4:assert bills(T,A,B,cost)[L+1]==expected
            seps+=1
    print(f"Chain hierarchy: {trials} small workloads involving the changed pair, {seps} separating examples.")

def trees():
    # Predict a fixed matching cost from branch heights of comparable paths.
    for _ in range(500):
        n=rng.randrange(4,20)
        paths=[[0]]
        for u in range(1,n):paths.append(paths[rng.randrange(u)]+[u])
        def branch(x,y):return max(set(paths[x])&set(paths[y]))
        M=[]
        for j in range(rng.randrange(1,12)):
            lo=rng.randrange(1,n)
            hi=rng.choice(paths[lo])
            M.append((hi,lo,rng.randrange(2)))
        def calc():
            c=[0]+[rng.randrange(5) for _ in range(1,n)]
            H=[sum(c[i] for i in p) for p in paths]
            direct=0
            for u in range(1,n):
                direct+=c[u]*max(sum(u in paths[y] and u not in paths[x] and z==b for x,y,z in M) for b in [0,1])
            W=0
            for s in range(max(H)):
                groups=[]
                for x,y,z in M:
                    if not H[x]<=s<H[y]:continue
                    for h,F in groups:
                        if H[branch(h,y)]>s:break
                    else:
                        F=[0,0]
                        groups.append((y,F))
                    F[z]+=1
                W+=sum(max(F) for h,F in groups)
            assert direct==W
            prices=[H[x]+H[y]-H[branch(x,y)] for x in range(n) for y in range(n)]
            return W,prices
        a,P=calc()
        b,Q=calc()
        assert abs(a-b)<=len(M)*10*max(abs(x-y) for x,y in zip(P,Q))
    print("Tree integral: 1000 weighted path plans, 500 comparisons with perturbed prices.")

if __name__=='__main__':
    if not __debug__:raise SystemExit("Run with Python assertions enabled.")
    multicast()
    cuts()
    hierarchy()
    trees()

def grid(m,k):
    from itertools import combinations
    edges=[]
    n=2*m
    for group in combinations(range(m),k):
        cell={}
        price=0
        for i in range(m):
            for j in range(i,m):
                cell[i,j]=n
                if i!=j:
                    edges.append((n,n+1,1<<price))
                    price+=1
                    n+=1
                n+=1
        for i in group:
            edges.extend([(i,cell[i,m-1],0),(m+i,cell[0,i],0)])
        for i in range(m):
            for j in range(i+1,m):
                edges.extend((cell[i,j]+1,d,0) for d in [cell[i+1,j],cell[i,j-1]])
    for i,j in combinations(range(m),2):
        for a,b in [(i,j),(m+i,m+j),(i,m+j)]:
            edges.extend([(a,n,0),(b,n,0)])
            n+=1
    # Project each copy onto identical edge labels. Every selected diagonal
    # must have exactly the row and column masks after this projection.
    P=options(n,edges,range(2*m))
    for i,j in product(range(2*m),repeat=2):
        if m<=i and j<m:continue
        if i<m<=j and i==j-m:
            (a,b),=P[i,j]
            assert a.bit_count()==m-1-i and b.bit_count()==i
            for r in range(i):
                assert (P[r,r+m][0][0]&b).bit_count()==1
        elif i<m<=j and i>j-m:assert not P[i,j]
        else:assert P[i,j]==((0,0),)
    # Independently optimize assignments of each diagonal to a named copy.
    compatible=[tuple(G for G in combinations(range(m),k) if i in G) for i in range(m)]
    a,r=divmod(m,k)
    expected=a*k*(k-1)+r*(r-1)
    def dfs(i,groups):
        if i==m:return sum(v*(v-1) for v in groups.values())
        best=0
        for g in compatible[i]:
            groups[g]+=1
            best=max(best,dfs(i+1,groups))
            groups[g]-=1
        return best
    if m<=5:assert dfs(0,Counter())==expected

if __name__=='__main__':
    for m in range(2,8):
        for k in range(1,m+1):grid(m,k)
    print("Triangular grids: checked 27 incidence and path systems, 14 exhaustive assignment optima.")

def sparse_graph(D,n):
    # random lifts of the D by D complete bipartite graph
    m=2*D*n
    slots=defaultdict(list)
    edges=[]
    v=3*m
    for i in range(D):
        for j in range(D):
            p=list(range(n));rng.shuffle(p)
            for u in range(n):
                if rng.random()<.14:continue
                a=i*n+u;b=(D+j)*n+p[u]
                slots[a].append((b,v));slots[b].append((a,v))
                edges.append((v,v+1,1<<((v-3*m)//2)));v+=2
    for a in range(m):
        i=a<m//2
        chain=sorted(slots[a],reverse=i)
        head=a if i else m+a
        edges.append((a+m if i else a,2*m+a,0))
        for _,link in chain:
            edges.append((head,link,0))
            head=link+1
        edges.append((head,2*m+a,0))
    out=defaultdict(list)
    for a,b,c in edges:out[a].append((b,c))
    def reachable(s):
        todo=[(s,0)];seen=defaultdict(set)
        while todo:
            a,w=todo.pop()
            if w in seen[a]:continue
            seen[a].add(w)
            todo.extend((b,w|c) for b,c in out[a])
        return seen
    R=list(map(reachable,range(2*m)))
    for a in range(m):
        mask=sum(1<<((v0-3*m)//2) for _,v0 in slots[a])
        assert R[a].keys()&R[m+a].keys()=={2*m+a}
        assert R[a][2*m+a]=={mask if a<m//2 else 0}
        assert R[m+a][2*m+a]=={0 if a<m//2 else mask}
        for b in range(a):assert not R[a].keys()&R[m+b].keys()
if __name__=='__main__':
    for D in range(2,6):
        for n in range(1,4):
            for _ in range(4):sparse_graph(D,n)
    print('48 sparse lifts. All forced paths and forbidden meetings checked.')

