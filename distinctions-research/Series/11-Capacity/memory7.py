"""Exact finite checks of causal memory and delayed cycles. Python 3.10+.

Inputs are jobs (requesting reader, release tick, deadline tick), all zero-based.
S[v][t] and M[t] give memory from t to t+1. Use Python with assertions.
"""
from heapq import heappop, heappush
from itertools import product, combinations
from random import Random


def solve(J,S,M):
    """Shortest path and rank groups, with a check of the sender shortcut."""
    k=len(S)
    rows=[sorted((j for j,a in enumerate(J) if a[0]==i),key=J.__getitem__) for i in range(k)]
    if not all(rows):return []
    assert all(J[a][2]<=J[b][2] for row in rows for a,b in zip(row,row[1:]))
    chains=[]; edges=[[],[]]
    def arc(a,b,c,tag='',time=None):
        edges[a].append((b,c,tag,time))
    for row in rows:
        h=len(edges)
        line=[0,*range(h,h+len(row)-1),1]
        chains.append(line)
        edges.extend([] for j in row[1:])
        for a,b in zip(line,line[1:]):
            arc(a,b,1);arc(b,a,0)
    def at(i,t,slot):
        return chains[i][sum(J[j][slot]<=t for j in rows[i])]
    for t in range(len(M)+1):
        cur=[at(i,t,1) for i in range(k)]
        for i,v in enumerate(cur):
            arc(cur[i-1],at(i,t,2),0,'d',t)
            if t<len(M):
                arc(v,cur[i-1],S[i][t],'r',t)
                for x in set(cur):arc(v,x,M[t],'s',t)
    best=[(float('inf'),0)]*len(edges);best[0]=(0,0)
    parent={}; queue=[(0,0,0)]
    while queue:
        d,l,u=heappop(queue)
        if best[u]!=(d,l):continue
        for v,c,tag,t in edges[u]:
            w=(d+c,l+1)
            if w<best[v]:
                best[v]=w;parent[v]=(u,tag,t);heappush(queue,(*w,v))
    path=[];v=1
    while v:
        u,tag,t=parent[v];path.append((u,v,tag,t));v=u
    path.reverse()
    for p,(u,v,tag,t) in enumerate(path):
        if tag=='s':
            for a,b,x,y in path[:p]:
                assert all(a!=at(i,t,1) for i in range(k))
                assert x not in ('s','r') or y<t
    selected=[[j for j,a,b in zip(row,line,line[1:]) if best[a][0]<best[b][0]]
              for row,line in zip(rows,chains)]
    assert all(len(v)==best[1][0] for v in selected)
    return list(zip(*selected))


def verify(groups,J,S,M):
    """Check code symbolically on a binary basis, counting both kinds of state."""
    used=set()
    sender=[0]*len(M);reader=[[0]*len(M) for _ in S]
    for g in groups:
        assert not used.intersection(g)
        used.update(g)
        a=min(g,key=lambda j:J[j][1])
        for t in range(J[a][1],max(J[j][1] for j in g)):sender[t]+=1
        diff={j:(1<<j)^(1<<a) for j in g}
        assert diff[a]==0
        for i,j in enumerate(g):
            prev=g[i-1]
            assert J[j][0]==i
            answer=max(J[prev][1],J[j][1])
            assert answer<=J[j][2]
            assert (1<<prev)^diff[prev]^diff[j]==1<<j
            for t in range(J[prev][1],answer):reader[i][t]+=1
    for a,b in zip([sender]+reader,[M]+S):
        assert all(x<=y for x,y in zip(a,b))


def brute(J,S,M):
    """All tuples of one job per type, without the rank restriction."""
    k=len(S);candidates=[]
    for g in product(*[[j for j,x in enumerate(J) if x[0]==i] for i in range(k)]):
        R=[J[j][1] for j in g]
        if any(R[i-1]>J[j][2] for i,j in enumerate(g)):continue
        slots=[(k,t) for t in range(min(R),max(R))]
        slots+=[(i,t) for i in range(k) for t in range(R[i-1],R[i])]
        candidates.append((set(g),slots))
    free=[row[:] for row in S+[M]]
    def pack(start,used):
        ans=0
        for p in range(start,len(candidates)):
            bits,slots=candidates[p]
            if used&bits or any(free[i][t]==0 for i,t in slots):continue
            for i,t in slots:free[i][t]-=1
            ans=max(ans,1+pack(p+1,used|bits))
            for i,t in slots:free[i][t]+=1
        return ans
    return pack(0,set())


def trial(J,S,M):
    groups=solve(J,S,M);verify(groups,J,S,M)
    assert len(groups)==brute(J,S,M)
    return len(groups)


def fixed():
    count=0
    for k in (2,3):
        for n in range(k,6):
            for order in product(range(k),repeat=n):
                if len(set(order))!=k:continue
                for L in (0,1,2):
                    J=[(i,t,t+L) for t,i in enumerate(order)]
                    for limits in product(range(2),repeat=k+1):
                        M=[limits[-1]]*(n+L-1)
                        S=[[s]*len(M) for s in limits[:-1]]
                        trial(J,S,M);count+=1
    print('Exhaustive fixed-memory schedules:',count)


def variable():
    rng=Random(8301)
    for n in range(3000):
        k=rng.randrange(2,5)
        J=[];free=9
        for i in range(k):
            m=rng.randint(1,min(4,free-(k-i-1)));free-=m
            d=0
            for r in sorted(rng.choices(range(6),k=m)):
                d=max(r+rng.randrange(4),d)
                J.append((i,r,d))
        rng.shuffle(J)
        M=[rng.randrange(4) for t in range(8)]
        S=[[rng.randrange(4) for t in M] for _ in range(k)]
        trial(J,S,M)
    print('Varying memory, releases, and deadlines:',n+1)


def example():
    count=0
    for n in range(1,11):
        for L in range(n+1):
            J=[(int(t>=n),t,t+L) for t in range(2*n)]
            for s,m in product(range(5),repeat=2):
                M=[m]*(2*n+L-1)
                S=[[0]*len(M),[s]*len(M)]
                g=solve(J,S,M);verify(g,J,S,M)
                assert len(g)==min(s,m,L,n)
                count+=1
    print('Two-block examples:',count)


def prefix():
    # Two exchange bits in each group. The two readers have one state bit each.
    # Output and state tables use the full local input pair (old state, new bit).
    # A fixed broadcast has already been absorbed into all the tables.
    rng=Random(671)
    attained=False
    for _ in range(200):
        width=5
        tab=[[rng.randrange(256) for i in range(2)] for t in range(width)]
        if not _:tab=[[0b01000100,0b01000100] for t in range(width)]
        good={()}
        for pair in tab:
            prefixes=set()
            for p in good:
                state=p[-2:] if p else (0,0)
                for x in product(range(2),repeat=2):
                    out=[(pair[i]>>(2*(x[i]+2*state[i])))&3 for i in range(2)]
                    if all((out[i]&1)==x[1-i] for i in range(2)):
                        prefixes.add(p+x+tuple(v>>1 for v in out))
            assert len(prefixes)<=2*len(good)
            good=prefixes
        attained |= len(good)==2**width
    assert attained
    print('Stateful transcript trees checked:',_+1)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions.')
    prefix();fixed();variable();example()
