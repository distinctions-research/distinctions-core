"""Verify the one-factor hypotheses of §20. Keep geomcheck.py alongside this file."""
from geomcheck import encode,rooted,between,tables
from itertools import product
from functools import lru_cache

def guarded(Y,a,v,rivals):
    rivals=tuple(sorted(rivals))
    if len(rivals)==1:
        rivals*=2
    d=max(Y).bit_length()
    g=1
    f={0:a}
    nextbit=1
    def add(parent,gate,omit=True):
        nonlocal nextbit
        code={b:g|parent|(1<<nextbit)|((gate^b)<<(nextbit+1)) for b in Y}
        nextbit+=d+1
        f.update((z,b) for b,z in code.items() if not omit or b!=v)
        return code
    def merge(u,w):
        nonlocal nextbit
        z=u|w|(1<<nextbit)
        nextbit+=1
        f[z]=v
        return z
    C=[]
    B=[]
    for b in rivals:
        i=add(0,a)
        C.append(i)
        B.append(add(i[b],b))
    # All original branch bits
    A=((1<<nextbit)-1)^g
    P={y:A for y in Y if between(a,y,v) and y!=a}
    def bridge(x,omit):
        D=add(x,f[x],omit)
        F=add(D[a],a,omit)
        for w in P:
            P[w]|=F[w]&~(x|g)
        return D,F
    merged=[]
    for i in range(len(C)):
        w=B[(i+1)%len(C)][v]
        merged.append(merge(C[i][v],w))
        for Q in (C[i],B[i]):
            for h in Y-{v}:
                D,F=bridge(Q[h],True)
                merged.append(merge(D[v],w))
                z=merge(F[v],w)
                P[v]|=z&~(F[v]|w)   # private bit of the merged F endpoint
                merged.append(z)
    for z in merged:
        _,last=bridge(z,False)
    for w,t in P.items():
        assert not t&g and t not in f
        f[t]=w
    return f,last


def check(Y,a,v,rivals):
    boxes,ex=tables(Y)
    P=boxes[a,v]
    f,last=guarded(Y,a,v,rivals)
    W=list(f)
    fibers={b:sum(1<<i for i,x in enumerate(W) if f[x]==b) for b in Y}
    gs=sum(1<<i for i,x in enumerate(W) if x&1)
    allbits=(1<<len(W))-1
    # Detailed masks of legal words in intervals.
    n=max(W).bit_length()
    bitmask=[sum(1<<i for i,x in enumerate(W) if x>>j&1) for j in range(n)]
    @lru_cache(None)
    def excluded(i,j):
        if i>=j:
            return 0
        if i+1==j:
            return bitmask[i]
        k=(i+j)//2
        return excluded(i,k)|excluded(k,j)
    def interval(x,z):
        fixed=x&z
        M=allbits
        while fixed:
            low=fixed&-fixed
            M&=bitmask[low.bit_length()-1]
            fixed^=low
        free=x|z
        i=0
        while free:
            low=free&-free
            j=low.bit_length()-1
            M&=~excluded(i,j)
            free^=low
            i=j+1
        return M&~excluded(i,n)
    # Compare interval images, avoiding enumeration of all goals.
    inv=set()
    root_guarded=set()
    achieved={x:{f[x]} for x in W}
    for i,x in enumerate(W):
        for z in W[i+1:]:
            I=interval(x,z)
            S={b for b,F in fibers.items() if F&I}
            need=boxes[f[x],f[z]]
            if (x|z)&1:
                G={b for b,F in fibers.items() if F&I&gs}
                assert G>=need,('coverage',W.index(x),W.index(z),need-G)
            else:
                assert S==need
            if S==need:
                if not x&1 or z&1:
                    achieved[x].add(f[z])
                if not z&1 or x&1:
                    achieved[z].add(f[x])
                if not x and z&1:
                    root_guarded.add(f[z])
            if not x and f[z]==v and z&1:
                assert (G-P)&rivals
                if len(S-P)==1:
                    inv.update(S-P)
    assert inv==rivals
    assert root_guarded==Y-{v}
    for x in W:
        assert achieved[x]==Y,('attainment',W.index(x),Y-achieved[x])
        if x and not x&1:
            for y in Y-P:
                I=interval(x,last[y])
                assert {b for b,F in fibers.items() if F&I}==boxes[f[x],y]
    return len(W),n

def examples(n):
    for blocks in rooted(n):
        Y,adj=encode(n,blocks)
        boxes,ex=tables(Y)
        K,a,v=max((len(ex(a,v)),a,v) for a,v in product(Y,repeat=2)
                  if all(v not in boxes[i,j] for i,j in product(Y-{v},repeat=2)))
        rivals={next(iter(E)) for E in ex(a,v)}
        yield Y,a,v,rivals

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    tested=intervals=0
    for n in range(3,6):
        for i,(Y,a,v,rivals) in enumerate(examples(n)):
            if n==5 and i not in (0,1,7,11,18,59):
                continue
            size,bits=check(Y,a,v,rivals)
            print(f"{n} vertices, history {i}, K={len(rivals)}, {size} words, {bits} bits.")
            tested+=1
            intervals+=size*(size-1)//2
    print(f"Passed {tested} growth histories, {intervals:,} unordered pairs of distinct detailed words.")
