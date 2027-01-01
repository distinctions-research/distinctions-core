"""Finite checks for §§15–19. Integer masks represent legal Boolean words."""
from itertools import combinations, product
from functools import lru_cache


def between(x, t, z):
    return ((x ^ t) & ~(x ^ z)) == 0


def tables(Y):
    boxes = {(a,v): frozenset(t for t in Y if between(a,t,v))
             for a in Y for v in Y}
    def close(C):
        C=set(C)
        while True:
            n=len(C)
            for p,q in combinations(C,2):
                C.update(boxes[p,q])
            if len(C)==n:
                return frozenset(C)
    @lru_cache(None)
    def extensions(a,v):
        beyond = Y-{v}
        U = {t for t in beyond if v in boxes[a,t]}
        I = boxes[a,v]
        E = {close(I|{b}) for b in Y-I}
        return [J-I for J in E if not J&U and not any(H<J for H in E)]
    return boxes,extensions


def check_negative(m):
    p=1<<m
    z=p
    Y=set(range(p))|{p}|set(range(3*p,3*p+p//2))
    boxes,ex=tables(Y)
    assert len(ex(0,z))==m
    failures=0
    for a in Y:
        for v in Y:
            if v!=z:
                assert len(ex(a,v))<=1
            if a!=z and v==z:
                y=3*p if a<p else 0
                assert z in boxes[a,y]
                assert not any(J<=boxes[a,y] for J in ex(a,v))
            failures+=len(ex(a,v))>1
    return len(Y),failures


def rooted(n,blocks=(),old=1):
    # All growth histories that add vertices in increasing order.
    if old==n:
        yield blocks
    else:
        for a in range(old):
            for q in range(old+1,n+1):
                yield from rooted(n,blocks+((a,*range(old,q)),),q)


def encode(n,blocks):
    # One-hot clique coordinates. New vertices inherit all old projections
    # of their attachment. All old vertices point into the new first slot.
    states=[0]
    off=0
    for block in blocks:
        origin=states[block[0]]
        states=[u|(1<<off) for u in states]
        states.extend(origin|(1<<(off+i)) for i in range(1,len(block)))
        off+=len(block)
    assert len(set(states))==n
    adj={v:set() for v in states}
    for block in blocks:
        for i,j in combinations(block,2):
            adj[states[i]].add(states[j])
            adj[states[j]].add(states[i])
    return set(states),adj


def glued(Y,a,v,rivals):
    d=max(Y).bit_length()
    off=0
    f={0:a}
    def add(parent,gate):
        nonlocal off
        code={b:parent|(1<<off)|((b^gate)<<(off+1)) for b in Y}
        off+=d+1
        f.update((z,b) for b,z in code.items() if b!=v)
        return code
    clean,detour=[],[]
    for b in rivals:
        C=add(0,a)
        B=add(C[b],b)
        clean.append(C[v])
        detour.append(B[v])
    for i,u in enumerate(clean):
        f[u|detour[(i+1)%len(rivals)]|(1<<(off+i))]=v
    return f


def check_positive(n,blocks):
    Y,adj=encode(n,blocks)
    boxes,ex=tables(Y)
    K=0
    best=-1
    for a in Y:
        for v in Y-{a}:
            path=boxes[a,v]
            rivals=set().union(*(adj[p] for p in path-{v}))-path
            assert {frozenset([b]) for b in rivals}==set(ex(a,v))
            terminal=all(v not in boxes[h,j] for h,j in combinations(Y-{v},2))
            K=max(K,len(rivals))
            if terminal and len(rivals)>=best:
                best=len(rivals)
                pick=(a,v,rivals)
    assert best==K
    if K<2:
        return 0
    a,v,rivals=pick
    f=glued(Y,a,v,rivals)
    fiber={b:{z for z in f if f[z]==b} for b in Y}
    for x in f:
        early={z:{f[t] for t in f if t!=z and between(x,t,z)} for z in f}
        for b in Y:
            required=boxes[f[x],b]-{b}
            assert all(required<=early[z] for z in fiber[b])
            extra={frozenset(early[z]-required) for z in fiber[b] if b not in early[z]}
            if (x,b)==(0,v):
                assert extra=={frozenset([i]) for i in rivals}
            else:
                assert frozenset() in extra
    return 1


def axis(h):
    # Two ordinary states, two sets of marked states, optional negative tails.
    out={0:0,63:1}
    for j in range(2):
        a=4<<(2*j)
        out[64+(1<<j)]=0
        for s in range(1,h+1):
            out[64+(1<<j)+a+128*((1<<(s-1))-1)]=-s
        out[64+3+a]=0
        out[64+3+3*a]=1
    return out


def check_axis(h):
    f=axis(h)
    def interval(x,z):
        return {t for t in f if between(x,t,z)}
    def span(u,v):
        return set(range(min(u,v),max(u,v)+1))
    guarded=set(f)-{0,63}
    for x,z in product(f,repeat=2):
        I=interval(x,z)
        if x in guarded or z in guarded:
            I&=guarded
        assert {f[w] for w in I}>=span(f[x],f[z])
    for x,v in product(f,set(f.values())):
        allowed=guarded if x in guarded else set(f)
        assert any(f[z]==v and {f[t] for t in interval(x,z)}==span(f[x],v)
                   for z in allowed)


def check_grid(hs):
    # Build the full restricted product. Precompute intervals as bit masks.
    factors=[axis(h) for h in hs]
    d=len(hs)
    X=[x for x in product(*factors) if not any(x) or any(u>=64 for u in x)]
    label=[tuple(f[t] for f,t in zip(factors,x)) for x in X]
    Y=set(product(*(range(-h,2) for h in hs)))
    assert Y==set(label)
    fibers={v:sum(1<<j for j,t in enumerate(label) if t==v) for v in Y}
    def inbox(a,b,v):
        return all(min(i,k)<=j<=max(i,k) for i,j,k in zip(a,b,v))
    boxes={(a,v):{b for b in Y if inbox(a,b,v)} for a in Y for v in Y}
    masks=[{(p,q):sum(1<<j for j,y in enumerate(X) if between(p,y[i],q))
            for p,q in product(f,repeat=2)} for i,f in enumerate(factors)]
    goal=(1,)*d
    rivals={tuple(-int(i==j) for j in range(d)) for i in range(d)}
    single=[]
    for x,a in zip(X,label):
        reached=set()
        for z,v in zip(X,label):
            I=(1<<len(X))-1
            for i in range(d):
                I&=masks[i][x[i],z[i]]
            projection={y for y,F in fibers.items() if I&F}
            assert boxes[a,v]<=projection
            extra=projection-boxes[a,v]
            if not extra:
                reached.add(v)
            if not any(x) and v==goal:
                assert rivals & extra
                if sum(p>=64 for p in z)==1:
                    i=next(i for i,p in enumerate(z) if p>=64)
                    assert {b for b in Y if b[i]==-1 and min(b)>=-1
                            and sum(k<0 for k in b)==1}==extra
                    single.append(frozenset(extra))
        assert reached==(Y if any(x) else Y-{goal})
    assert len(set(single))==d
    assert all(not I&J for I,J in combinations(set(single),2))
    print(f"Grid {hs}: {len(X)} detailed states, {len(Y)} labels, {len(X)**2} ordered intervals.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for m in range(2,5):
        y,s=check_negative(m)
        print(f"Sleeve m={m}: {y} legal states, {s} intervals with k>1, all ruled out by propagation.")
    for n in range(3,7):
        vals=[check_positive(n,H) for H in rooted(n)]
        print(f"Block graphs n={n}: {len(vals)} growth histories, {sum(vals)} glued examples with K>=2.")
    for h in range(1,9):
        check_axis(h)
    print("Scalar checks passed for all h=1,...,8.")
    for hs in ((1,1),(2,3),(1,1,1)):
        check_grid(hs)
    print("All legal-space checks passed.")
