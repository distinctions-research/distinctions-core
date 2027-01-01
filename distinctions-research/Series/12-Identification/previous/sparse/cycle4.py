"""Independent finite checks for §§13–15.1. Python 3.10+, no packages.

A word of linear forms is a tuple of integers. Each integer is the mask of
coefficients of one output bit on ALL input bits. Comparing two words tests
the formulas simultaneously on every unit vector of the full input space.
"""
from functools import lru_cache
from itertools import product


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            h = row.bit_length()-1
            if h not in pivots:
                pivots[h] = row
                break
            row ^= pivots[h]
    return len(pivots)


def add(*words):
    ans = list(words[0])
    for w in words[1:]:
        for i, bit in enumerate(w):
            ans[i] ^= bit
    return tuple(ans)


def unit_words(names,n):
    return {name: tuple(1 << (j*n+i) for i in range(n))
            for j,name in enumerate(names)}


def decomposition(gens, batch):
    @lru_cache(None)
    def solve(t):
        if not any(t):
            return [0]*len(gens)
        for j,g in enumerate(gens):
            rest = tuple(a-b for a,b in zip(t,g))
            if min(rest) < 0:
                continue
            found = solve(rest)
            if found is not None:
                return [x+(i==j) for i,x in enumerate(found)]
        return None
    return solve(batch)


def circuit(gens, colored):
    """Generate the gates and required final zero sums."""
    first = {}
    colors = []
    for group in gens:
        f = len(colors)
        for color,num in enumerate(group):
            for _ in range(num):
                first[len(colors)] = f
                colors.append(color)
    L = len(colors)
    k = len(gens)
    ops = [('P',i) for i in first]
    for i,f in first.items():
        if i != f:
            ops.extend([('X',i), ('Y',i)])
    gates,checks = [],[]

    def call(op,*args):
        out = ('z',len(gates))
        gates.append((op,args,out))
        return out

    def require(*args,skip=None):
        checks.append((args,skip))

    initial = {op:call(op,'a') for op in ops}
    P = [initial['P',i] for i in first]
    for i,f in first.items():
        require(call(('P',i),P[i]),P[i])
        if i:
            require(call(('P',i),*P[:i]))
        if i != f:
            require(call(('X',i),initial['Y',i]),P[i])
            require(call(('Y',i),initial['X',i]),P[f])
        if colored:
            require(P[i],skip=colors[i])
    require(*P,'a')
    assert len(ops)==3*L-2*k
    assert len(gates)==7*L-4*k-1
    assert len(checks)==4*L-2*k+colored*L
    return first, colors, ops, gates, checks


def compile_task(ops,gates,checks):
    # Requests below omit the owner's known bit.
    regs, side, wiring = [], {}, []
    for op in ops:
        b,v = ('b',op), ('v',op)
        regs.extend((b,v))
        side[b] = (v,)
        wiring.append(((b,'b'),None))
    for j,(op,args,z) in enumerate(gates):
        s,w = ('s',j), ('w',j)
        regs.extend((s,w,z))
        side[s] = (z,)
        side[w] = (z,('v',op))
        wiring.extend([((s,*args),None), ((w,*args,'b'),None)])
    tests = {('d',j): check for j,check in enumerate(wiring+checks)}
    names = ['a','b']+regs+list(tests)
    assert len(set(names))==len(names)==2+len(regs)+len(ops)+2*len(gates)+len(checks)
    assert len(regs)==2*len(ops)+3*len(gates)
    return names,regs,side,tests


def make_ops(gens,batch,first,colors):
    sol = decomposition(gens,batch)
    n = sum(batch)
    if sol is None:
        assert len(batch)==1
        m = gens[0][0]
        q,r = divmod(n,m)
        sizes = [q+(i<r) if i<m else 0 for i in first]
    else:
        sizes = [v for v,g in zip(sol,gens) for _ in range(sum(g))]
    cursor = [sum(batch[:j]) for j in range(len(batch))]
    slots = []
    for size,c in zip(sizes,colors):
        slots.append(list(range(cursor[c],cursor[c]+size)))
        cursor[c] += size
    assert sorted(t for slot in slots for t in slot)==list(range(n))
    maps = {}
    for i,f in first.items():
        maps['P',i] = dict(zip(slots[i],slots[i]))
        if i!=f:
            maps['X',i] = dict(zip(slots[i],slots[f]))
            maps['Y',i] = dict(zip(slots[f],slots[i]))

    def apply(op,w):
        v = [0]*n
        for dst,src in maps[op].items():
            v[dst] = w[src]
        return tuple(v)
    return apply, sol is None


def verify(gens,batch):
    n = sum(batch)
    first,colors,ops,gates,checks = circuit(gens,len(batch)>1)
    names,regs,side,tests = compile_task(ops,gates,checks)
    pos = {key:i for i,key in enumerate(names)}
    for c in range(len(batch)):
        rows = []
        for key in names:
            args,skip = tests.get(key,(side.get(key,()),None))
            row = 1<<pos[key]
            if c!=skip:
                for u in args:
                    row ^= 1 << pos[u]
            rows.append(row)
        assert rank(rows)==len(names)
    apply,defect = make_ops(gens,batch,first,colors)
    types = [j for j,count in enumerate(batch) for _ in range(count)]
    raw = unit_words(names,n)
    zero = (0,)*n
    ideal = {key:raw[key] for key in names if key not in regs}
    for op in ops:
        ideal['b',op] = raw['b']
        ideal['v',op] = apply(op,raw['b'])
    for j,(op,args,z) in enumerate(gates):
        t = add(*(ideal[h] for h in args))
        ideal['s',j] = t
        ideal['w',j] = add(t,raw['b'])
        ideal[z] = apply(op,t)
    deviation = {key:add(raw[key],ideal[key]) if key in regs else zero for key in names}
    assert rank(bit for key in regs for bit in deviation[key])==len(regs)*n
    for key,args in side.items():
        op = key[1] if key[0]=='b' else gates[key[1]][0]
        prediction = apply(op,add(raw[key],deviation[key]))
        received = add(prediction,*(deviation[x] for x in args))
        assert received==add(*(raw[x] for x in args))
    residuals = []
    for args,skip in tests.values():
        def check(source):
            values = add(*(source[h] for h in args))
            return tuple(bit if typ!=skip else 0 for bit,typ in zip(values,types))
        target = check(raw)
        correction = check(deviation)
        need = check(ideal)
        residuals.extend(need)
        assert target==add(correction,need)
    assert rank(residuals)==int(defect)
    return len(names),len(regs),int(defect),len(names)*n


def small_edge_bound(p,q):
    # At one fixed message u=f(a). For each c choose the best fixed
    # u_A. Given u, the second reader must guess the most frequent a_A.
    n = p+q
    best = 0
    for table in product(range(1<<n),repeat=1<<n):
        counts = [[0]*(1<<p) for _ in range(1<<n)]
        for a,u in enumerate(table):
            counts[u][a% (1<<p)] += 1
        for forced in range(1<<p):
            best = max(best,sum(max(counts[u]) for u in range(forced,1<<n,1<<p)))
    assert best==1<<(q+min(p,q))
    assert (best << (n+max(2*p,n)))==1<<(3*n)


def edge(p,q):
    n = p+q
    raw = unit_words('auc',n)
    a,u = raw['a'],raw['u']
    k = min(p,q)
    matched = add(u[p:p+k],a[:k])
    msg = u[:p]+matched+u[p+k:]+a[k:p]
    assert len(msg)==max(2*p,n)
    at_a = msg[:p]+add(msg[p:p+k],a[:k])+msg[p+k:p+q]
    at_u = add(msg[p:p+k],u[p:p+k])+msg[p+q:]
    assert at_a==u and at_u==a[:p] and msg[:p]==u[:p]
    return len(msg)



def verify_cycle(counts):
    """Compile every task in a directed cycle and check its whole protocol."""
    m,n = len(counts),sum(counts)
    types = [i for i,x in enumerate(counts) for _ in range(x)]
    actual = unit_words(range(3*m),n)
    sent = []
    # Position masks within each three-reader block, with the chosen diagonals.
    blocks = ((2,1,6),(3,2,4),(1,2,4))
    for h in range(m):
        rows = [mask << (3*i) for i in range(m)
                for mask in blocks[0 if h==i else 1 if h==(i+1)%m else 2]]
        assert rank(rows)==3*m
    for i in range(m):
        a,u,c = [actual[3*i+j] for j in range(3)]
        A = [j for j,t in enumerate(types) if t==i]
        B = [j for j,t in enumerate(types) if t==(i+1)%m]
        raw = (a,u,c)
        outputs = [list(word) for word in raw]
        for x in A:
            sent.append(u[x])
            outputs[0][x],outputs[2][x] = sent[-1],c[x]^sent[-1]
        for x,y in zip(A,B):
            sent.append(u[y]^a[x])
            outputs[0][y] = a[y]^a[x]^sent[-1]
            outputs[1][x] = u[y]^sent[-1]
        for x in A[len(B):]:
            sent.append(a[x])
            outputs[1][x] = sent[-1]
        for y in B[len(A):]:
            sent.append(u[y])
            outputs[0][y] = a[y]^sent[-1]
        for j,h in enumerate(types):
            matrix = blocks[0 if h==i else 1 if h==(i+1)%m else 2]
            for row,mask in enumerate(matrix):
                target = 0
                for t in range(3):
                    if mask >> t & 1:
                        target ^= raw[t][j]
                assert outputs[row][j] == target
    assert len(sent)==2*n+sum(abs(counts[i]-counts[(i+1)%m]) for i in range(m))//2
    return n*3*m


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    for periods in ((2,),(3,),(7,),(3,5)):
        gens = tuple((m,) for m in periods)
        records = [verify(gens,(n,)) for n in range(1,16)]
        d,N = records[0][:2]
        if len(periods)==1:
            assert (d,N)==(48*periods[0]-31,27*periods[0]-19)
        defects = [i for i,r in enumerate(records,1) if r[2]]
        if len(periods)==2:
            assert defects==[1,2,4,7]
        print(f'Generators {periods}, d={d}, N={N}, {sum(r[3] for r in records)} unit inputs, extra bit at {defects}.')
    typed = basis = 0
    for p,q in product(range(9),repeat=2):
        if p+q and p<=2*q and q<=2*p and (p+q)%3==0:
            d,N,k,total = verify(((2,1),(1,2)),(p,q))
            assert k==0
            typed += 1
            basis += total
        else:
            assert not (p+q) or decomposition(((2,1),(1,2)),(p,q)) is None
    print(f'Two-type example: {typed} positive attainable count vectors, {basis} unit inputs.')
    for n in (1,2):
        for p in range(n+1):
            small_edge_bound(p,n-p)
    for p,q in product(range(10),repeat=2):
        edge(p,q)
    walks = 0
    for m in range(2,6):
        for x in product(range(5),repeat=m):
            nxt = x[1:]+x[:1]
            assert sum(edge(i,j) for i,j in zip(x,nxt))==2*sum(x)+sum(abs(i-j) for i,j in zip(x,nxt))//2
            walks += 1
    print(f'Five one-message optimizations, 100 edge protocols and {walks} cycle count vectors passed.')
    total = sum(verify_cycle(x) for m in range(2,5) for x in product(range(3),repeat=m))
    print(f'Full cycle matrices and local decoding verified on {total} unit inputs across 117 count vectors.')
