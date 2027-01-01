"""Symbolic entropy graph and exact binary composition checks. Standard Python 3.10+.

For each ordered vertex pair u->v, a weight (A,B) means h(A)-h(B),
with subsets stored as bit masks. A copy of that edge is a separate
I+E_uv task. Its nontrivial datum is the private bit of v demanded by u.
All other raw bits are already known to the readers who need them.
"""
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import product
from math import isclose, log2
from operator import xor


def bits(A):
    while A:
        yield A & -A
        A &= A-1


def graph(d):
    """The sign of t distinguishes a lower (+) from an upper (-) test."""
    if d < 2:
        raise ValueError("At least two variables are required.")
    full = (1 << d)-1
    tests = [t for A in range(1,full+1)
             for t in ((A,-A) if A.bit_count()>1 else (A,))]
    edges = {}

    def add(u,v,A,B=0):
        assert u != v and (u,v) not in edges and not (B & ~A)
        edges[u,v] = A,B

    add(('mix',0),('dist',0),full)
    for i in bits(full):
        add(('dist',0),('V',i),i)
    for t in tests:
        A = abs(t)
        i = A & -A
        U, D = ('U',t), ('D',t)
        add(D,U,full)
        add(U,('mix',0),full)
        for other in tests:
            if t != other:
                add(U,('D',other),full)
        add(('dist',0),D,full,A if t>0 else i)
        if t>0:
            for j in bits(A):
                add(('V',j),D,j)
        else:
            K, R, M, W = ('K',t), ('R',t), ('mask',t), ('W',t)
            add(R,K,i)
            add(K,M,i)
            add(K,D,i)
            add(('V',i),M,i)
            add(M,W,i)
            add(W,D,i)
            add(W,R,i)
            for j in bits(A ^ i):
                add(('V',j),R,j)
            add(('dist',0),R,A,A ^ i)
    L, m, r = full, len(tests), full-d
    assert len(edges) == m*m+2*m+1+d+d*L+7*r
    assert len(set().union(*edges)) == 2*m+4*r+d+2
    return edges


def tasks(edges):
    """Yield (edge, symbolic weight, matrix rows) in sorted vertex order."""
    labels = sorted(set().union(*edges))
    index = {v:j for j,v in enumerate(labels)}
    identity = [1 << j for j in range(len(labels))]
    for (u,v),weight in edges.items():
        matrix = identity.copy()
        matrix[index[u]] ^= 1 << index[v]
        yield (u,v),weight,tuple(matrix)


def capacities(edges,h):
    """h is a list h[0],...,h[2^d-1]. The empty set has value zero."""
    assert h[0]==0 and len(h)==1 << (len(h)-1).bit_length()
    assert all(h[A]>=h[A ^ i] for A in range(len(h)) for i in bits(A))
    return {edge:h[A]-h[B] for edge,(A,B) in edges.items()}


def feedback(edge):
    return (edge[0][0],edge[1][0]) in {('D','U'),('R','K')}


def basis(rows):
    """Return independent rows in input order, with a binary elimination table."""
    table, chosen = {}, []
    for row in rows:
        v, coeff = row, 1 << len(chosen)
        while v:
            p = v.bit_length()
            if p not in table:
                table[p] = v,coeff
                chosen.append(row)
                break
            b,c = table[p]
            v ^= b
            coeff ^= c
    return tuple(chosen),table


def apply(rows,word):
    # A word consists of linear forms. Each form is a mask of raw basis bits.
    return tuple(reduce(xor,(word[i.bit_length()-1] for i in bits(r)),0) for r in rows)


def recover(rows,received,targets):
    """Obtain the target linear forms using only the received values."""
    assert len(rows)==len(received)
    selected,pivots = basis(rows)
    known = tuple(received[rows.index(v)] for v in selected)
    recipe = []
    for v in targets:
        coeff = 0
        while v:
            b,c = pivots[v.bit_length()]
            v ^= b
            coeff ^= c
        recipe.append(coeff)
    return apply(recipe,known)


def sum_words(*words):
    assert words and len({len(w) for w in words})==1
    return tuple(reduce(xor,col) for col in zip(*words))


def check_linear(family):
    """family lists row masks for each V_i, spanning the ambient binary space."""
    d = len(family)
    V = {1 << j:basis(rows)[0] for j,rows in enumerate(family)}
    rows = [tuple(v for i in bits(A) for v in V[i]) for A in range(1 << d)]
    h = [len(basis(r)[0]) for r in rows]
    I = tuple(1 << j for j in range(h[-1]))
    assert all(0<v<1 << len(I) for v in rows[-1])
    edges = graph(d)
    size = capacities(edges,h)
    labels = sorted(set().union(*edges))
    index = {v:j for j,v in enumerate(labels)}
    for (u,v),weight,matrix in tasks(edges):
        diff = [(j,row ^ (1 << j)) for j,row in enumerate(matrix) if row != 1 << j]
        assert diff == [(index[u],1 << index[v])] and weight==edges[u,v]
    pred = defaultdict(list)
    for u,v in size:
        pred[v].append(u)

    def supplement(A):
        return basis(rows[A]+I)[0][h[A]:]

    def extra(A):
        i = A & -A
        return basis(rows[A ^ i]+V[i])[0][h[A ^ i]:]

    def local(u,v,inc):
        # No access to external raw values. inc is exactly the list of
        # messages entering u and v names the destination of this output.
        assert set(inc)==set(pred[u])
        kind,t = u
        if kind in ('U','V','K','W'):
            assert len(inc)==1
            return next(iter(inc.values()))
        if kind=='mix':
            return sum_words(*inc.values())
        if kind=='dist':
            dest,s = v
            A = abs(s)
            code = (V[s] if dest=='V' else extra(A) if dest=='R'
                    else supplement(A if s>0 else A & -A))
            return apply(code,inc['mix',0])
        A = abs(t)
        i = A & -A
        if kind=='mask':
            return sum_words(inc['V',i],inc['K',t])
        if kind=='R':
            received = tuple(x for j in bits(A ^ i) for x in inc['V',j])
            value = recover(rows[A ^ i]+extra(A),received+inc['dist',0],V[i])
            return sum_words(value,inc['W',t])
        assert kind=='D'
        if t>0:
            values = tuple(x for j in bits(A) for x in inc['V',j])
            B = A
        else:
            values = sum_words(inc['K',t],inc['W',t])
            B = i
        X = recover(rows[B]+supplement(B),values+inc['dist',0],I)
        return sum_words(X,*(word for (name,_),word in inc.items() if name=='U'))

    # Encode every independently variable bit by a different unit vector.
    # Thus a single symbolic run checks all basis inputs simultaneously.
    raw, width = {}, 0
    for edge,n in size.items():
        raw[edge] = tuple(1 << j for j in range(width,width+n))
        width += n

    @lru_cache(None)
    def code(u,v):
        if feedback((u,v)):
            return raw[u,v]
        word = local(u,v,{w:code(w,u) for w in pred[u]})
        assert len(word)==size[u,v]
        return word

    # The broadcast contains a residual only on nonfeedback edges.
    msg = {e:sum_words(raw[e],code(*e)) for e in size if not feedback(e)}
    for u,v in size:
        # Owner u sees its incoming raw data. Recover the corresponding
        # codeword inputs by removing the public residuals on these edges.
        inc = {w:(sum_words(raw[w,u],msg[w,u]) if (w,u) in msg else raw[w,u])
               for w in pred[u]}
        guess = local(u,v,inc)
        assert guess==code(u,v) and len(guess)==size[u,v]
        if feedback((u,v)):
            assert guess==raw[u,v]  # all U and K returns, including empty words
        else:
            guess = sum_words(guess,msg[u,v])
        assert guess==raw[u,v]      # supplies the extra summand in I+E_uv
    F = sum(n for e,n in size.items() if feedback(e))
    assert sum(map(len,msg.values()))==width-F
    print(f"d={d}, T={h[-1]}, vertices={len(pred)}, arcs={len(size)}, "
          f"positive={sum(n>0 for n in size.values())}, basis bits={width}, "
          f"feedback={F}, broadcast={width-F}")
    return h


def four_atoms():
    # A=C AND D, B=C OR D. For each fixed C or D, A or B is constant.
    atoms = [(c & d,c | d,c,d) for c,d in product((0,1),repeat=2)]
    def entropy(A):
        freq = Counter(tuple(row[j] for j in range(4) if A >> j & 1) for row in atoms)
        return sum(n/4*log2(4/n) for n in freq.values())
    h = [entropy(i) for i in range(16)]
    A,B,C,D = 1,2,4,8
    def info(x,y,z=0):
        return h[x|z]+h[y|z]-h[z]-h[x|y|z]
    terms = info(A,B,C),info(A,B,D),info(C,D),info(A,B)
    assert all(abs(x)<1e-12 for x in terms[:3])
    gap = sum(terms[:3])-terms[3]
    assert isclose(gap,1.5-2*(2-.75*log2(3))) and gap<0
    assert min(capacities(graph(4),h).values())>=0
    print(f"Four atoms: I(A;B|C)=I(A;B|D)=I(C;D)=0, Ingleton difference={gap:.12f} bits.")


def cycles():
    # On a directed cycle, any edge determines a consistent assignment.
    # A common prefix of min(c) bits achieves that bound. To broadcast,
    # send the tails and the successive prefix differences on a path.
    cases = 0
    for d in range(2,6):
        for c in product(range(3),repeat=d):
            k = min(c)
            mask = (1 << k)-1
            assert sum(x-k for x in c)+(d-1)*k==sum(c)-k
            fixed = 0
            for words in product(*(range(1 << x) for x in c)):
                fixed += all(words[i]==(words[i-1] & mask) for i in range(d))
                diffs = [(x^y)&mask for x,y in zip(words,words[1:])]
                for i in range(d):
                    prefix = words[i-1]&mask
                    prefix ^= diffs[i-1] if i else reduce(xor,diffs)
                    assert prefix | ((words[i] >> k) << k)==words[i]
            assert fixed==1 << k
            cases += 1
    print(f"Directed cycles: {cases} capacity lists, every assignment checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for d in range(2,7):
        graph(d)
    h = check_linear([(1,),(2,),(3,),(4,)])  # a, b, a+b, c
    assert h[7]==2 and h[15]==3
    check_linear([(1,2),(3,4),(4,),()])        # unequal sizes, dependent and empty rows
    four_atoms()
    cycles()
    print("All composition checks passed.")
