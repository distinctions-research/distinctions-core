# From switches to procedures

*Two results prompted by the independent review of What can a distinction do? • 18 December 2026*

## Read this first

**A three-way abstraction can work where no single-bit merger can even begin.** Take a box of switches. A lamp outside the box must match at least one switch. Two questions give an exact description for every request expressible at that scale. Is anything on? Is everything on? The answers preserve which changes are minimal, including ties. The construction works for arbitrarily many switches.

**The geometry of possible answers also counts distinguishable procedures.** Give an observer the ability to insert operations into a procedure. Work on the part of the system whose updates are deterministic under every elementary setting. Each distinct procedure corresponds to a nested sequence of sets of possible states. The number of stable questions controls the growth rate. The allowed combinations of their answers determine the exact count at each size.

Both are mathematical deductions for review. The proof below assumes the definitions and finite setting of the first manuscript and restates the additional facts it uses. They have finite checks, no Lean certification and no priority claim. References to A3 and A4 refer to chapter 8 of the later integrated manuscript. The independent review used the earlier, shorter manuscript.

## 1. A positive answer to the reviewer's final challenge

A world consists of interior bits $s=(s_1,\ldots,s_d)$, $d\ge3$, and one exterior bit $e$. The sole rule is that some $s_i=e$. Equivalently, an all-zero interior forces zero outside, an all-one interior forces one, and a mixed interior permits either exterior.

From a start $x$, let $\Delta_x(y)$ denote the coordinates that differ at $y$. For any nonempty set of legal destinations $G$, keep all $y\in G$ for which no other destination changes a strict subset of $\Delta_x(y)$. Call this set $R(x,G)$. A change of one coordinate need not beat a change of two different coordinates. Only strict containment counts.

Write $A=\min_i s_i$ and $O=\max_i s_i$. Set $\pi(s,e)=(A,O,e)$. There are exactly four legal observable states.

| Label | Interior | Exterior | Code $(A,O,e)$ |
|---|---|---:|---|
| 0 | All zero | 0 | 000 |
| 1 | Mixed | 0 | 010 |
| 2 | Mixed | 1 | 011 |
| 3 | All one | 1 | 111 |

**Claim.** For every detailed start $x$ and every nonempty set $G$ of these four states,

$$
\pi R_X(x,\pi^{-1}G)=R_Y(\pi x,G).
$$

Here $X$ and $Y$ are the legal detailed and compressed spaces. Each outcome counts once irrespective of how many realizations it has.

**Why the code matters.** From all zero with the lamp off, offer either mixed with the lamp on or all one with the lamp on. In detail every way of turning everything on passes over a strictly smaller successful change. Turn on one switch and the lamp. The two-bit code captures this ordering. An indivisible three-valued category would treat both alternatives as changing the category and the lamp, producing a false tie.

**Proof.** The four states form a path in the displayed order. Each successive edge flips a different bit. If the start is offered it alone survives. Otherwise the first offered state on each side survives, since changed coordinates are nested in each direction and disjoint between directions.

Between two detailed points consider their box, the legal points matching every coordinate where the endpoints agree. It always contains a lift of every intermediate path state. For 0 to 2, take the destination's mixed switches with the original exterior. For 1 to 3, take the initial mixed switches with the final exterior. For 0 to 3, any mixed switches work with either exterior. Reverse directions use the same boxes. These are all nonadjacent pairs. Every offered intermediate therefore gives a strict improvement over every more distant destination in its direction.

Conversely, from any fixed start one can choose a destination lift whose box projects onto just the path segment. For unchanged interior type keep the switches fixed. From an extreme into mixed, change one switch. From mixed into an extreme, the opposite extreme cannot occur in the box because the endpoints share at least one switch value. Between extremes use the unique destination. In all cases the exterior is set to the requested endpoint. For a first offered label choose a minimal lift of it inside such a box. A strict improvement would be in the same box and would have to be another lift of that label, contradicting minimality. This proves both inclusions.

**Why the ordinary binary theorem cannot start.** Fix the exterior observer. Any block of two or more switches has three different sets of compatible surroundings. An all-zero block and an all-one block impose opposite requirements on the remaining switches when the lamp disagrees. A mixed block imposes neither. These three rows are distinct even when the block is the whole interior. Each singleton has two rows and cannot lose a bit. Thus no nontrivial one-row deletion or two-row replacement from T5 is available on the original internal coordinates. Neither a product nor a sequence of those moves can realize this compression there.

This qualification matters. We are allowed to *compute* AND and OR by ordinary Boolean circuits. We have ruled out a specific recursive method of discovering the compression. Also, the observer can request a goal expressed in $(A,O,e)$, but cannot individually address an erased switch. At an extreme there are $d$ equally minimal ways to reach mixed with the same lamp. The quotient does not select one of them. A unique nearest lift would be an unnecessarily strong requirement.

## 2. An exact count of open procedures

Let the full command set consist of both feasible settings of each primitive bit under the same minimal-change convention. A cut is **stable** when requesting either side has a unique minimal repair from every start. Remove constants, duplicate cuts and polarity copies. Let $m$ be the number of stable cuts. Project to their joint answers $Y$. Some answer patterns may be impossible.

We use two results from the subsequent work.

- A3 says every elementary command, including one targeting an unstable question, either retains each stable answer or sets it to a fixed value. The feasible stable patterns are determined by unary and binary restrictions. To see the mechanism, a stable bit occurs in no minimal prohibition of size three or more. If a minimal repair changes that bit as collateral damage, some minimal conflict must be hit only there. That conflict together with the target must be binary, so the target forces the new value.
- A4 says the deterministic autonomous partitions of the original world are exactly the projections onto subsets of the stable cuts. This includes the constant partition. In particular there are $2^m$ such partitions. We use this result only in the final interpretation of the rate.

Let $M$ be the distinct transformations of **$Y$** obtained by composing the projected elementary commands, including identity. The full microscopic commands may still branch. We count procedures on the deterministic projection.

Put $n$ known operations $c_1,\ldots,c_n$ into a line. An observer may insert arbitrary $p_1,\ldots,p_{n-1}\in M$ in the gaps. With multiplication in chronological order, the experiment returns the transformation

$$
c_1p_1c_2\cdots p_{n-1}c_n.
$$

Two lists are identical as open procedures when they return the same transformation for every filling. Let $P_n(M)$ count their classes. Choosing the starting state freely and reading the full final stable pattern is equivalent to observing the transformation.

A **fiber** here means any nonempty set of points of $Y$ satisfying specified values on a subset of the stable bits. Count equal sets only once. Let $c(j)$ count strict chains of fibers $Y=F_0\supsetneq F_1\supsetneq\dots\supsetneq F_j$, with $c(0)=1$.

**Chain formula.**

$$
P_n(M)=\sum_{j=0}^{m} c(j)\binom nj,\qquad c(m)>0.
$$

In particular $P_n$ is a polynomial of exact degree $m$. The reviewer's upper bound was $(2n+1)^d$ for a fully deterministic world described by $d$ coordinates. The chain count resolves the exact polynomial on the stable projection, including dependencies among the cuts.

### Proof

**A transformation is determined by its image.** Every command word overwrites a fixed set of bits with fixed values and leaves the rest alone. It fixes all points satisfying those writes, so its image is exactly that fiber. A retained nonconstant bit still takes both values as the input varies. Thus the image tells us exactly which bits were overwritten and to what values. Conversely every fiber occurs. Request its specifying values one at a time. Their joint feasibility ensures no later setting breaks an earlier one. Every point of the desired fiber was fixed throughout. This includes singleton fibers, giving every constant map.

**A procedure is determined by its suffix images.** Take the image $F_i$ of the last $i$ constants with idle probes, and $F_0=Y$. Prepending a transformation can only shrink the image. The entire product is observable with idle probes. Any proper nonempty suffix can be recovered as a transformation by putting a constant map to an arbitrary point just before it and leaving the remaining probes idle. Distinct chains are therefore distinguishable.

Conversely, scan these images backward from the end of the procedure, increasing the suffix length. The first time a coordinate becomes fixed tells us the position and value of its last fixed write. If it never becomes fixed, no constant slot writes it. For any filling of the gaps the last write wins separately on each coordinate. Knowing the last constant write and the inserted probes thus determines the complete result.

**Every weakly decreasing chain occurs.** Put a map with image $F_i$ in slot $n-i+1$. All later maps fix every point of $F_i$ because their images contain it. Thus the corresponding suffix has image exactly $F_i$. To count a chain with $j$ strict drops, choose the strict chain and the $j$ positions among $n$ at which it drops.

**The longest chain has $m$ strict drops.** Each strict drop fixes a previously varying bit. For the reverse bound fix a point $y$ and order its true literals so that every consequence comes before a literal implying it. Mutual implication would mean duplicate cuts, already removed. No earlier prefix forces the next literal. Otherwise that prefix and the opposite value would be impossible together. Pairwise determination in the sense of A3 means that on the stable coordinates every minimal forbidden partial profile has size at most two. Hence one earlier literal alone would force the next, contrary to the order. Fix the literals successively. All $m$ steps are strict. This also covers $m=0$ by the empty chain. $\square$

### The link back to recursive emergence

Let $M_0=M$ and let $M_{k+1}$ consist of the distinct functions $x\mapsto axb$ on $M_k$, composed as functions. The gap expansion in T8 gives $|M_k|=P_{2^k}(M)$. Consequently

$$
\log_2|M_k|=mk+O(1),\qquad
\lim_{k\to\infty}\frac{|M_{k+1}|}{|M_k|}=2^m.
$$

By A4 the limit equals the number of autonomous deterministic partitions of the original system. This is a count of possible distinctions among procedures. It does not claim the physical register grows, or that any trained model realizes all the probes. The limit concerns a fixed finite world as the nesting depth grows.

**Two stable bits.** With two free bits each coordinate can remain untouched or have its last write in any of $n$ slots with either value. Hence $P_n=(2n+1)^2$. With just $00,10,11$ legal there are five proper fibers, three singleton and two two-point fibers. There are four strict chains of length two. Thus $P_n=1+5n+4\binom n2$. Both systems have limiting ratio four, but their counts at $n=1,2,4$ are respectively $9,25,81$ and $6,15,45$. The leading growth rate and finite count contain different information.

## 3. What the broader algebra conjecture gets right

The review asks whether finite monoids can have intermediate growth of $P_n$. A relevant published result is Amarilli, Labbé and Paperman, Out-Of-Order Membership in Regular Languages, Theorem 3.2 and Lemmas 3.10–3.11. It concerns streaming memory. The following reduction explains why the same boundary applies to our count. It is important to use the structure of their lower bound.

- If the product can be computed in logarithmic space in arbitrary arrival order, stream the constants at odd positions first. Any two constant lists leaving the same memory yield identical results for all common gap fillings. Thus $P_n$ is at most polynomial. A commutative monoid gives exactly $|M|$ possibilities since only the total product of constants matters.
- Outside the class called $\mathrm{FL}\vee\mathrm{Com}$, their lower-bound construction has $2^r$ distinguishable partial words with $2r$ specified letters in common positions. Each pair is separated by filling the remaining positions. Collapse each consecutive run of holes to its product and put an identity constant at either boundary. These are valid experiments with $2r+2$ slots, so $P_{2r+2}\ge2^r$. Padding by an identity slot preserves distinguishability by choosing its new probe idle. This gives exponential growth. Merely knowing that some streaming order is hard would not have sufficed.

The review's proposed inclusion of every idempotent monoid fails. Consider a writable bit with a permanent lock. Commands are write zero, write one and lock. All ignore a locked state. Including identity and composites there are just six transformations, each unchanged by repeating it. Fill every interior slot independently with identity or write one. Put write zero just before one chosen slot and lock just after it. All other gaps are idle. The final bit from an unlocked start reveals that slot alone. The end slots may be fixed to identity, so there are at least $2^{n-2}$ distinguishable lists.

For finite idempotent monoids the elementary dividing line is the regular-band identity $xyxzx=xyzx$ (terminology in J. Leech, Noncommutative Lattices, Theorem 1.2.7). When it holds, delete all but the first and last constant occurrences of each element by replacing the intervening occurrences with identity, regardless of probe settings. Only a bounded number of positions need recording. When it fails, use the offending $x,y,z$. Each interior slot contains identity or $x$. Probe a chosen slot with $xy$ before and $zx$ after. Idempotence absorbs the contributions of all the other slots, leaving the two unequal sides of the identity.

## 4. Scope and finite checks

The accompanying check below uses Python 3.10+ without packages. Save the code block as a Python script and run with assertions enabled. The first test checked all 3,480 start–goal pairs for the switch construction with three through six interior switches. The second enumerated all partitions and built the first two levels of functions by their actual multiplication tables on every nonempty world in one, two and three binary dimensions, 273 worlds in total. Counts matched the chain formula for one, two and four slots. The last test checks the six lock transformations and three small counts. These are bounded checks of the arguments. They do not establish the general results independently.

For the last test, the exact count is $(5\cdot3^n-3)/2$. Every list either has only identity and the two plain writes, or has a first locking operation after such a prefix. Everything after the first lock is irrelevant. Distinct retained prefixes can be separated at their first difference. Set an unlocked input to the differing slot using a preceding probe or the initial state. If the resulting values differ, freeze immediately. If only the lock status differs, write and freeze the opposite value. At the last slot simply observe the resulting transformation. Thus there are $3^n+3\sum_{i=0}^{n-1}3^i$ possibilities.

<details>
<summary>Reproducible finite checks</summary>

```python
"""Independent finite checks accompanying the referee response. Python 3.10+, no dependencies. Keep assertions enabled."""
from itertools import product, combinations
from math import comb
from functools import lru_cache
from collections import Counter

def sub(seq):
    for k in range(1,len(seq)+1):
        yield from combinations(seq,k)

def changes(a,b):
    return frozenset(i for i,(x,y) in enumerate(zip(a,b)) if x!=y)

def best(a,dest):
    pairs=[(b,changes(a,b)) for b in dest]
    return [b for b,d in pairs if not any(e<d for _,e in pairs)]

def rows(X,S):
    r={}
    for x in X:
        r.setdefault(tuple(x[i] for i in S),set()).add(tuple(b for i,b in enumerate(x) if i not in S))
    return len(set(map(frozenset,r.values())))

def multi(d):
    X=[s+(e,) for s in product(range(2),repeat=d) for e in set(s)]
    def pi(x):return (min(x[:-1]),max(x[:-1]),x[-1])
    Y=sorted(set(map(pi,X)))
    assert len(Y)==4 and all(rows(X,S)==(2 if len(S)==1 else 3) for S in sub(range(d)))
    count=0
    for g in sub(Y):
        lifts=[y for y in X if pi(y) in g]
        for x in X:
            assert set(map(pi,best(x,lifts))) == set(best(pi(x),g))
            count+=1
    print('Either value',d,'bits, exhaustive start / goal pairs',count)

def mul(f,g):
    return tuple(g[i] for i in f)

def closure(A,size):
    A=set(A)|{tuple(range(size))}
    while True:
        more={mul(f,g) for f in A for g in A}
        if more<=A:return tuple(sorted(A))
        A.update(more)

def table(F):
    index={f:i for i,f in enumerate(F)}
    return tuple(tuple(index[mul(f,g)] for g in F) for f in F)

def wrappers(T):
    # Enumerate distinct complete maps x -> a*x*b on a multiplication table T.
    return tuple(sorted({tuple(T[u][b] for u in row) for row in T for b in range(len(T))}))

def partitions(n):
    if n==1:
        yield (0,)
    else:
        for p in partitions(n-1):
            for j in range(max(p)+2):yield p+(j,)

def autonomous(p,steps):
    for step in steps:
        by_class={}
        for i,dests in enumerate(step):
            for j in dests:
                if by_class.setdefault(p[i],p[j])!=p[j]:return False
    return True

@lru_cache(None)
def tower(Y,actions):
    # The left side uses actual wrappers. The right side counts partial-assignment fibers.
    M=closure(actions,len(Y))
    F=wrappers(table(M))
    G=wrappers(table(F)) # composition order reversed swaps the two free multipliers
    faces=set()
    for pat in product((-1,0,1),repeat=len(Y[0])):
        v=frozenset(y for y in Y if all(j<0 or i==j for i,j in zip(y,pat)))
        if v:faces.add(v)
    counts={frozenset(Y):1}
    c=[]
    while counts:
        c.append(sum(counts.values()))
        nxt=Counter()
        for a,w in counts.items():
            for b in faces:
                if b<a:nxt[b]+=w
        counts=nxt
    assert len(c)-1 == len(Y[0])
    direct=len(M),len(F),len(G)
    assert direct==tuple(sum(x*comb(n,i) for i,x in enumerate(c)) for n in (1,2,4))
    return direct,c

def world(X):
    steps=[]
    keep=[]
    for i in range(len(X[0])):
        cells=[[v for v in X if v[i]==b] for b in range(2)]
        if not all(cells):continue
        both=[[[X.index(v) for v in best(x,cell)] for x in X] for cell in cells]
        steps+=both
        if all(len(out)==1 for step in both for out in step):
            if not any(all((x[i]^x[j])==(X[0][i]^X[0][j]) for x in X) for j in keep):keep.append(i)
    m=len(keep)
    assert 2**m==sum(autonomous(p,steps) for p in partitions(len(X)))
    ys=[tuple(x[i] for i in keep) for x in X]
    Y=tuple(sorted(set(ys)))
    actions=set()
    for step in steps:
        a={y:set() for y in Y}
        for y,outs in zip(ys,step):a[y].update(ys[i] for i in outs)
        assert all(len(o)==1 for o in a.values())
        actions.add(tuple(Y.index(next(iter(a[y]))) for y in Y))
    tower(Y,tuple(sorted(actions)))
    return m

def lock():
    # 0 and 1 writable, 2 and 3 locked.
    a,b,c=(0,0,2,3),(1,1,2,3),(2,3,2,3)
    M=closure((a,b,c),4)
    assert len(M)==6 and all(mul(f,f)==f for f in M)
    T=table(M)
    F=wrappers(T)
    assert [len(M),len(F),len(wrappers(table(F)))]==[(5*3**n-3)//2 for n in (1,2,4)]
    print('Locking bit checked at 1, 2 and 4 slots.')

if __name__=='__main__':
    for n in range(3,7):multi(n)
    for d in range(1,4):
        cube=list(product(range(2),repeat=d))
        stats=Counter(world(X) for X in sub(cube))
        print('Input bits',d,'worlds',sum(stats.values()),'by number of stable cuts',dict(sorted(stats.items())))
    lock()
    print('Passed.')
```

</details>
