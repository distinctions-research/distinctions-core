"""Unlabelled local questions, lattice calibration and 24-cell symmetries."""
from itertools import product,combinations,permutations
from collections import Counter,deque
import numpy as np
from math import gcd
from functools import reduce
I=tuple(range(4))
zero=(0,)*4
roots=tuple(r for r in product([-1,0,1],repeat=4) if sum(map(abs,r))==2)
S=set(roots)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def mul(a,r):return tuple(a*x for x in r)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def j(x):
    a,b=x
    return (-b,a)
def u(x,h=1):
    m=add(x[:2],x[2:]);w=mul(h,j(sub(x[:2],x[2:])))
    z=add(m,w)+sub(m,w)
    assert all(t%2==0 for t in z)
    return tuple(t//2 for t in z)
def swap(x):return x[2:]+x[:2]
def star():
    # Incidence alone. No coordinates used past construction of link.
    links={r:{s for s in S if sub(s,r) in S} for r in S}
    C=Counter()
    def entry(r,s):
        if s==r:return 2
        if s in links[r]:return 1
        opp,=[t for t in S-{r} if not links[r]&links[t]]
        if s==opp:return -2
        if s in links[opp]:return -1
        return 0
    G=np.array([[entry(r,s) for s in roots] for r in roots])
    T=np.array(roots)
    assert np.array_equal(G,T@T.T)
    print('ordered entries',sorted(Counter(G.ravel().tolist()).items()))
    print('nonzero Gram eigenvalues',np.linalg.eigvalsh(G)[-4:].round(6).tolist())
    # Connected incidence double cover and integer span on each neutral hyperplane
    todo=[(0,roots[0])];seen=set(todo)
    for a,r in todo:
        for s in links[r]:
            if (1-a,s) not in seen:
                todo.append((1-a,s));seen.add((1-a,s))
    assert len(seen)==48
    for r in roots:
        orth=[t for t in roots if entry(r,t)==0]
        s=next(iter(links[r]))
        det=[abs(round(np.linalg.det([*b,s]))) for b in combinations(orth,3)]
        assert min(d for d in det if d)==2
    print('48 row/column generators joined. All 24 neutral kernels saturated.')
    for t in range(4):
        for w in roots:
            assert entry(roots[t],w)==dot(roots[t],w)
    return G
def symmetries():
    # A basis of D4 with determinant 2. Enumerate possible images directly.
    basis=[(1,-1,0,0),(0,1,-1,0),(0,0,1,-1),(0,0,1,1)]
    B=np.array(basis)
    assert round(abs(np.linalg.det(B)))==2
    inv2=np.rint(2*np.linalg.inv(B)).astype(int)
    total=fix=split=0;turns=[]
    answer=np.array([[1,0,1,0],[0,1,0,1]])
    for b in roots:
        nb=[r for r in roots if dot(b,r)==-1]
        for a,c,d in permutations(nb,3):
            if any(dot(r,s) for r,s in combinations([a,c,d],2)):continue
            M=inv2@np.array([a,b,c,d]);total+=1
            assert np.array_equal(M@M.T,4*np.eye(4))
            assert {tuple(row) for row in np.array(roots)@M}=={mul(2,t) for t in S}
            if not np.array_equal(answer@M,2*answer):continue
            fix+=1
            if all(abs(np.linalg.det(M[i:i+2,k:k+2]))>.1 for i,k in product((0,2),repeat=2)):
                split+=1
                turn=next(h for h in (-1,1) if all(tuple(np.array(r)@M)==mul(2,u(r,h)) for r in S))
                turns.append(turn)
    print('isometries',total,'fix agreement',fix,'positive splits',split,sorted(turns))
    assert (total,fix,split)==(1152,8,2)
if __name__=='__main__':
    star();symmetries()

