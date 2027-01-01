"""Finite regression tests for §§4–5 and Appendix E, using only the standard library."""
from itertools import product
from collections import Counter
from math import sqrt, acos
from cmath import exp
if not __debug__:raise SystemExit("Keep assertions enabled")
def cube(n):
    return list(product((0,1),repeat=n))
def delta(x,y):
    return {j for j,(a,b) in enumerate(zip(x,y,strict=True)) if a!=b}
def minimal(x,S):
    return {y for y in S if not any(delta(x,z)<delta(x,y) for z in S)}
def check(m):
    X=list(m);Y=sorted(set(m.values()))
    good=True;cover=True;attain=True;queries=0
    for x in X:
        supports={z:delta(x,z) for z in X}
        better={z:{y for y in X if supports[y]<supports[z]} for z in X}
        for v in Y:
            lower={w for w in Y if delta(m[x],w)<delta(m[x],v)}
            tests=[{m[t] for t in better[z]} for z in X if m[z]==v]
            cover &= all(lower<=b for b in tests)
            attain &= lower in tests
        for mask in range(1,1<<len(Y)):
            goal={v for j,v in enumerate(Y) if mask>>j&1}
            allowed={s for s in X if m[s] in goal}
            actual={m[z] for z in allowed if better[z].isdisjoint(allowed)}
            good &= actual==minimal(m[x],goal)
            queries+=1
    assert good==(cover and attain)
    return cover,attain,good,queries
small=Counter();queries=0
for values in product(cube(2),repeat=4):
    cover,attain,good,n=check(dict(zip(cube(2),values)))
    small[cover,attain]+=1;queries+=n
print('All 256 two-bit maps,',queries,'start/goal comparisons, (coverage, attainment)',dict(small))
assert small=={(True,True):112,(False,False):144}
assert check(dict(zip(cube(3)[:5],[(0,0),(0,0),(0,1),(0,0),(1,0)])))[:2]==(True,False)
X=[tuple(map(int,s)) for s in ['000','100','011','110','111']]
goals=[x for x in X if x[-1]]
assert minimal(X[0],goals)=={X[2]} and minimal(X[1],goals)=={X[4]}
code={s:(int(s[:2]==(0,1)),int(s[:2]==(1,1)),s[-1]) for s in X}
assert not check(code)[2]
print('Five-state example separates the two starts')
for d in range(3,7):
    X=[s for s in cube(d+1) if s[-1] in s[:-1]]
    path={s:(min(s[:-1]),max(s[:-1]),s[-1]) for s in X}
    flat={s:(a+b,e) for s,(a,b,e) in path.items()}
    assert check(path)[2] and not check(flat)[2]
    print('Lamp',d,'switches,',len(X),'states, binary path exact, categorical encoding inexact')
for t in (1e-6,.01,.1,.5,.95,.999):
    w=1/(3+t);q=(1+t)*w;theta=acos((1+t)/2)
    cols=[[sqrt(w)*exp(sign*1j*j*theta) for sign in (1,-1)]+[(-1 if j==1 else 1)*sqrt(q)] for j in (0,2,1)]
    assert all(abs(abs(z)**2-p)<1e-12 for col in cols for z,p in zip(col,(w,w,q)))
    for i,a in enumerate(cols):
        for j,b in enumerate(cols):
            overlap=sum(x.conjugate()*y for x,y in zip(a,b))
            assert abs(overlap-(1 if i==j else t if i+j==1 else 0))<1e-12
    # Check the Hermitian norm bound via positive semidefiniteness of bI ± (AA*/3-D).
    b=5*t/9
    for s in (1,-1):
        M=[[(b if i==j else 0)+s*(sum(c[i]*c[j].conjugate() for c in cols)/3-((w,w,q)[i] if i==j else 0)) for j in range(3)] for i in range(3)]
        for i in range(3):
            for j in range(i,3):
                v=M[j][i]-sum(M[j][k]*M[i][k].conjugate() for k in range(i))
                if i==j:assert v.real>0 and abs(v.imag)<1e-13
                M[j][i]=sqrt(v.real) if i==j else v/M[i][i]
print('Six complex Gram matrices, equal measurement probabilities and operator bounds checked')
