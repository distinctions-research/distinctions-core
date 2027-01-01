"""Finite cases of the entropy profiles, endpoint counts and geometric identities.
The support and fiber tests below do not estimate the asymptotic rate curve.
"""
from composition5 import graph, capacities, feedback, check_linear
from itertools import combinations
from collections import Counter
from pathlib import Path
from fractions import Fraction as Q
from math import log2, isclose
import sys, csv, io
base=Path(__file__).resolve().parent
def h(t):
    return (0,3,3,3+t,2+t,3+t,3+t,3+2*t,2+t,3+t,3+t,3+2*t,3+2*t,3+2*t,3+2*t,3+2*t)
def score(v):
    def i(x,y,z=0):
        return v[x|z]+v[y|z]-v[z]-v[x|y|z]
    F=i(1,2,4)
    return (i(1,2)-F-i(1,2,8)-i(4,8), F,i(1,4,2)+i(2,4,1),i(1,8,2)+i(2,8,1))
def endpoints():
    G=graph(4)
    a,b=[capacities(G,h(t)) for t in (0,1)]
    ids={v:i+1 for i,v in enumerate(sorted(set().union(*G)))}
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['tail','head','batch_P','batch_Q','return_edge'])
    for e in sorted(G):
        w.writerow([ids[e[0]],ids[e[1]],a[e],b[e],int(feedback(e))])
    filename=base/'Endpoint_batches.csv'
    if '--export' in sys.argv:filename.write_text(out.getvalue())
    assert filename.read_text()==out.getvalue()
    assert len(ids)==102 and len(G)==870
    hh=check_linear([(1,2,4),(1,2,4),(1,2),(1,4)])
    assert tuple(hh)==h(0)
    count=0
    for t in sorted({Q(j,u) for u in range(1,22) for j in range(u+1)}):
        v=h(t)
        c=capacities(G,v)
        assert all(c[e]==a[e]*(1-t)+b[e]*t for e in G)
        assert sum(c.values())==2469+1480*t
        assert sum(c[e] for e in G if feedback(e))==110+53*t
        J,F,C,D=score(v)
        assert (J,F,C,D)==(t,1-t,0,0)
        for k in range(1,22):
            assert (2**k-1)*J-F-k*2**(k-1)*C-(k*2**(k-1)-2**k+1)*D==2**k*t-1
        count+=1
    print(f'102 readers, 870 edges. Endpoints, feedback and DFZ evaluations at {count} rational proportions.')
def test_distribution(m,S):
    S=set(S);r=len(S)
    assert all(x==z or (x+z-2*y)%m for x in S for z in S for y in S)
    allbits=(1<<m)-1
    hist=[Counter() for _ in range(16)]
    for k in range(m):
        for s in S:
            i,j=(k-s)%m,(k+s)%m
            b1=sum(1<<((i+t)%m) for t in S)
            b2=sum(1<<((j-t)%m) for t in S)
            assert b1&b2==1<<k
            for a in range(1<<m):
                obs=a,a^(1<<k),(i,a&(allbits^b1)),(j,a&(allbits^b2))
                for mask in range(1,16):
                    hist[mask][tuple(v for l,v in enumerate(obs) if mask>>l&1)]+=1
    v=[0.]*16
    l=log2(m); delta=log2(m/r)
    target=h(l/m)
    for mask in range(1,16):
        assert len(set(hist[mask].values()))==1
        exp=1<<m
        if mask in (1,2):pass
        elif mask in (4,8):exp=m*(1<<(m-r))
        elif mask==12:exp*=m*r;exp//=2
        elif mask.bit_count()==2:exp*=m
        else:exp*=m*r
        assert len(hist[mask])==exp
        v[mask]=log2(exp)
        err=delta+1 if mask==12 else delta if mask.bit_count()>=3 else 0
        shared=2*r+(m-r)*(int(bool(mask&7))+int(bool(mask&11)))
        assert isclose(v[mask]+shared+err,m*target[mask],abs_tol=1e-10)
    ideal=(l-3*delta-1,r-log2(r),2*delta,2*delta)
    assert all(isclose(a,b,abs_tol=1e-10) for a,b in zip(score(v),ideal))
    print(f'm={m}, r={r}: {m*r*(1<<m)} outcomes, 15 projections, all fibers, correction and scores.')
def stability():
    eps=Q(1,2**15);delta=100*eps
    assert 60*eps<1 and 42*delta<1 and 157*delta<Q(1,2)
    for w in range(1,1001):
        k=6*w+2
        assert w*2**(5*w+1)<=2**k-1
    print('Exact arithmetic: sparse stability constants and finite-group bounds checked.')
if __name__=='__main__':
    endpoints()
    for m,S in [(3,(0,1)),(5,(0,1)),(7,(0,1,3)),(9,(0,1,3,4)),(11,(0,1,3,4))]:
        test_distribution(m,S)
    stability()
