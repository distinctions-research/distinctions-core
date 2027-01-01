from itertools import permutations,combinations
from math import gcd
from collections import Counter
n=6
ij=list(combinations(range(n),2))
d=len(ij)*2
vs=[tuple(int(i==j) for i in range(d)) for j in range(d)]
planes=set(tuple(2*k for k,(i,j) in enumerate(ij) if p[i]>p[j]) for p in permutations(range(n)))
planes=sorted(planes,key=lambda a:(len(a),a))
# Any disjoint union of two inversion sets is redundant.
kept=[]
for p in planes[1:]:
 if not any(set(z)<set(p) and tuple(sorted(set(p)-set(z))) in planes for z in kept):kept.append(p)
print('constraints',len(kept))
facts=[1<<i for i in range(d)]
for t,a in enumerate(kept):
 value=[sum(v[i]-v[i+1] for i in a) for v in vs]
 if min(value)>=0:continue
 neg=[i for i,v in enumerate(value) if v<0]; yes=[i for i,v in enumerate(value) if v>0]
 newvs=[v for v,f in zip(vs,value) if f>=0]; newfacts=[z+(1<<(d+t) if f>0 else 0) for z,f in zip(facts,value) if f>=0]
 # Index rays with positive slack in each inequality.
 bb=[0]*(d+t)
 for j,z in enumerate(facts):
    while z:
        bit=z&-z;bb[bit.bit_length()-1]|=1<<j;z-=bit
 total=(1<<len(vs))-1
 for i in neg:
    for j in yes:
        z=facts[i]|facts[j]
        if (d+t-z.bit_count())<d-2:continue
        zeros=((1<<(d+t))-1)^z
        rem=total^(1<<i)^(1<<j)
        while rem and zeros:
            f=zeros&-zeros;rem &= ~bb[f.bit_length()-1];zeros-=f
        if rem:continue
        w=tuple(value[j]*x-value[i]*y for x,y in zip(vs[i],vs[j]))
        g=gcd(*w)
        newvs.append(tuple(x//g for x in w));newfacts.append(z)
 vs,facts=newvs,newfacts
print('done',len(vs))
print(Counter((sum(v),max(v),sum(v[1::2])) for v in vs))
expect={(1,1,0):15,(2,1,1):15,(3,1,1):20,(4,1,1):15,(5,1,1):6,(6,1,1):1,(9,1,2):3,(11,1,3):18}
assert Counter((sum(v),max(v),sum(v[1::2])) for v in vs)==expect
assert len(set(vs))==93

# Independent incidence, score and code tests on the final rays.
P=list(permutations(range(6)))
arcs=[a for i,j in ij for a in [(i,j),(j,i)]]
def image(G,p):
    return frozenset((p[i],p[j]) for i,j in G)
def graph(s):
    return frozenset((int(e[0]),int(e[1])) for e in s.split())
def rev(G):return frozenset((j,i) for i,j in G)
F=graph('02 03 12 13 14 15 43 52')
L=[e for e in sorted(arcs) if e not in F and e[::-1] not in F]
assert L==[(0,1),(0,4),(0,5),(1,0),(2,3),(2,4),(3,2),(3,5),(4,0),(4,2),(4,5),(5,0),(5,3),(5,4)]
def closure(Z,s):
    # expand actual dependency graph, ignoring the conditioned full-price arcs
    known=set(arcs)-set(L)-Z
    known.update(e for k,e in enumerate(L) if s>>k&1)
    for _ in range(6):
        for i in range(6):
            if all(e in known for e in arcs if e[1]==i):
                known.update(e for e in arcs if e[0]==i)
    return sum(1<<k for k,e in enumerate(L) if e in known)
for Z,a,b,c in [(F,1157,15176,50),(rev(F),1732,14387,264)]:
    full=2**14-1
    assert a|b|c==full and a+b+c==full
    x,y=closure(Z,a),closure(Z,b)
    print('Closure certificate',a,b,c,x,y)
    assert closure(Z,x|y)==closure(Z,c|(x&y))==full
    assert not closure(Z,0)

B=graph('01 02 13 24 32 35 41 45 50')
H=graph('01 02 03 14 15 24 35 40 43 50 52')
cycs=[(0,1,4),(0,1,5),(0,2,4),(0,3,5),(2,4,3,5)]
loads=Counter(e for t in cycs for e in zip(t,t[1:]+t[:1]))
assert set(loads)==H and max(loads.values())<=2
# Free bits on 13,24 and their sum on 50; 01,02 are that sum.
forms=dict(zip('01 02 13 24 32 35 41 45 50'.split(),(3,3,1,2,1,1,2,2,3)))
for i in '012345':
    span={0}
    for e,h in forms.items():
        if e[1]==i:span|={q^h for q in span}
    assert all(h in span for e,h in forms.items() if e[0]==i)
assert all(sum(e in B for e in c)<=len(c)-1 or sum(e in graph('13 24 50') for e in c)>=2
           for s in range(2,7) for p in permutations(range(6),s)
           for c in [list(zip(p,p[1:]+p[:1]))])
butterflies={image(B,p) for p in P}
obstructions={image(g,p) for g in [H,rev(H)] for p in P}
scores={image(g,p) for g in [F,rev(F)] for p in P}
assert len(scores)==720
rays=[frozenset(e for e,x in zip(arcs,v) if x) for v in vs]
def back(g,p):return sum(p[i]>p[j] for i,j in g)
def margin(g,f):
    return len(g)-len(g&f)+len(g&rev(f))-2*back(g,P[0])
# Bit i set if a ray is strictly above plane i (include coordinate inequalities).
inc=[]
hit=[]
for g in rays:
    w=back(g,P[0])
    assert min(back(g,p) for p in P)==w
    if len(g)==1:assert w==0
    elif len(g)==9:assert g in butterflies and w==2
    elif len(g)==11:assert g in obstructions and w==3
    else:
        assert w==1 and 2<=len(g)<=6
        assert sorted(i for i,j in g)==sorted(j for i,j in g) and len({i for i,j in g})==len(g)
    bad=[f for f in scores if margin(g,f)<0]
    assert len(bad)==int(len(g)==11)
    hit.extend(bad)
    inc.append(sum(1<<i for i,e in enumerate(arcs) if e in g)+sum(1<<(30+i) for i,p in enumerate(P) if back(g,p)>w))
assert len(set(hit))==18
degrees=Counter()
for f in hit:
    m=[margin(g,f) for g in rays]
    i=m.index(-1)
    assert sum(t<0 for t in m)==1
    assert all(t>0 for j,t in enumerate(m) if j!=i and len(rays[j])==11)
    adj=[]
    for j in range(len(rays)):
        if i==j:continue
        if not any(k!=i and k!=j and z&~(inc[i]|inc[j])==0 for k,z in enumerate(inc)):adj.append(j)
    assert all(m[j]==0 for j in adj)
    degrees[len(adj)]+=1
print('Degrees of exceptional vertices',dict(degrees))
print('All six-reader certificates passed.')

