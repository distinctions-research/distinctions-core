"""Exact four-velocity lattice gas. Balances, inverse, optimal return and mode work."""
from itertools import product, combinations
from fractions import Fraction as F
from collections import defaultdict
import json

vel=((1,0),(-1,0),(0,1),(0,-1))
X,Y=frozenset([0,1]),frozenset([2,3])
def gate(s,a,rev=False):
    if s not in (X,Y):return s,a
    p=int(s==Y)
    if a is None:return (X,Y)[1-p],None
    return ((X,Y)[a^p],p) if rev else ((X,Y)[a],p^a)
def sites(s):
    g=defaultdict(set)
    for x,y,i in s:g[x,y].add(i)
    return g
def scatter(s,m,rev=False):
    o=set();c={}
    for (x,y),p in sites(s).items():
        q,r=gate(p,m if x==y==0 else None,rev)
        if r is not None:m=r
        if p!=q:c[x,y]=1 if p==X else -1
        o.update((x,y,j) for j in q)
    return o,m,c
def stream(s,a=1):
    return {(x+a*vel[j][0],y+a*vel[j][1],j) for x,y,j in s}
def initial():
    return {(0,0,0),(0,0,1)}|{(-2*x,-2*y,j) for j,(x,y) in enumerate(vel)}|{(-3*x,k,j) for j,(x,y) in enumerate(vel[:2]) for k in (-1,1)}
def run(b):
    s=initial();m=b;row=[]
    for t in range(5):
        o,r,c=scatter(s,m)
        assert len(o)==10 and all(sum(vel[j][k] for x,y,j in o)==0 for k in (0,1))
        assert scatter(o,r,True)[:2]==(s,m) and stream(stream(o),-1)==o
        row.append(dict(t=t,inc=sorted(s),out=sorted(o),m=m,r=r,c=sorted((x,y,d) for (x,y),d in c.items())))
        s,m=stream(o),r
    assert m==b
    return row
def net(row):return {(e['t'],x,y):s for e in row for x,y,s in e['c']}
def counts(rows):
    a,b=map(net,rows);return {k:b.get(k,0)-a.get(k,0) for k in a.keys()|b.keys() if b.get(k)!=a.get(k)}
def polynomial():
    c=defaultdict(int)
    for bits in product(range(2),repeat=4):
        j=sum(bits);c[j,bits[0]-bits[1],bits[2]-bits[3]]+=(-1)**j
    return dict(c)
def work(rows,g):
    # g at integer cuts; diag(1,-1,0) in the active zone.
    a=F(5,4)*F(3,5)**2
    return a*sum((-1)**(1-b)*(g[t+1]-g[t])*sum(1 if i<2 else -1 for x,y,i in rows[b][t]['out']) for t in range(4) for b in (0,1))
def verify():
    rows=list(map(run,[0,1]));C=counts(rows)
    for n in range(2):
        for p in product([0,1],repeat=4):
            s={j for j,b in enumerate(p) if b}
            assert gate(*gate(s,n),rev=True)==(s,n)
    assert rows[0][-1]['out']==rows[1][-1]['out']
    assert C==polynomial(), (C,polynomial())
    assert len(C)==15 and sum(map(abs,C.values()))==16
    for n in range(5):
        coeff=sum(v for (t,x,y),v in C.items() if t==n)
        print('tick',n,'difference',coeff,'origin bit outputs',[r[n]['r'] for r in rows])
        g=[int(n==t) for t in range(5)]
        assert work(rows,g)==F(9,5)*coeff
    # Realize every generic supporting functional sign by scanning simple integer directions.
    fan=set()
    for t,x,y in product(range(-4,5),repeat=3):
        dots=[t+x,t-x,t+y,t-y]
        if all(dots):fan.add(tuple(int(k>0) for k in dots))
    assert len(fan)==14 and sum(sum(w)%2==0 for w in fan)==6
    print('Product, 14 extreme vertices, 15 event sites, 16 signed exchanges and 9/5 work coefficient verified.')
    assert rows
if __name__=='__main__':verify()
