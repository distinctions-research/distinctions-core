"""Construct both 30-reader examples and test the finite identities.
All masks use bits in order A,B,C,D. Log scores below use exact fractions.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys,csv,io
low=['A','B','ABC','ABD','CD']
pairs=['AB','AC','AD','BC','BD']
def graph(z,x):
    T=3+x+z
    h={l:(3 if l in 'AB' else 2+x) for l in 'ABCD'}
    edges={}
    def add(u,v,m,ret=0):
        assert u!=v and (u,v) not in edges and m>=0
        edges[u,v]=(m,ret)
    add('M','X',T)
    for l in h:add('X',l,h[l])
    for s in low:
        add('D'+s,'U'+s,T,1)
        add('U'+s,'M',T)
        for r in low:
            if r!=s:add('U'+s,'D'+r,T)
        if len(s)>1:
            for l in s:add(l,'D'+s,h[l])
        else:
            add('X','D'+s,T-3)
            add(s,'P'+s,3)
            add('P'+s,'W'+s,3)
            add('W'+s,'D'+s,3)
    for s in pairs:
        i,j=s
        add('R'+s,'K'+s,3,1)
        add('K'+s,'P'+i,3)
        add('K'+s,'D'+i,3)
        for other in pairs:
            if other[0]==i and other!=s:add('K'+s,'R'+other,3)
        add('W'+i,'R'+s,3)
        add(j,'R'+s,h[j])
        add('X','R'+s,z if s=='AB' else 1)
    return edges
def score(g):
    def e(a,b):return g[a,b][0]
    r={s:e('D'+s,'U'+s) for s in low}
    l={s:r[s]-(e('X','D'+s) if len(s)==1 else 0) for s in low}
    u={}
    for s in pairs:
        i,j=s
        u[s]=(e('X',j)+e('X','R'+s)+e('X',i)-l[i]+e('P'+i,'W'+i)
              -e('R'+s,'K'+s)+e('M','X')-r[i])
    G=sum(2*u['AB']+u['A'+q]+u['B'+q]-l['A']-l['B']-2*l['AB'+q] for q in 'CD')
    return sum(l.values())-sum(u.values()),G
def check():
    base=graph(0,0)
    end=graph(1,1)
    tilt=graph(3,4)
    graphs=(base,end,tilt)
    def total(g):return sum(a for a,_ in g.values())
    def ret(g):return sum(a*b for a,b in g.values())
    vertices=sorted(set().union(*base))
    print('Readers and edges',len(vertices),len(base),'(volume, return, baseline)',[(total(g),ret(g),total(g)-ret(g)) for g in graphs])
    assert len(vertices)==30
    ids={v:j+1 for j,v in enumerate(vertices)}
    out=io.StringIO()
    c=csv.writer(out,lineterminator=chr(10))
    c.writerow(['tail','head','from','to','P','Q','R','return_edge'])
    for a,b in sorted(base):c.writerow([ids[a],ids[b],a,b,*(g[a,b][0] for g in graphs),base[a,b][1]])
    f=Path(__file__).with_name('Thirty_readers.csv')
    if '--export' in sys.argv:f.write_text(out.getvalue())
    assert f.read_text()==out.getvalue()
    seen=set()
    while True:
        new=seen|{v for v in vertices if all(a in seen for (a,b),(_,r) in base.items() if b==v and not r)}
        if seen==new:break
        seen=new
    assert len(seen)==30
    for j in range(101):
        t=F(j,100)
        for a,b,H in [(1,1,end),(3,4,tilt)]:
            g=graph(a*t,b*t)
            assert score(g)==((2*a-b)*t,0)
            assert all(g[u][0]==(1-t)*base[u][0]+t*H[u][0] for u in base)
    print('202 rational points, exact graph scores and acyclic deletion verified.')
if __name__=='__main__':check()

def order_vertices():
    from itertools import combinations
    pairs=list(combinations(range(5),2))
    d=len(pairs)
    # Vertices and tight-constraint bit masks for the ten-dimensional cube.
    V={tuple(map(F,x)):sum(1<<(2*i+t) for i,t in enumerate(x)) for x in product((0,1),repeat=d)}
    num=2*d
    sizes=[]
    for i,j,k in combinations(range(5),3):
        a,b,c=[pairs.index(p) for p in ((i,j),(j,k),(i,k))]
        for sign in [1,-1]:
            f={v:(v[a]+v[b]-v[c])*sign+(sign<0) for v in V}
            inside=[v for v in V if f[v]>0]
            outside=[v for v in V if f[v]<0]
            new={v:V[v]|((f[v]==0)<<num) for v in V if f[v]>=0}
            for u in inside:
                for v in outside:
                    common=V[u]&V[v]
                    if common.bit_count()<d-1:continue
                    if any(s!=u and s!=v and t&common==common for s,t in V.items()):continue
                    t=f[u]/(f[u]-f[v])
                    w=tuple(x+t*(y-x) for x,y in zip(u,v))
                    new[w]=common|(1<<num)
            V=new
            sizes.append(len(V))
            num+=1
    assert len(V)==120 and all(set(x)<={0,1} for x in V)
    print('Five-site order polytope, vertex counts after each pair of cuts',sizes[1::2])

def matching(colors,offsets):
    # Each pair (i,j) gets its unique color. Coordinates use integers.
    X={};Y={};edges={}
    for z in range(colors):
        for r in offsets:
            i=z+r;j=z-r
            X.setdefault(i,set()).add(z)
            Y.setdefault(j,set()).add(z)
            assert (i,j) not in edges
            edges[i,j]=z
    for (i,j),z in edges.items():
        assert X[i]&Y[j]=={z}
    def pad(M,base):
        return {i:sum(1<<u for u in S)+(((1<<(colors-len(S)))-1)<<base) for i,S in M.items()}
    x=pad(X,colors);y=pad(Y,2*colors)
    mask=(1<<(3*colors))-1
    def read(w,S):
        return w&~S,(w&S).bit_count()%2
    seen=set()
    for (i,j),z in edges.items():
        assert x[i]&y[j]==1<<z
        for w in range(mask+1):
            b=w^(1<<z)
            c,d=read(w,x[i]),read(w,y[j])
            assert read(b,x[i])==(c[0],1-c[1]) and read(b,y[j])==(d[0],1-d[1])
            assert (i,j,c,d) not in seen
            seen.add((i,j,c,d))
    print('Padded mask, colors',colors,'all',len(seen),'outcomes.')
if __name__=='__main__':
    order_vertices()
    for i in (2,3,4):matching(i,[0,1,3])


def base_code():
    # Each stored integer is a linear form on the 30 free return bits.
    g=graph(0,0)
    E={};n=0
    for arc,(width,back) in g.items():
        if back:
            E[arc]=[1<<(n+i) for i in range(width)]
            n+=width
    assert n==30
    for (a,b) in list(E):
        for s,t in g:
            if s==b:E[s,t]=E[a,b]
    def xor(parts):
        from functools import reduce
        from operator import xor
        return [reduce(xor,row) for row in zip(*parts)]
    X=xor([E['U'+s,'M'] for s in low])
    E['M','X']=X
    data={'A':X,'B':X,'C':X[:2],'D':[X[0],X[2]]}
    for a,b in g:
        if a=='X':
            if b in data:E[a,b]=data[b]
            elif b in ('DA','DB','RAB'):E[a,b]=[]
            else:E[a,b]=[X[2] if b.endswith('C') else X[1]]
        if a in data:E[a,b]=data[a]
    for i in 'AB':
        mask=xor([X]+[E['K'+t,'P'+i] for t in pairs if t[0]==i])
        E['P'+i,'W'+i]=mask
        for a,b in g:
            if a=='W'+i:E[a,b]=mask
    assert E.keys()==g.keys() and all(len(w)==g[a][0] for a,w in E.items())
    def rank(S):
        D={}
        for x in S:
            while x:
                j=x.bit_length()
                if j not in D:D[j]=x;break
                x^=D[j]
        return len(D)
    for v in set().union(*E):
        incoming=[t for (a,b),w in E.items() if v==b for t in w]
        outgoing=[t for (a,b),w in E.items() if v==a for t in w]
        assert rank(incoming+outgoing)==rank(incoming)
    assert rank(sum(E.values(),[]))==30
    print('Base P: all 89 edge words and all 30 vertex dependencies verified, dimension 30. Exact price 210.')
if __name__=='__main__':base_code()
