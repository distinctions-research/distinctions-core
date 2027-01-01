"""Small measurement systems for a target half. Python 3.10+, standard library.
Generate by labels only, optional independent coordinate realization in drawing.py.
Certificates are integer weights on the triple equations. No LP solver required.
"""
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import json,sys

def schedule(k,stable=False):
    assert k>=4
    h=F(1,4**k);steps=[]
    while h<=F(1,4):
        j=len(steps)
        den=min(k,(j+2)**2) if stable else 4
        n=6*den if stable else 25
        steps.append((den,n))
        h*=2+F(1,den)
    return steps
def levels(k,stable=False):return len(schedule(k,stable))
def cycles(k,i):return (k+i)//(2*i+1)
def count(k,stable=False):
    return 2+4*sum(5+2*cycles(k,i) for i in range(k))+(4*k+2)*54+sum(3*(n+1) for _,n in schedule(k,stable))
def error(k,stable=False):return F(3*2**k-2,2**(levels(k,stable)+1))

class Plan:
    def __init__(self,drawing=None):
        self.n=0;self.rows=[];self.drawing=drawing
        self.S=self.fresh()
        self.eq=self.fresh()
        self.T=self.fresh()
        self.U=self.fresh()
        self.zero=self.row(self.S,self.eq,self.fresh())
        self.pair=self.row(self.T,self.U,self.eq)
        self.signed=defaultdict(int)
        self.small={};self.ladder=[]
    def fresh(self):
        self.n+=1
        return self.n-1
    def row(self,*r):
        assert len(r)==len(set(r))==3
        self.rows.append(list(r));return len(self.rows)-1
    def orbit(self,kind='all'):
        a,b=self.fresh(),self.fresh()
        if kind=='plane':return [a,b,a,b]
        if kind=='nx':return [a,a,b,b]
        if kind=='nz':return [a,b,b,a]
        return [a,b,self.fresh(),self.fresh()]
    def relation(self,w,a,b,c):
        for j in range(4):
            i=self.row(a[j],b[j],c[j])
            self.signed[i]+=w*(1-2*(j%2))
    def add(self,x,y,z):
        e=self.fresh();normal=self.fresh()
        return [self.row(self.S,e,self.fresh()),self.row(z,e,normal),self.row(x,y,normal)]
    def compare(self,x,y,n):
        a=[]
        for j in range(n):
            z=y if j==n-1 else self.fresh()
            a.append(self.add(x,self.fresh(),z))
            x=z
        return a
    def construct(self,k,stable=False):
        self.stable=stable
        v=[self.T,self.U,self.T,self.U]
        ey=[self.eq]*4
        w=1
        if self.drawing:self.drawing.initialize(self)
        for i in range(k):
            # E(v) - 2 E(f); w is the incoming signed multiplier.
            f=self.orbit(); n=self.orbit('plane')
            self.relation(w,v,ey,n)
            self.relation(-w,f,f[2:]+f[:2],n)
            if self.drawing:self.drawing.split(v,f,n)
            chain=['x']+['z','x']*cycles(k,i)
            w*=2
            for axis in chain:
                new=self.orbit();n=self.orbit('n'+axis)
                self.relation(w,f,new,n)
                if self.drawing:self.drawing.flip(axis,f,new,n)
                f=new;w=-w
            # E(f) + E(tiny) - E(next plane)
            u=self.orbit();v=self.orbit('plane');n=self.orbit('plane')
            self.relation(w,f,u,n);self.relation(-w,v,ey,n)
            if self.drawing:self.drawing.cleanup(f,u,v,n)
            for l in u:self.small[l]=None
        for l in v:self.small[l]=None
        # All discarded and last rays compare to one common ray.
        self.B=self.fresh()
        if self.drawing:self.drawing.reference(self.B,k)
        for x in self.small:
            q=self.compare(x,self.B,18)
            self.small[x]=q
            if self.drawing:self.drawing.compare(x,self.B,q)
        cur=self.B
        for den,n in schedule(k,stable):
            other=self.fresh();z=self.fresh()
            p=self.compare(cur,other,n);a=self.add(cur,other,z)
            self.ladder.append((p,a))
            if self.drawing:self.drawing.double(cur,other,z,p,a,den)
            cur=z
        self.cap=self.ladder[-1][1][1]
        assert len(self.rows)==count(k,stable)
        self.k=k
        return self
    def proof(self,side):
        # side = +1 bounds T, -1 bounds U.
        # Weighted sum equals 4*(T or U) plus nonnegative remainders.
        y=defaultdict(F)
        hidden=defaultdict(int)
        for j,w in self.signed.items():
            y[j]+=side*w
            for x in self.rows[j]:hidden[x]+=side*w
        assert hidden[self.T]==2*side and hidden[self.U]==-2*side
        assert all(v==0 or x in self.small or x in [self.T,self.U] for x,v in hidden.items())
        y[self.pair]+=2 # remaining equatorial coefficient is nonnegative
        def lower(rows,w):
            t,u,v=rows
            y[t]+=w;y[v]+=w;y[u]-=w # x+y-z + extra >= x-z
        # expression holds -weight * small. Cancel with small - B.
        total=0
        for x,p in self.small.items():
            a=max(0,-hidden[x]);total+=a
            if a:
                for ids in p:lower(ids,a)
        assert total==2*(3*2**self.k-2)
        c=F(total)
        # Need 2*incoming - z: (incoming - other) + (incoming+other-z).
        for p,a in self.ladder:
            c/=2
            for ids in p:lower(ids,c)
            lower(a,c)
        y[self.cap]+=c # z <= 1
        return [[i,str(v)] for i,v in sorted(y.items()) if v]
    def export(self):
        return dict(k=self.k,stable=self.stable,outcomes=self.n,certain=self.S,target=self.T,complement=self.U,
                    contexts=self.rows,upper=self.proof(1),other=self.proof(-1))

def audit(d):
    """Independent proof using only the table and rational coefficients.
    Substitute p[s]=1. Check the aggregate is >= 4*p[target] and compute its RHS.
    """
    B=d['contexts'];n=d['outcomes'];s=d['certain'];x=d['target'];z=d['complement']
    assert all(len(row)==3 and len(set(row))==3 for row in B)
    assert set(range(n))=={a for row in B for a in row}
    assert len({s,x,z})==3
    zeros={a for row in B if s in row for a in row if a!=s}
    assert any(x in r and z in r and zeros.intersection(r) for r in B)
    def upper(cert,t):
        mass=F();rhs=F();v=[F()]*n
        for i,w in cert:
            w=F(w);assert 0<=i<len(B)
            mass+=abs(w)
            for a in B[i]:
                if a!=s:v[a]+=w
            if s not in B[i]:rhs+=w
        assert all(c>=4*int(a==t) for a,c in enumerate(v))
        return rhs/4,mass/4
    U,m=upper(d['upper'],x);Uc,mc=upper(d['other'],z)
    assert U==Uc==F(1,2)+error(d['k'],d['stable'])
    assert min(m,mc)>=F(1,2)+F(1,4)/(U-F(1,2))
    return 1-Uc,U,max(m,mc)

if __name__=='__main__':
    if not __debug__:raise ValueError('Please enable assertions')
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("k",type=int,nargs="?",default=32)
    parser.add_argument("--stable",action="store_true")
    parser.add_argument("--save")
    opts=parser.parse_args()
    d=Plan().construct(opts.k,opts.stable).export();lo,hi,m=audit(d)
    print(opts.k,len(d['contexts']),d['outcomes'],lo,hi,float(error(opts.k,opts.stable)),float(m))
    if opts.save:
        with open(opts.save,'x') as out:json.dump(d,out,separators=(',',':'))
