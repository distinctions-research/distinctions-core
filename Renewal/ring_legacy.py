"""All physical operations for the undirected service, arbitrary occupied data.
The verifier uses indices, while the rule uses only the chosen contacts and
their nearest neighbors. The current public bit v equals x iff enabled.
A site stores a pair (u,w) and an occupied working bit d in one three-bit word.
The first physical payload bit is the high bit and d is the low bit.
"""
from itertools import product
from random import Random
def xbit(x,i):return (x>>i)&1
def active(x,v,n):return (x^v)^((1<<n)-1)
def word(a,b,c):return 4*a+2*b+c
def turn(z,x,back=False):
    u,w,d=z>>2,(z>>1)&1,z&1
    if back:
        a,b=d,w^d
        return word(b,a,u^d) if x else word(a,b,u^d)
    if x:u,w=w,u
    return word(u^d,w^u,u)

def G(y,mask,edges,n):
    # Controlled additions use the memory bit and affect the second bit only.
    for i in edges:
        j=(i+1)%n
        if xbit(mask,i) and xbit(mask,j):
            y[i]^=(y[j]&1)*2
            y[j]^=(y[i]&1)*2

def frame(x,v,Y,back=False):
    n=len(Y);mask=active(x,v,n)
    y=list(Y)
    if back:G(y,mask,range(n),n)
    for i in range(n):
        if xbit(mask,i):y[i]=turn(y[i],xbit(x,i),back)
    if not back:G(y,mask,range(n),n)
    return tuple(y)

def act(x,v,Y,e):
    """Public estimates, old evaluations, and at most four occupied work sites."""
    n=len(Y);f=(e+1)%n;c=active(x,v,n)
    if xbit(c,e)==xbit(c,f):return v,Y
    d=c^((1<<e)|(1<<f));y=list(Y)
    edges=((e-1)%n,e,f)
    G(y,c,edges,n)
    for i in e,f:y[i]=turn(y[i],xbit(x,i),bool(xbit(c,i)))
    G(y,d,edges,n)
    return v^c^d,tuple(y)

# Previous occupied service retained. For a shared s, r is the physical report.
from random import Random
def rotate(s,n):return ((s<<1)&((1<<n)-1))|(s>>(n-1))
def read(r,s,n):
    p=rotate(s,n)
    return r^(p&s),r^(p|s)
def move(r,s,y,j):
    n=len(y);l=(j-1)%n;k=(j+1)%n
    a,b=xbit(s,l),xbit(s,k)
    if a==b:return r,s,y
    x,v=read(r,s,n)
    r1=r^(a<<j)^(b<<k)
    s1=s^(1<<j)
    v1,y1=act(x,v,y,j)
    assert (x,v1)==read(r1,s1,n)
    return r1,s1,y1
