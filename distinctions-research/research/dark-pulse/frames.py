"""Exact modular spanning certificate. All products fit signed int64."""
from itertools import combinations_with_replacement as mons,combinations
import numpy as np
prime=65521
u=np.array([-1,1,1,1],dtype=np.int64)
I=np.eye(4,dtype=np.int64)
pairs=list(mons(range(4),2))
d3=list(mons(range(4),3))
from itertools import product
prod3=list(product(range(4),repeat=3))
def reflect(w):
    a=w*u
    den=int(w@a)
    assert 0<den<prime # spacelike, so the reflection preserves time orientation
    return (I-2*np.outer(w,a)*pow(den,-1,prime))%prime
def frames():
    rng=np.random.default_rng(421)
    for _ in range(80):
        M=I
        for j in range(4):
            while True:
                v=rng.integers(-5,6,4,dtype=np.int64)
                if (v*u)@v>0: break
            M=M@reflect(v)%prime
        assert np.array_equal((M.T@np.diag(u)@M)%prime,np.diag(u)%prime)
        yield M
def cubic(M):
    p=np.array([[5,3,0,0],[5,-3,0,0],[5,0,3,0],[5,0,-3,0]])@M.T%prime
    C=np.zeros((10,len(d3)),dtype=np.int64)
    for j in range(4):
        a,b,c=np.delete(p,j,axis=0)
        h=np.zeros(len(d3),dtype=np.int64)
        for i,k,l in prod3:h[d3.index(tuple(sorted([i,k,l])))]+=(a[i]*b[k]*c[l])%prime
        row=np.array([p[j,i]*p[j,k]%prime for i,k in pairs],dtype=np.int64)
        C+=(2*(j>=2)-1)*np.outer(row,h%prime)
    return C%prime
def span(d=5):
    col=list(mons(range(4),d));mul=list(mons(range(4),d-3));L=len(col)
    maps=[[col.index(tuple(sorted(t+z))) for t in d3] for z in mul]
    target=10*L-4*len(list(mons(range(4),d+1)))
    basis={}
    for j,M in enumerate(frames()):
        C=cubic(M)
        for ix in maps:
            A=np.zeros((10,L),dtype=np.int64);A[:,ix]=C
            a=A.ravel()
            while a.any():
                p=np.flatnonzero(a)[0]
                if p not in basis:
                    basis[p]=a*pow(int(a[p]),-1,prime)%prime
                    break
                a=(a-a[p]*basis[p])%prime
        if len(basis)==target:break
    return len(basis),target,j+1
if __name__=='__main__':
    for d in (3,4,5):
        r,n,f=span(d)
        print('degree',d,'rank at least',r,'upper bound',n,'frames',f)
        if d==5:assert r==n
