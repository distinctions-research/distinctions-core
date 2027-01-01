"""Exact base rank certificates for the two-center theorem.

Run from any directory with Python and NumPy. This imports the explicit
basis, tree list, prime-field operations and matrix recipe from core/seven.py.
All computations use integer arithmetic modulo 1009. No numerical rank test.
"""
import sys
import json
from pathlib import Path
import numpy as np
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'core'))
sys.dont_write_bytecode = True
from seven import p, tree_list, make, eig, orbit, T, Id, D

def rank(A):
    # Reduce only touched pivot rows and columns. Before a reduction every
    # entry has magnitude below (1+number of columns)*p**2 < 3*10**8.
    A=A.copy()%p
    i=0
    for j in range(A.shape[1]):
        A[i:,j]%=p
        nz=np.flatnonzero(A[i:,j])
        if not len(nz):continue
        k=i+nz[0]
        if i!=k:A[[k,i]]=A[[i,k]]
        row=A[i,j+1:]%p*pow(int(A[i,j]),-1,p)%p
        A[i+1:,j+1:]-=A[i+1:,j,None]*row
        i+=1
        if i==A.shape[0]:break
    return i

def product(factors):
    acc = np.ones(1,dtype=np.int64)
    for f in factors:
        acc = np.convolve(acc,f)%p
    return acc

def coprime_derivative(f):
    a,b=f.copy(),f[1:]*np.arange(1,len(f))%p
    while len(b):
        b=b*pow(int(b[-1]),-1,p)%p
        for j in reversed(range(len(b)-1,len(a))):
            a[j-len(b)+1:j+1] -= (a[j]%p)*b
        a,b=b,np.trim_zeros(a[:len(b)-1]%p,'b')
    return len(a)==1

def simple_spectrum(A,f):
    # A full Krylov basis and a degree-D monic recurrence give charpoly f.
    assert len(f)==D+1 and f[-1]==1
    assert coprime_derivative(f)
    for w in Id:
        arr=[w]
        for _ in range(D): arr.append(A@arr[-1]%p)
        Q=np.stack(arr,axis=1)
        assert not (Q@f%p).any()
        if rank(Q[:,:D])==D:return
    raise AssertionError("No cyclic basis vector")

def evaluate(powers,q):
    # Evaluate a polynomial in blocks. 'powers' contains I through A^r.
    r=len(powers)-1
    acc=np.zeros_like(Id)
    for k in reversed(range(0,len(q),r)):
        acc=powers[-1]@acc%p
        for j,c in enumerate(q[k:k+r]):acc+=c*powers[j]
        acc%=p
    return acc

def verify(edges,rec):
    # Each packed certificate gives a seed, two rational eigenvalues,
    # factors in increasing degree order internally, and two disjoint
    # index sets specifying the factors assigned to each hub.
    seed,i,j,raw,sa,sb=rec
    A=make(edges,seed)
    fs=[np.array(x,dtype=np.int64) for x in raw]
    assert all(len(f)>=2 and f[-1]==1 and np.all((0<=f)&(f<p)) for f in fs)
    assert 0<=i<p and 0<=j<p and i!=j
    assert len(set(sa+sb))==len(sa)+len(sb)
    assert set(sa+sb)<=set(range(len(fs)))
    fi=np.array([-i%p,1],dtype=np.int64)
    fj=np.array([-j%p,1],dtype=np.int64)
    simple_spectrum(A,product([fi,fj]+fs))
    powers=[Id,A]
    for _ in range(11): powers.append(A@powers[-1]%p)
    rows=[]
    for t,s in [(i,sa),(j,sb)]:
        v,w=eig(A,t)
        # The two hubs themselves are exempt in both systems. No equation
        # is imposed between them. q annihilates every exempt eigenspace.
        exempt=product([fi,fj]+[f for k,f in enumerate(fs) if k not in s])
        q=evaluate(powers,exempt)
        rows.extend([q@orbit(v)%p,q.T@(orbit(w)*T)%p])
    rows=np.vstack(rows)
    assert rows.shape==(512,211)
    r=rank(rows)
    assert r==209,(edges,seed,r)
    a=sum(len(fs[k])-1 for k in sa)
    b=sum(len(fs[k])-1 for k in sb)
    return max(a,59),118-b

if __name__=='__main__':
    if not __debug__: raise SystemExit("Please enable assertions.")
    assert D==128 and p==1009
    trees=tree_list(7)
    packs=json.loads((here/'double_stars.json').read_text())
    assert len(packs)==len(trees)==11
    assert sum(map(len,packs))==67
    for idx,(edges,pack) in enumerate(zip(trees,packs)):
        covered=set()
        intervals=[]
        for rec in pack:
            a,b=verify(edges,rec)
            covered.update(range(a,b+1))
            intervals.append((a,b))
        assert covered==set(range(59,119))
        print('tree',idx,'rank 209 intervals',intervals,flush=True)
    print('Verified',sum(map(len,packs)),'certificates covering 11 x 60 cases.')
