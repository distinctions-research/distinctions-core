"""Finite audits. Run python check.py with NumPy and SciPy. No external data needed."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply
from scipy.optimize import brentq
from itertools import product
from math import log2
if not __debug__: raise RuntimeError('Keep checks enabled')
def mat(n):
    # Generate the cyclic table independently, by moving the vacancy down one port.
    L=n*(n-1);dim=2*n*L
    rows=[];cols=[];vals=[]
    claim=list(range(1,n));hole=0
    for k in range(L):
        links=[(i,n+(i+j)%n) for i in range(n) for j in (0,1)]
        links+=list(enumerate([n+j for j in claim],1))
        for a,b in links:
            rows.append(k*2*n+a);cols.append(k*2*n+b);vals.append(1)
        for x in range(2*n):
            rows.append(k*2*n+x);cols.append(((k+1)%L)*2*n+x);vals.append(-.4j)
        w=claim.index((hole-1)%n)
        claim[w],hole=hole,claim[w]
    assert hole==0 and claim==list(range(1,n))
    g=coo_matrix((vals,(rows,cols)),shape=(dim,dim)).tocsr()
    psi=np.zeros(dim,complex);psi[1:n]=(-1.)**np.arange(1,n)/np.sqrt(n-1)
    return g-g.conj().T,psi

def balanced(n):
    g,z=mat(n)
    def white(t):
        out=expm_multiply(t*g,z,traceA=0.)
        assert abs(np.linalg.norm(out)-1)<1e-10
        return np.linalg.norm(out.reshape(-1,2*n)[:,n:])**2
    p=white(np.pi/2)
    t=brentq(lambda t:white(t)-.5,0,np.pi/2);w=white(t)
    assert abs(w-.5)<1e-10
    P=np.eye(4)[[0,3]].sum(0)/np.sqrt(2)
    F=np.eye(4)[[1,2]].sum(0)/np.sqrt(2)
    z0,z1=np.diag([1.,0]),np.diag([0.,1])
    full=(1-w)*np.kron(np.outer(P,P),z0)+w*np.kron(np.outer(F,F),z1)
    CX=np.eye(8)[[0,3,2,1,4,7,6,5]]
    def tr(a):return np.trace(a.reshape(4,2,4,2),axis1=1,axis2=3)
    rho=tr(full)
    spec=np.linalg.eigvalsh(rho.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4))
    assert np.allclose(spec,[0,0,.5,.5],atol=1e-10)
    before=P@rho@P;after=P@tr(CX@full@CX)@P
    assert abs(before-.5)<1e-10 and abs(after-1)<1e-10
    print(f'N={n} crossing ht={t:.8f}, white at pi/2={p:.8f}, F without flag={before:.8f}, with flag={after:.8f}')

def trace_keep(R,n,A):
    U=list(A);V=[i for i in range(n) if i not in A];d=2**len(U);r=2**len(V)
    axes=U+V+[n+i for i in U+V]
    return R.reshape([2]*(2*n)).transpose(axes).reshape(d,r,d,r).trace(axis1=1,axis2=3)
def entropy(m):
    z=np.linalg.eigvalsh(m);z=z[z>1e-14];return float(-z@np.log2(z))
def h(p):
    if p<=1e-14:return 0
    return -p*log2(p)-(1-p)*log2(1-p)
def test():
    rng=np.random.default_rng(671)
    # All possible binary endpoint signs. Each permanent edge is included once.
    count=0
    for n in range(2,9,2):
        for z in product([0,1],repeat=2*n):
            b,w=z[:n],z[n:]
            masks=[(b[i]^w[i],b[i]^w[(i+1)%n]) for i in range(n)]
            for k in [0,1]: assert sum(sum(r) for r in masks[k::2])%2==sum(w)%2
            count+=1
    print(count,'sign configurations passed both parity laws')
    Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1]);total=0
    for n in range(1,7):
        d=2**n;Id=np.eye(d)
        for _ in range(4):
            W=np.array([[1.]])
            for j in range(n):
                a=rng.uniform(-np.pi,np.pi);W=np.kron(W,Y*np.sin(a)+Z*np.cos(a))
            S=(Id+W)/d
            assert abs(n-entropy(S)-1)<1e-9
            for j in range(n):
                p=np.arange(d)^(1<<j)
                assert np.allclose(S[np.ix_(p,p)],(Id-W)/d)
            for bits in range(d-1):
                A=[k for k in range(n) if bits>>k&1]
                r=trace_keep(S,n,A)
                assert np.allclose(r,np.eye(len(r))/len(r))
                total+=1
    print(total,'proper quantum witness subsets tracial')
    count=0
    for n in range(2,6):
        d=2**n
        for _ in range(12):
            k=int(rng.integers(1,d+1))
            a=rng.normal(size=(d,k))+1j*rng.normal(size=(d,k))
            S=a@a.T.conj();S/=np.trace(S);C=n-entropy(S)
            for i in range(n):
                p=np.arange(d)^(1<<(n-1-i))
                err=.5-.25*abs(np.linalg.eigvalsh(S-S[np.ix_(p,p)])).sum()
                R=trace_keep(S,n,[j for j in range(n) if j!=i])
                assert n-1-entropy(R)<=C-1+h(err)+1e-9;count+=1
    print(count,'approximate entropy bounds with optimal binary tests checked')
if __name__=='__main__':
    test()
    for n in (6,12,24):balanced(n)
