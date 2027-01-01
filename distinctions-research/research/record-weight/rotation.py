"""Independent finite constructors on the normalized occupation basis, no tensors of size 4^L."""
from math import comb,sqrt,lgamma,exp
from itertools import product
import numpy as np
from scipy.linalg import eigh,expm,block_diag
from scipy.optimize import brentq
from functools import lru_cache
rng=np.random.default_rng(143)
def word(n,d=4):
    if d==1: yield (n,);return
    for i in range(n+1):
        for w in word(n-i,d-1):yield (i,)+w
@lru_cache(None)
def ann(n):
    small={k:i for i,k in enumerate(word(n-1))}
    large=list(word(n));b=np.zeros((4,len(small),len(large)))
    for j,w in enumerate(large):
        for i,a in enumerate(w):
            if a:
                v=list(w);v[i]-=1;b[i,small[tuple(v)],j]=sqrt(a)
    return b
def gen(n,x):
    b=ann(n)
    return sum(x[i,j]*(b[i].T@b[j]) for i,j in product(range(4),repeat=2) if x[i,j]!=0)
def rise(n):return np.vstack(ann(n+1))/sqrt(n+1)
def power(n,x):
    return np.array([exp((lgamma(n+1)-sum(lgamma(a+1) for a in w))/2)*np.prod(x**np.array(w)) for w in word(n)])
Pau=[np.array(x) for x in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
magic=np.column_stack([a.flatten()/sqrt(2) for a in [np.eye(2)]+[-1j*p for p in Pau]])
def bell(n):
    As=[gen(n,np.kron(p,np.eye(2))) for p in Pau]
    Z=sum(a@a for a in As).real
    e,O=eigh(Z)
    k=np.rint(np.sqrt(1+e)-1).astype(int)
    assert np.max(abs(e-k*(k+2)))<1e-8
    dec=(n-k)//2
    mult=np.array([comb(n,i)-(comb(n,i-1) if i else 0) for i in dec])
    t=(O*(mult/(k+1)/2**n))@O.T
    assert abs(t.trace()-1)<1e-10
    return As,k,O,t
def trprod(A,B):return (A.T*B).sum().real
def check(n,cut=None):
    As,k,O,t=bell(n)
    X=As[0];Y=gen(n,np.kron(Pau[1],Pau[2]));T=gen(n,np.kron(Pau[2],Pau[2]))
    R=X@Y+Y@X
    assert np.isclose(np.trace(t@(T@R-R@T)),4j*n*(n-1)/3)
    U=rise(n)
    assert np.allclose(U.T@U,np.eye(len(U.T)))
    P=U@U.T
    W=np.kron(np.eye(4)/4,t)
    WW=P@W@P
    _,_,_,tp=bell(n+1)
    assert np.min(np.linalg.eigvalsh(tp-U.T@W@U))>-1e-9
    assert np.isclose(trprod(W,P),(n+4)/(4*n+4))
    bell0=magic[:,0]
    for x in rng.normal(size=(5,4)):
        x=magic@(x/np.linalg.norm(x))
        z=np.kron(x,power(n,x));assert np.linalg.norm(P@z-z)<1e-10
    if cut is None:return
    low=O[:,k<=cut];A=block_diag(*([low@low.T]*4))
    span,sv,_=np.linalg.svd(A@U,full_matrices=False)
    B=span[:,sv>1e-8]
    P0=np.eye(len(A))-A+B@B.T
    S=block_diag(*([(O*np.maximum(k,cut))@O.T]*4))
    assert np.allclose(P0@P,P) and np.allclose(P0@P0,P0)
    Wlow=A@W@A
    K=P0@Wlow-Wlow@P0
    assert np.linalg.norm(S@K-K@S)+np.linalg.norm(S@P0-P0@S)<1e-8
    slope=np.linalg.norm(K)**2
    assert np.isclose(trprod(W,K@P0-P0@K),-slope,atol=1e-12)
    err=trprod(W,P0-P)
    # Solve for an actual rotation where finite-size data admit cancellation.
    l,V=eigh(1j*K)
    C=(V.conj().T@W@V).T*(V.conj().T@P0@V)
    def f(z):return np.sum(C*np.exp(-1j*z*(l[:,None]-l[None,:]))).real-(n+4)/(4*n+4)
    assert np.isclose(f(0),err)
    print('L,cut,excess,slope',n,cut,round(err,8),round(slope,8))
    samples=np.linspace(0,3/max(l),120)
    roots=[z for z in samples if f(z)<0]
    if not roots:return False
    z=brentq(f,0,roots[0],xtol=1e-12)
    R=(V*np.exp(-1j*z*l))@V.conj().T
    E=R@P0@R.conj().T
    assert np.allclose(E@E,E) and abs(trprod(W,E-P))<1e-9
    assert np.linalg.norm(S@E-E@S)<1e-8
    miss=1-trprod(tp,U.T@E@U)
    shuffled=trprod(WW,E-P)+trprod((np.eye(len(P))-P)@W@(np.eye(len(P))-P),E-P)
    # For permutation-twirled input only this block and extra outside-D terms matter.
    # Full twirl dilutes the hook block by 1/n for a single defect; complement outside D rejected.
    full_shuffle=trprod(WW,E-P)+(shuffled-trprod(WW,E-P))/n
    assert miss>0 and miss<=(z*np.linalg.norm(K,2))**2+1e-9
    for x,y in rng.normal(size=(36,2,4)):
        x=magic@(x/np.linalg.norm(x));y=magic@(y/np.linalg.norm(y))
        r=np.abs(np.vdot(x,y))**2
        v=np.kron(y,power(n,x))
        assert abs(np.vdot(v,(E-P)@v).real-miss*(1-4*r)/3)<2e-9
    print('actual rotation, worst miss, shuffled excess',round(z,7),round(miss,9),round(full_shuffle,9))
    return True
if __name__=='__main__':
    wins=0
    for n in range(2,9):
        if n<4:check(n)
        else:wins+=bool(check(n,n-2))
    print('Small cancelling examples',wins)
