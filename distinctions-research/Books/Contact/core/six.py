"""Supplementary two-line and two-dimensional cut certificates on six sites."""
from seven import p,tree_list,basis,rank,roots,kernel
import numpy as np,sys,itertools as it
from pathlib import Path
n=6;D=64
terms,P,S,T=basis(n)
assert len(terms)==154
def make(E,seed):
    A=np.zeros((D,D),dtype=np.int64)
    x=seed
    for j,term in enumerate(terms):
        if len(term)==2 and tuple(i for i,u in term) not in E: continue
        x=(1664525*x+1013904223)%(1<<32)
        A[np.arange(D),P[j]]+=(x%p)*S[j]
    return A%p
def box(A,t):
    B=A-t*np.eye(D,dtype=np.int64)
    v=kernel(B);w=kernel(B.T)
    if v is None or w is None or w@v%p==0:return None
    return np.outer(v,w)*pow(int(w@v%p),-1,p)%p
def linear(R):
    # Column j = vec(B_j R - R B_j) for signed permutation basis
    A=R[P,:]*S[:,:,None]
    return ((A-((R.T[P,:]*S[:,:,None])*T[:,None,None]).transpose(0,2,1))%p).reshape(len(T),-1).T
def data(E,seed,t,r):
    assert t!=r
    A=make(E,seed)
    p1,p2=box(A,t),box(A,r)
    v=p1[:,np.flatnonzero(p1.any(axis=0))[0]]
    assert rank((v[P[:19]]*S[:19]).T % p)==19
    f,h=linear(p1),linear(p2)
    # Use integer linear sketch on rows for a smaller certificate.
    # Each positive rank found gives a lower bound on the original matrix.
    rng=np.random.default_rng(951)
    J=rng.integers(0,p,size=(180,D*D),dtype=np.int64)
    x,y=(J@f)%p,(J@h)%p
    z=np.block([[x,np.zeros_like(x[:,:19])],[y,y[:,:19]]])
    return rank(x+y),rank(z),rank(x[:,:19])
def find(E,base):
    for seed in range(base,base+120):
        A=make(E,seed)
        ev=[x for x in roots(A) if box(A,x) is not None]
        for t,r in it.combinations(ev,2):
            out=data(E,seed,t,r)
            if out==(152,170,18):return seed,t,r
            print(seed,out,flush=True)
    raise RuntimeError(E)
if __name__=='__main__':
    assert __debug__
    trees=tree_list(n)
    assert len(trees)==6
    file=Path(__file__).with_name('witnesses6.txt')
    if '--find' in sys.argv:
        recs=[]
        for i,E in enumerate(trees):
            rec=find(E,202+300*i)
            print(i,E,rec,flush=True);recs.append(rec)
        file.write_text(''.join('%d %d %d\n'%z for z in recs))
    else:recs=[tuple(map(int,line.split())) for line in file.read_text().splitlines()]
    assert len(recs)==6
    for E,z in zip(trees,recs):
        out=data(E,*z)
        assert out==(152,170,18)
        print(''.join(str(i) for i,_ in E),z,out,flush=True)

