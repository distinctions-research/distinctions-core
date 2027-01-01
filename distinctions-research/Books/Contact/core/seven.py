"""Finite field certificates for the eigenstate lemmas, all trees on seven qubits.
Needs Python 3.10+, NumPy. The real basis I,X,Y',Z spans the complexification
of Hermitian one- and two-site operators. Y'=XZ is real antisymmetric.
All matrix arithmetic is exact in F_1009. Products use signed 64-bit integers.
"""
import numpy as np, itertools as it, sys
from pathlib import Path
p=1009
assert all(p%i for i in range(2,32))
def name(n,E):
    N=[[] for _ in range(n)]
    for u,v in E: N[u].append(v);N[v].append(u)
    def rooted(i,parent):
        return '('+''.join(sorted(rooted(j,i) for j in N[i] if j!=parent))+')'
    return min(rooted(i,-1) for i in range(n))
def tree_list(n):
    # Delete a leaf to see completeness. The sorted list of rooted subtree
    # names determines the rooted tree, so the minimum is a complete invariant.
    ts=[()]
    for i in range(1,n):
        next_trees={}
        for tree in ts:
            for j in range(i):
                E=tree+((j,i),)
                next_trees.setdefault(name(i+1,E),E)
        ts=list(next_trees.values())
    return ts

def reduce(A):
    # forward elimination over the prime field
    A=A.copy()%p
    i=0;J=[]
    for j in range(A.shape[1]):
        non=np.flatnonzero(A[i:,j])
        if not len(non): continue
        k=i+non[0]
        if k!=i:A[[i,k]]=A[[k,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        v=A[i+1:,j].copy()
        if v.any():
            A[i+1:,j:]=(A[i+1:,j:]-v[:,None]*A[i,j:])%p
        J.append(j);i+=1
        if i==A.shape[0]:break
    return A,J
def rank(A):return len(reduce(A)[1])
def kernel(A):
    R,J=reduce(A)
    if len(J)!=A.shape[1]-1:return None
    v=np.zeros(A.shape[1],np.int64)
    v[(set(range(len(v)))-set(J)).pop()]=1
    for i,j in reversed(list(enumerate(J))):
        v[j]=-(R[i]@v)%p
    assert np.all((A@v)%p==0)
    return v
def roots(A):
    # Optional discovery. The verifier below does not trust the search.
    B=A.copy()%p;n=len(B)
    for j in range(n-2):
        non=np.flatnonzero(B[j+1:,j])
        if not len(non):continue
        k=j+1+non[0]
        B[[k,j+1]]=B[[j+1,k]]
        B[:,[k,j+1]]=B[:,[j+1,k]]
        w=B[j+2:,j]*pow(int(B[j+1,j]),-1,p)%p
        B[j+2:]=(B[j+2:]-w[:,None]*B[j+1])%p
        B[:,j+1]=(B[:,j+1]+B[:,j+2:]@w)%p
    x=np.arange(p,dtype=np.int64)
    f=np.empty((n+1,p),dtype=np.int64);f[0]=1
    for j in range(n):
        z=1;u=np.zeros(j,dtype=np.int64)
        for k in range(j-1,-1,-1):
            z=z*B[k+1,k]%p
            u[k]=B[k,j]*z%p
        f[j+1]=((x-B[j,j])*f[j]-u@f[:j])%p
    return np.flatnonzero(f[n]==0).tolist()

def basis(n):
    q=np.arange(1<<n,dtype=np.int64)
    terms=[()]
    for k in (1,2):
        for S in it.combinations(range(n),k):
            for choice in it.product((1,2,3),repeat=k):
                terms.append(tuple(zip(S,choice)))
    perm=[];sg=[];T=[]
    for term in terms:
        flip=sum(1<<i for i,u in term if u&1)
        cols=q^flip
        sign=np.ones_like(q)
        for i,u in term:
            if u&2:sign*=1-2*((cols>>i)&1)
        perm.append(cols);sg.append(sign);T.append(-1 if sum(u==3 for i,u in term)%2 else 1)
    return terms,np.array(perm),np.array(sg),np.array(T)
n=7;D=1<<n;Id=np.eye(D,dtype=np.int64)
terms,P,S,T=basis(n)
assert len(terms)==211 and np.all((P>=0)&(P<D))
def make(E,seed):
    # Fixed integer recipe. Entries of G are unrestricted only on the tree.
    A=np.zeros((D,D),dtype=np.int64)
    x=seed
    for j,term in enumerate(terms):
        if len(term)==2 and tuple(i for i,u in term) not in E:continue
        x=(1664525*x+1013904223)%(1<<32)
        A[np.arange(D),P[j]]+=(x%p)*S[j]
    return A%p
def orbit(v):return (v[P]*S%p).T
def eig(A,t):
    B=A-t*Id
    v=kernel(B);w=kernel(B.T)
    if v is None or w is None or w@v%p==0:return None
    return v,w
def verify(E,seed,t,r):
    A=make(E,seed)
    assert t!=r
    v,w=eig(A,t);u,_=eig(A,r)
    O=orbit(v)
    joint=rank(np.vstack((O,orbit(w)*T)))
    single=rank(np.hstack((O[:,:22],orbit(u)[:,:22])))
    assert (joint,single)==(210,44),(joint,single)
    return joint,single
def find(E,base):
    for seed in range(base,base+120):
        A=make(E,seed)
        ev=[x for x in roots(A) if eig(A,x) is not None]
        if len(ev)>=2:
            for t,r in it.permutations(ev,2):
                try:verify(E,seed,t,r);return seed,t,r
                except AssertionError:continue
    raise RuntimeError(E)
if __name__=='__main__':
    assert __debug__
    trees=tree_list(n)
    assert len(trees)==11
    file=Path(__file__).with_name('witnesses.txt')
    if '--find' in sys.argv:
        data=[]
        for i,E in enumerate(trees):
            rec=find(E,101+300*i)
            print(i,E,rec,flush=True);data.append(rec)
        file.write_text(''.join('%d %d %d\n'%z for z in data))
    else:
        data=[tuple(map(int,line.split())) for line in file.read_text().splitlines()]
        assert len(data)==len(trees)
    for E,z in zip(trees,data):
        print(''.join(str(i) for i,_ in E),z,verify(E,*z),flush=True)

