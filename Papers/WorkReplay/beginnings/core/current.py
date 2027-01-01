"""Exhaustive 10-packet quotient. All words, all observable work parities.
Compress invariant complements on even and odd sublattices. Numerical Poisson
solve and residual. Positivity in large systems is proved by local loops."""
import numpy as np
from cells import apply,offer,metrics
from counts import shape,pivot,up
from collections import deque
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import cg
def check(N):
    start=(1,2,1)+(0,)*(N-3)
    words={start:0};q=deque([start]);rows=[]
    z0=(0,)*N
    while q:
        w=q.popleft()
        for i in range(N):
            for k in 'TPF':
                if not offer(w,i,k):continue
                (v,z),p,f=apply((w,z0),i,k)
                if v not in words:
                    words[v]=len(words);q.append(v)
                rows.append((words[w],words[v],i,k,p,f,sum(a<<j for j,a in enumerate(z))))
    assert len(words)==sum(shape(N,k) for k in range(1,N//4+1))
    n=1<<(N-2);V=n*len(words)
    ids=np.arange(n,dtype=np.int32); wbits=ids<<2
    a,b=[],[];P=[];F=[]
    even=sum(1<<j for j in range(0,N,2))
    for r,s,i,k,p,f,d in rows:
        sub=ids
        if k=='F':sub=ids[((wbits>>((i-1)%N))^(wbits>>((i+1)%N)))&1==0]
        if d&1:d^=even
        if d&2:d^=(even<<1)
        a.append(r*n+sub);b.append(s*n+(sub^(d>>2)))
        P.append(np.full(len(sub),p,dtype=np.int8));F.append(np.full(len(sub),f,dtype=np.int8))
    a,b,P,F=map(np.concatenate,(a,b,P,F))
    D=np.repeat(np.array([metrics(w)[2] for w in words]),n)
    assert np.all(D[b]-D[a]==2*P-F)
    rates=[(h*h).sum()/2/V for h in (P,F)]
    expect=[float(sum(shape(N,k)*fn(N,k) for k in range(1,N//4+1))/len(words)) for fn in [pivot,lambda n,k:2*up(n,k)]]
    assert np.allclose(2*np.array(rates),expect)
    G=coo_matrix((np.ones(len(a)),(a,b)),shape=(V,V)).tocsr()
    assert (G-G.T).nnz==0
    A=diags(np.bincount(a).astype(float))-G
    bp,bf=[np.bincount(a,weights=h,minlength=V) for h in (P,F)]
    assert np.all(A@D==bf-2*bp)
    x,info=cg(A,bp,rtol=1e-10,maxiter=4000)
    assert info==0
    tol=np.linalg.norm(A@x-bp)/np.linalg.norm(bp)
    assert tol<1.1e-10
    Xi=rates[0]-bp@x/V
    assert abs(Xi-((P+x[b]-x[a])**2).sum()/2/V)<1e-10
    assert abs(2*Xi+bf@x/V)<1e-9
    print(N,'packets.',len(words),'words.',V,'states.',len(a),'directed moves.')
    print('First derivative of pivot response to collision %.8f'%(-bp@bf/V/rates[1]))
    print('p %.8f q %.8f cycle norm squared %.8f'%(*rates,Xi))
    print('Response rows P,F. Seed columns P,F. Relative residual < 1.1e-10.')
    for h,j in [(-1+Xi/rates[0],2*Xi/rates[1]),(2*Xi/rates[0],-1+4*Xi/rates[1])]:
        print('%.8f %.8f'%(h,j))
if __name__=='__main__':check(10)
