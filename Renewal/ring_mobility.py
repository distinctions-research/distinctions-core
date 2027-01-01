"""Numerical driven experiment on the ten-packet quotient.

Run python3 -B ring_mobility.py PATH_TO_EXTRACTED_PORTABLE_PACKET
Requires NumPy and SciPy. Graph enumeration follows core/current.py.
Proposal clocks have rate two, so unbiased successful edges have rate
one as in the equilibrium calculation. Every ineligible call is idle.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
from pathlib import Path
import sys
if not __debug__:
    sys.exit('Enable assertions')
root=Path(sys.argv[1] if len(sys.argv)>1 else '.').resolve()
assert (root/'core/cells.py').is_file(), "Supply path to the extracted System Theory archive"
sys.path.insert(0,str(root/'core'))
from scipy.sparse.linalg import bicgstab, LinearOperator
from scipy.special import expit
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
    print(f'Equilibrium projected energy {Xi:.10f}',flush=True)
    del G,A
    p0,q0=rates
    print(f'Channel ceiling {p0*q0/(q0+4*p0):.10f}, seed fraction {1-Xi/p0:.10f}',flush=True)
    for u,v in [(0.02,0.),(0.5,0.),(0.,0.25),(1.,-0.5),(0.5,-0.5)]:
        drive=u+2*v
        rate=2*expit(u*P.astype(float)+v*F.astype(float))
        W=coo_matrix((rate,(b,a)),shape=(V,V)).tocsr()
        out=np.bincount(a,weights=rate,minlength=V)
        rhs=np.ones(V)
        L=diags(out)-W
        mat=LinearOperator((V,V), matvec=lambda x:L@x+x.mean(),dtype=float)
        z=np.exp(-v*D)
        z/=z.mean()
        it=[0]
        def progress(_): it[0]+=1
        z,info=bicgstab(mat,rhs,x0=z,rtol=3e-13,maxiter=6000,callback=progress)
        err=np.abs(L@z).mean()
        print(f'  Residual {err:.2g}, iterations {it[0]}',flush=True)
        assert info==0 and abs(z.mean()-1)<1e-10 and min(z)>0 and err<1e-10
        z/=z.mean()
        w=z[a]*rate
        jp=w@P/V
        jf=w@F/V
        assert abs(jf-2*jp)<1e-9
        if drive==0:
            assert abs(jp)<1e-11 and abs(z/np.exp(-v*D)*np.exp(-v*D).mean()-1).max()<1e-10
            print(f'u={u} v={v} exact tilted start, J_P and J_F vanish.',flush=True)
            continue
        dlog=u*P.astype(float)+v*F.astype(float)+np.log(z[a])-np.log(z[b])
        ell=w.copy()
        np.divide(-w*np.expm1(-dlog),dlog,out=ell,where=(dlog!=0))
        energy=ell@(dlog/drive)**2/(2*V)
        assert abs(jp-drive*energy)<1e-9
        assert jp*drive>0
        print(f'u={u} v={v} A={drive} J_P={jp:.10f} J_F={jf:.10f} energy={energy:.10f}',flush=True)
        if u==0.02:
            assert abs(jp/drive/Xi-1)<0.001
        del W,L,mat,ell,rate,dlog,w


if __name__=="__main__":
    check(10)
