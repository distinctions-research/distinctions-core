"""Finite exchange, direct Hilbert evolution and exact closed laws."""
import numpy as np
from math import comb, sqrt
from scipy.special import gammaln
from scipy.sparse import csr_matrix, kron, eye
from scipy.sparse.linalg import expm_multiply
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
bell=np.stack([np.eye(2),*(-1j*pauli)]).reshape(4,4).T/np.sqrt(2)
blocks=np.round([bell.conj().T@np.kron(s,np.eye(2))@bell for s in pauli],10)
def front(L,t):
    h=np.arange(L+1); c,s=np.cos(t),np.sin(t)
    if abs(s)<1e-12:return (h==0).astype(float)
    if abs(c)<1e-12:
        out=np.zeros(L+1)
        out[-1]=1/(L+1) if L%2==0 else 0
        out[-2]=1-out[-1]
        return out
    b=np.exp(gammaln(L+1)-gammaln(h+1)-gammaln(L-h+1)
                +2*h*np.log(abs(s))+2*(L-h)*np.log(abs(c)))
    d=(h-L*s*s)/c
    return b*np.where(h%2,(2*c+d)**2/(h+2),((c+d)**2+s*s)/(h+1))
def counts(L):
    for x in range(L+1):
        for y in range(L-x+1):
            for z in range(L-x-y+1):yield (L-x-y-z,x,y,z)
def E(table,i,j):
    ix={m:a for a,m in enumerate(table)}
    row,col,val=[],[],[]
    for a,m in enumerate(table):
        if not m[j]:continue
        n=list(m);n[j]-=1;n[i]+=1
        row.append(ix[tuple(n)]);col.append(a);val.append(sqrt(n[i]*m[j]))
    return csr_matrix((val,(row,col)),shape=(len(table),)*2)
def simulate(L,times):
    table=list(counts(L)); n=len(table)
    op=[[E(table,i,j) for j in range(4)] for i in range(4)]
    D=sum(kron(s,sum(b[i,j]*op[i][j] for i,j in zip(*np.nonzero(b)))) for s,b in zip(pauli,blocks))
    assert (D-D.getH()).nnz==0
    x0=np.zeros(2*n,complex);x0[0]=1
    h=L-np.array(table)[:,0]
    results=[]
    for t in times:
        x=expm_multiply(-1j*t*D,x0).reshape(2,n)
        hist=np.bincount(h,weights=np.sum(abs(x)**2,axis=0),minlength=L+1)
        np.testing.assert_allclose(hist,front(L,t),atol=2e-10)
        rho=np.array([[np.vdot(x,(op[j][i]@x.T).T) for j in range(4)] for i in range(4)])/L
        assert abs(rho.trace()-1)<1e-9
        results.append(rho)
    return results
def blind(L,t):
    total=0.
    for l in range(L//2+1):
        d=L-2*l+1; m=comb(L,l)-(comb(L,l-1) if l else 0)
        total+=(m/2**L)*8*np.sin(t*d)**2/d**2*(d*d//4)
    return total
def full(L,t):
    from functools import reduce
    D=sum(kron(s, sum(kron(eye(4**j),kron(b,eye(4**(L-1-j)))) for j in range(L))) for s,b in zip(pauli,blocks))
    v=np.zeros(2*4**L,complex);v[0]=1
    x=expm_multiply(-1j*t*D,v)
    psi=x.reshape(2,4**L)@reduce(np.kron,[bell]*L).T
    psi=psi.reshape([2]*(1+2*L)).transpose([0]+list(range(1,2*L+1,2))+list(range(2,2*L+1,2))).reshape(2,2**L,2**L)
    a=np.einsum('pij,pkj->ik',psi,psi.conj());b=np.einsum('pij,pik->jk',psi,psi.conj())
    assert np.linalg.norm(b-np.eye(2**L)/2**L)<1e-10
    assert abs(np.linalg.norm(a-np.eye(2**L)/2**L,ord='nuc')-blind(L,t))<1e-10
    Y=np.array([sum((a//4**j)%4==0 for j in range(L))/L for a in range(4**L)]*2)
    C=1j*(D.multiply(Y[None,:])-D.multiply(Y[:,None]))
    from scipy.sparse import diags
    from scipy.sparse.linalg import eigsh
    defect=C@C-diags(4*Y*(1-Y))
    assert eigsh(defect,k=1,which='LA',return_eigenvectors=False,v0=np.random.default_rng(L).normal(size=2*4**L))[0]<=12/L+1e-8
if __name__=="__main__":
    for L in range(1,5):full(L,.641)
    print("Whole-space evolution, wing states and current inequalities L=1..4 passed")
    for L in [1,2,3,4,7,10,14,20,26,32]:
        rr=simulate(L,[.1,.51,np.pi/4,1.17,np.pi/2])
        print("L",L,"one-pair 0,z at pi/4",rr[2][0,3],"limit 1/6")
    for L in [2,3,16,25,40,200,500,1000,2048,5001]:
        for t in np.linspace(0,np.pi/2,81):
            assert abs(front(L,t).sum()-1)<3e-10
            if L<=500:assert blind(L,t)<=4*comb(L,L//2)/2**L+1e-10
    print("810 histogram normalizations, 50 exact symmetric evolutions and blind bounds passed")
