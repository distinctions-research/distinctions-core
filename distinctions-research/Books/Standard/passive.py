"""Passive spectrometer in units g=1. Angles integrate the positive-time output."""
import numpy as np
from numpy.linalg import norm,inv
from scipy.linalg import eigh_tridiagonal
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply
from numpy.polynomial.legendre import leggauss
from functools import lru_cache
@lru_cache(None)
def rule(N):
    x,w=leggauss(N)
    k=(x+1)*(np.pi/2)
    return k,w*np.sin(k)**2
def spectral(B,m,N=200):
    k,w=rule(N)
    z=np.exp(-1j*k)
    R=inv(np.eye(len(B))-z[:,None,None]*B[None,:,:])
    C=np.cos(np.arange(m+1)[:,None]*k)
    return np.einsum('mk,k,kji->mji',C,w,abs(R)**2)
def finite(B,m,t,L,base,end=None):
    x,V=np.linalg.eigh(B); arr=[]
    for b in x:
        d=np.zeros(L+1);d[0]=b
        e,q=eigh_tridiagonal(d,np.ones(L))
        arr.append(q@(np.exp(-1j*t*e)*q[0]))
    u=np.einsum('js,sl,is->lji',V,np.array(arr),V.conj())
    stop=lambda l: L+1-l if end is None else end+1
    return np.array([(u[base:stop(l)].conj()*u[base+l:stop(l)+l]).sum(axis=0).real for l in range(m+1)])
def physical(B,m,t,L,base,end,entrance=1.,device=False):
    # Explicit apparatus including the normally unoccupied modes.
    N=len(B); hops=[]
    def edge(i,j,v):
        hops.extend([(i,j,v),(j,i,np.conj(v))])
    h=[[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]
    for i in range(N):
        for j in range(N):hops.append((i,j,B[i,j]))
    ends=[];p=N
    for i in range(N):
        last=[]
        for r in range(4):
            n=base-1+(r>=2)*m
            edge(i,p,.5*entrance)
            for k in range(n-1):edge(p+k,p+k+1,1)
            last.append(p+n-1);p+=n
        groups=[]
        for j in range(4):
            for r in range(4):edge(last[r],p,h[j][r]/2)
            w=end-base+1
            for k in range(w-1):edge(p+k,p+k+1,1)
            groups.append(slice(p,p+w));p+=w
        for r in range(4):
            nr=L-end-(r>=2)*m
            assert nr>=1
            for j in range(4):edge(groups[j].stop-1,p,h[j][r]/2)
            for k in range(nr-1):edge(p+k,p+k+1,1)
            p+=nr
        ends.append(groups)
    ii,jj,a=zip(*hops)
    M=coo_matrix((a,(ii,jj)),shape=(p,p)).tocsr()
    if device:return M,ends
    u=expm_multiply((-1j*t)*M,np.eye(p,N,dtype=complex))
    P=np.array([[(abs(u[g])**2).sum(axis=0) for g in groups] for groups in ends])
    return P[:,0]-P[:,1],P.sum(axis=1),P[:,2:].sum()
def diagonal_moments(C):
    c=C.sum(axis=1)
    return np.stack([c[l%2]*(1+l%2)+2*c[(2+l%2):l+1:2].sum(axis=0) for l in range(len(c))])
def infer(C,N=200):
    n=C.shape[1]
    d=diagonal_moments(C)
    a=[1.]
    for j in range(1,n+1):
        a.append(-sum(a[j-r]*d[r].sum() for r in range(1,j+1))/j)
    a=np.array(a)
    v=np.array([sum(a[k]*d[l-k] for k in range(l+1)) for l in range(n)])
    z0=-1j;diag=(z0**np.arange(n))@v/(z0**np.arange(n+1)@a)
    k,w=rule(N);z=np.exp(-1j*k)
    Q=abs(np.polynomial.polynomial.polyval(z,a))**2
    S=np.cos(np.arange(n)[:,None]*k)
    intensities=np.zeros((n,n))
    for r,m in enumerate([n,n-1]):
        if m==0:continue
        T=S[:m];W=w*np.sin(k)**r/Q
        g=(T*W)@T.T
        y=(C[:m]+(-1)**r*C[:m].transpose(0,2,1))/2
        b=np.linalg.solve(g,y.reshape(m,-1))
        intensities+=((np.cos(np.arange(m)*np.pi/2)@b)/abs(z0**np.arange(n+1)@a)**2).reshape(n,n)
    return d[1],diag,intensities
def inverse(batch,p=0):
    Bdiag,D,W=infer(batch[0])
    n=len(D);z=-1j
    rest=list(range(n));rest.remove(p)
    t=[];Y=[]
    for C in batch[1:]:
        Bd,_,V=infer(C)
        b=Bd[p]-Bdiag[p]
        s=b*z/(1-b*z*D[p])
        t.append([s.real,-s.imag])
        Y.append((V-W-abs(s)**2*np.outer(W[:,p],W[p]))/2)
    a,b=np.linalg.solve(t,np.array(Y).reshape(2,-1))
    X=(a+1j*b).reshape(n,n)
    R=np.diag(D)
    for i in rest:
        R[i,p]=np.sqrt(W[i,p])
        R[p,i]=X[i,i]/R[i,p]/D[i].conjugate()
    for j in rest:
        for i in rest:
            if i!=j:R[j,i]=(X[j,i]/(R[j,p]*R[p,i])).conjugate()
    return (np.eye(n)-inv(R))/z
def gauge(B,p=0):
    R=inv(np.eye(len(B))+1j*B)
    u=np.exp(-1j*np.angle(R[:,p]));u[p]=1
    return u[:,None]*B*u.conj()[None,:]
def shift(B,x,p=0):
    H=B.copy();H[p,p]+=x;return H
def example():
    return np.array([[0,.24,-.18j],[.24,.12,.27],[.18j,.27,-.08]],complex)
def test():
    rng=np.random.default_rng(716)
    maxerr=0
    for n in [2,3,4,5,6,8,10]:
        for _ in range(3):
            M=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            B=M+M.conj().T; B*=.68/norm(B,2)
            batch=[spectral(shift(B,x),n) for x in [0,.19,-.21]]
            d=diagonal_moments(batch[0])
            for l in range(0,n+1):
                assert np.max(abs(d[l]-np.diag(np.linalg.matrix_power(B,l))))<3e-12
            maxerr=max(maxerr,abs(inverse(batch)-gauge(B)).max())
    print('21 matrices up to n=10. Maximum entry error',format(maxerr,'.5g'))
    assert maxerr<1e-7
    B=example();n=len(B);A=[shift(B,x) for x in [0,.25,-.25]]
    spec=[spectral(H,n) for H in A]
    assert np.max(abs(spec[0][0]-spectral(B.conj(),n)[0]))>1e-3
    print('Chirality, forward and reversed H',spec[0][0,1,0],spec[0][0,0,1])
    print('tau    worst signed moment error    reconstruction error   missing terminal mass')
    for t in (18,36,72,144,288):
        L=4*t+15
        T=[finite(H,n,t,L,4) for H in A]
        missing=max(np.max(1-Q[0].sum(axis=0)) for Q in T)
        e=np.max(abs(inverse(T)-gauge(B)))
        print('%d    %.4g    %.4g   %.4g'%(t,np.max(abs(np.array(T)-spec)),e,missing))
    assert e<.003
    for m in [1,2,3,6]:
        for t in (21,81,163):
            L=64;base=m+3;end=L-2*m-2
            a,b,dark=physical(B,m,t,L,base,end)
            q=finite(B,m,t,L,base,end)
            u=finite(B,0,t,L,base+m,end+m)
            err=np.max(abs(a-q[m]))
            blank=1-b.sum(axis=0)
            assert err<1e-10 and dark<1e-20
            assert np.max(abs(b-(u[0]+q[0])/2))<1e-10
            assert np.max(abs(a.sum(axis=0)-spec[0][m].sum(axis=0))-blank)<1e-10 if m<=3 else True
            print('Two mixers m=%d, t=%d, signed lag residual %.3g, dark %.3g'%(m,t,err,dark))
    def amb(z):
        F=np.array([[1,1,1,1],[1,z,-1,-z],[1,-1,1,-1],[1,-z,-1,z]])/2
        return .4*np.block([[np.zeros((4,4)),F],[F.conj().T,np.zeros((4,4))]])
    assert np.max(abs(spectral(amb(1),10)-spectral(amb(1j),10)))<1e-12
    print('Unchanged full static records, different internal loop phase')
if __name__=='__main__':np.random.seed(42);test()
