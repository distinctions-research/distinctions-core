"""One fixed path apparatus in D=2. Results are numerical illustrations of Theorem 18."""
import numpy as np
from scipy.linalg import expm
I=np.eye(2);X=np.array([[0.,1.],[1.,0.]])
Y=np.array([[0.,-1j],[1j,0.]]);Z=np.diag([1.,-1.])
P=np.array([X,Y,Z])
def tridiagonal(v,a):
    return np.diag(v)+np.diag(a,1)+np.diag(a,-1)
def paths():
    rng=np.random.default_rng(3380)
    for i in range(18):
        yield (tridiagonal(rng.uniform(-1,1,4),rng.uniform(-1,1,3)),
               tridiagonal(np.zeros(4),rng.uniform(-1,1,3)))
def scan(q, times):
    G=.81*Z;C=.35*Z+q*X
    pieces=[]
    for A,B in paths():
        H=np.kron(np.eye(4),G)+np.kron(A,I)+np.kron(B,C)
        E,V=np.linalg.eigh(H)
        U=np.einsum('ik,tk,kj->tij',V,np.exp(-1j*times[:,None]*E),V[:2,:].conj().T)
        assert np.linalg.norm(U[-1]-expm(-1j*times[-1]*H)[:,:2])<1e-11
        pieces.append(U.reshape(len(times),4,2,2))
    K=np.concatenate(pieces,axis=1)/np.sqrt(18)
    assert np.max(abs(np.einsum('tnij,tnik->tjk',K.conj(),K)-I))<1e-12
    R=K.reshape(len(times),-1,4)
    J=R.transpose(0,2,1)@R.conj()
    Jend=R[:,3::4].transpose(0,2,1)@R[:,3::4].conj()
    out=np.einsum('tnij,bjk,tnlk->tbil',K,P,K.conj(),optimize=True)
    M=.5*np.einsum('ali,tbil->tab',P,out).real
    opt=np.linalg.svd(M,compute_uv=False)[:,0]
    small=np.linalg.eigvalsh(J)[:,0]
    assert np.all(opt<=1-2*small+1e-11)
    return np.clip(opt,0.,1.),np.maximum(0.,small),np.linalg.eigvalsh(Jend)[:,0]
def main():
    t=np.arange(241)/20
    for q in [0.,.08,.4,1.]:
        d,g,h=scan(q,t)
        print('q=%4g  T=4  optimal %.10f  Choi min %.6g   endpoint min %.6g'%(q,d[80],g[80],h[80]))
        if q:assert max(d[10:])<1 and min(h[20:])>0
        else:assert min(d)>1-1e-12
    print('18 autonomous paths, four transverse couplings, 241 sample times each')
if __name__=='__main__':main()
