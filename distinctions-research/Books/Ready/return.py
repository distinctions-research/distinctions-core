"""Reproduce finite reset-order calculations. NumPy and SciPy, no data files."""
import numpy as np
from scipy.linalg import expm
from itertools import product
from math import log

rng = np.random.default_rng(490)
adj = lambda x: x.conj().T
op = lambda x: np.linalg.norm(x, 2)
def pure(x):
    return np.outer(x, x.conj())
def herm(n):
    x=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    x=x+adj(x)
    return x/op(x)
def vec(n):
    v=rng.normal(size=n)+1j*rng.normal(size=n)
    return v/np.linalg.norm(v)
def apply_legs(vector,mat,dims,indices):
    a=np.asarray(indices)
    other=[i for i in range(len(dims)) if i not in a]
    order=list(indices)+other
    v=vector.reshape(dims).transpose(order).reshape(len(mat),-1)
    return (mat@v).reshape([dims[i] for i in order]).transpose(np.argsort(order)).ravel()
def mdiff(A,B):
    return np.linalg.norm(A-B,'nuc')/2
def bern(p):
    return sum(-x*log(x) for x in (p,1-p) if x>0)

def calibrated():
    # Pulse and returns on random finite registers. Test the analytic compression.
    n,k=5,4
    I=np.eye(n+k)
    J=I[:,:n]
    U=I[:,n:]
    P=np.diag([1.,1,0,0,0])
    worst=0.
    for _ in range(20):
        H=herm(n+k)
        G=adj(U)@H@J
        A,B=[J@P@J.T+U@((np.eye(k)+herm(k))/2)@U.T for _ in range(2)]
        for s in [.01,.2,.7,1.]:
            W=expm(-1j*s*H)@J
            delta=adj(W)@(A-B)@W
            R=U@U.T@W
            worst=max(worst,op(delta-adj(R)@(A-B)@R))
            assert op(delta)<=op(R)**2+1e-12
            assert op(R)<=s*op(G)+1e-12
    assert worst<1e-12
    print("80 calibrated compression checks. Largest operator residual %.4g"%worst)
    for e in [0.,1e-6,.01,.2]:
        p=np.array([0.,1,0])
        a,b=[pure(p)+pure(np.array([np.sqrt(e),0,r*np.sqrt(1-e)])) for r in [-1,1]]
        for s in [.02,.4,1.]:
            y=np.array([np.cos(s),0,np.sin(s)])
            assert abs(abs(y@(a-b)@y)-4*np.sqrt(e*(1-e))*np.sin(s)*np.cos(s))<1e-12
    print("Approximate calibration examples passed")

def race():
    n=4;I=np.eye(n);P0=np.diag([1.,1,0,0])
    X=np.array([[0,1],[1,0]])
    SWAP=np.eye(4)[[0,2,1,3]]
    def returns(F,P,s,v):
        Q=I-P
        V=expm(-1j*s*F)
        W=np.kron(Q,np.eye(2))+np.kron(P,X)
        T=np.kron(I,np.diag([1,0]))+np.kron(V,np.diag([0,1]))
        x=np.kron(v,np.array([1,1,0,0])/np.sqrt(2))
        x=apply_legs(x,T@W,(n,2,2),[0,1])
        out=[]
        for ordering in ['du','ud']:
            y=x.copy()
            for tag in ordering:
                y=apply_legs(y,SWAP if tag=='d' else W,(n,2,2),[1,2] if tag=='d' else [0,1])
            y=y.reshape(n,4);out.append(y@adj(y))
        M=Q+P@V@P
        assert op(out[0]-pure(Q@v)-pure(V@P@v))<1e-12
        assert op(out[1]-pure(M@v)-pure(Q@V@P@v))<1e-12
        return out
    worst=0.
    for _ in range(16):
        F=herm(n)
        for P in (P0,I-P0):
            Q=I-P
            psi=P@vec(n);psi/=np.linalg.norm(psi)
            phi=Q@vec(n);phi/=np.linalg.norm(phi)
            Y=1j*(np.outer(phi,psi.conj())-np.outer(psi,phi.conj()))
            for s in [0.,.1,.9]:
                V=expm(-1j*s*F);u=V@psi
                E,L=returns(F,P,s,psi)
                worst=max(worst,abs(mdiff(E,L)-np.linalg.norm(P@u)*np.linalg.norm(Q@u)))
                d=0.
                for r in [-1,1]:
                    E,L=returns(F,P,s,(psi+r*phi)/np.sqrt(2))
                    d+=r*np.trace(Y@(E-L)).real/4
                worst=max(worst,abs(abs(d)-abs(np.vdot(psi,u).imag)/2))
            h=max(op(P@F@P)/2,op(Q@F@Q)/2,op(P@F@Q))
            assert op(F)/3-1e-11<=h<=op(F)+1e-11
    assert worst<1e-12
    print("Explicit swap and inverse write. Largest probability residual %.4g"%worst)
    for F,expected in [(np.array([[2.,1],[1,2]]),1/3),(X,1)]:
        assert abs(max(abs(F[0,0])/2,abs(F[1,1])/2,abs(F[0,1]))/op(F)-expected)<1e-12
    print("Both sharp slope constants attained")

def flags():
    n=4;k=3;D=k+1
    I=np.eye(n);L=np.eye(D);T=np.eye(3)
    A=np.kron(pure(L[0]),T)+np.kron(np.eye(D)-pure(L[0]),T[[1,0,2]])
    B=np.kron(pure(L[0]),T)+np.kron(np.eye(D)-pure(L[0]),T[[2,1,0]])
    F=[np.diag([0.,1,1,1])@herm(n)@np.diag([0.,1,1,1]) for _ in range(k)]
    G=sum(np.kron(x,np.outer(L[j],L[0])+np.outer(L[0],L[j])) for j,x in enumerate(F,1))
    K=sum(x@x for x in F);w,R=np.linalg.eigh(K)
    worst=0.
    for v in [I[0],vec(n),vec(n)]:
        for s in [.01,.2,.5]:
            x=expm(-1j*s*G)@np.kron(v,L[0])
            ell=np.sum(abs(adj(R)@v)**2*np.sin(s*np.sqrt(w.clip(0)))**2)
            assert ell>=4/np.pi**2*s*s*np.vdot(v,K@v).real-1e-12
            laws=[]
            for U,j in [(B@A,1),(A@B,2)]:
                z=np.kron(I,U)@np.kron(x,T[0])
                p=(abs(z.reshape(-1,3))**2).sum(axis=0)
                laws.append(p)
                worst=max(worst,max(abs(p-((1-ell)*T[0]+ell*T[j]))))
            p0=.32;mix=p0*laws[0]+(1-p0)*laws[1]
            info=sum(r*sum(a*log(a/b) for a,b in zip(p,mix) if a>0) for r,p in zip([p0,1-p0],laws))
            assert abs(info-ell*bern(p0))<1e-12
    assert worst<1e-12
    print("Noncommuting constraints, common kernel and flag information. Residual %.4g"%worst)
    N=8;K=3
    for word in product(range(2),repeat=N):
        seen=np.zeros((N,2),int)
        for start in range(N):
            packet=[word[(start+j)%N] for j in range(K)]
            for j in range(N):
                offset=(j-start)%N
                if offset<K:seen[j,packet[offset]]+=1
        assert np.array_equal(seen,K*np.eye(2)[list(word)])
    print("All 256 histories reproduce single-question marginals by cyclic block storage")

def autonomous():
    # Local latch, pointer and coherent schedule label. The two order alternatives
    # occupy orthogonal schedule sectors of one fixed Hamiltonian.
    I=np.eye(3);s=.31;P=np.diag([1.,0]);Q=np.eye(2)-P
    A=np.kron(P,I)+np.kron(Q,I[[1,0,2]])
    B=np.kron(P,I)+np.kron(Q,I[[2,1,0]])
    X=np.array([[0,1],[1,0]])
    pulse=np.kron(np.eye(2),np.kron(expm(-1j*s*X),I))
    gates=[pulse,np.kron(P,A)+np.kron(Q,B),np.kron(P,B)+np.kron(Q,A)]
    L=len(gates)
    H=np.zeros(((L+1)*12,)*2,dtype=complex)
    V=np.eye(12)
    for j,U in enumerate(gates):
        T=np.zeros((L+1,L+1))
        T[j+1,j]=np.sqrt((j+1)*(L-j))
        H+=np.kron(T,U); V=U@V
    H=H+adj(H)
    C=expm(-1j*np.pi/2*H)[:,:12]
    aim=np.zeros_like(C);aim[-12:]=(-1j)**L*V
    assert op(C-aim)<1e-12 and abs(op(H)-L)<1e-12
    print('Autonomous three-stage transfer, full operator residual %.4g'%op(C-aim))
if __name__=='__main__':
    calibrated()
    race()
    flags()
    autonomous()
