"""Finite-time and infinite-time loss in an unembedded network."""
import numpy as np
from scipy.linalg import eigh,expm
from numpy.linalg import norm
k=np.kron
def ring(m):
    shift=np.roll(np.eye(m),1,axis=0)
    return shift+shift.T
def average(H,Q):
    e,V=eigh(H)
    return V@((V.conj().T@Q@V)*(abs(e[:,None]-e)<1e-8))@V.conj().T
def example(m=11):
    A=ring(m); G=np.array([[0.,1,0],[1,0,0],[0,0,0]])
    C=np.array([[0.,0,1],[0,0,0],[1,0,0]])
    H=k(np.eye(m),G)+k(A,C)
    Q=np.eye(m);Q[[0,1,-1],[0,1,-1]]=0;Q=k(Q,np.eye(3))
    psi=(k(np.eye(m)[0],[0,0,1])-k(A[:,0],[0,1,0]))/np.sqrt(3)
    return H,Q,psi
def spectrum(H,Q,x):
    vals,V=eigh(H)
    coeff=V.conj().T@x
    return vals,(Q@V)*coeff
def checks():
    H,Q,x=example()
    assert norm(H@x)+norm(Q@x)<1e-14
    L=average(H,Q)
    print('Mean initial loss',x@L@x)
    deph=sum(x[3*i:3*i+3]@L[3*i:3*i+3,3*i:3*i+3]@x[3*i:3*i+3] for i in (0,1,10))
    print('One incoherent handover, mean loss',deph)
    gp=min(eigh(L[3*i:3*i+3,3*i:3*i+3])[0][0] for i in (0,1,10))
    assert gp>1e-6 and gp<=deph
    print('Least one-shot Gramian gap',gp)
    for gamma in [.05,1.,4.]:
        m=5;H,Q,_=example(m)
        # Nullspace of the dephasing generator equals the simultaneous commutant.
        J=np.eye(m*3)
        labels=np.repeat(np.arange(m),3)
        L=-1j*(k(J,H)-k(H,J))-gamma*np.diag((labels[:,None]!=labels).ravel().astype(float))
        assert (np.linalg.svd(L,compute_uv=False)<1e-8).sum()==1
    print('Unique stationary state, three positive rates on five ports')
    for m in [7,11,19]:
        for lam in [.08,.7,1,1.5]:
            H=np.zeros((3*m,3*m))
            for j in range(m):
                i=3*j
                H[i,i+1]=H[i+1,i]=H[i,i+2]=H[i+2,i]=1.
                f=(i+4)%(3*m)
                H[i+2,f]=H[f,i+2]=lam
            P=np.zeros_like(H);P[:3,:3]=np.eye(3)
            assert np.linalg.eigvalsh(average(H,P))[-1]<2/m+1e-10
    print('12 bright trimer bounds, including degenerate bands')
    # Eight-stage unfolded pointer. Positions 0,1,6,7 have pointer zero.
    H=ring(8);Q=np.diag([0,0,1,1,1,1,0,0])
    assert abs(average(H,Q)[0,0]-.5)<1e-12
    rho=np.zeros((8,8));rho[0,0]=1
    X=np.linalg.solve(np.eye(64)+1j*(k(H,np.eye(8))-k(np.eye(8),H)),rho.ravel()).reshape(8,8)
    print('Eight-cycle fraction %.9g, exponential sample %.9g'%(average(H,Q)[0,0],np.trace(Q@X).real))
    assert abs(np.trace(Q@X)-10/51)<1e-13
    for d in [1,2,3,4]:
        for j in range(4):
            B=np.diag(np.ones(d),1);B+=B.T
            G=np.diag(np.ones(j),1);G+=G.T
            C=np.zeros_like(G);C[-1,-1]=.83
            H=k(np.eye(d+1),G)+k(B,C)
            v=np.eye(len(H))[:,0]
            for _ in range(d+j):
                assert norm(v[-j-1:])<1e-10
                v=H@v
            assert abs(v[-1]-.83**d)<1e-10
    print('16 first exit derivatives checked')
if __name__=='__main__':checks()
