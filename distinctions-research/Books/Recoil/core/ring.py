"""Exact eight-cycle calculation and independent reconstruction of the finite handle."""
import numpy as np
from scipy.linalg import expm
from sympy import eye, zeros, kronecker_product as kron, I, simplify, Rational, sqrt
N=8
P=zeros(N)
for i in range(N):
    for j in range(N):
        # double sum on equal-frequency indices, j=i and j=-i
        if (j-i)%N==0 or (j+i)%N==0:
            P[i,j]=1
assert sum(P)==14
def prob(x):
    return simplify(sum(P[i,j]*((1+I)/sqrt(2))**((i-j)*x) for i in range(N) for j in range(N))/N**2)
assert sum(prob(x) for x in [2,3,4,5])==Rational(1,2)
assert prob(4)==prob(0)==Rational(7,32)
# Exact exponential clock, kappa=g=1. Liouville equation for a cycle from the root.
A=zeros(8)
for j in range(8): A[j,(j+1)%8]=A[(j+1)%8,j]=1
L=eye(64)+I*(kron(A,eye(8))-kron(eye(8),A))
u=eye(64)[:,0]
result=L.inv(method="DM")*u
p=sum(result[j*9] for j in [2,3,4,5])
assert sum(result[j*9] for j in range(8))==1
print('8-cycle probabilities. Cesaro 1/2. Exponential read, rate = hopping:',p, float(p))
def check(G,C,psi,h,r):
    d=len(G)
    assert abs(np.linalg.norm(psi)-1)<1e-10
    vals,V=np.linalg.eigh(C)
    c=max(1.,abs(vals).max()*1.01)
    W=np.vstack([C/c,(V*np.sqrt(1-(vals/c)**2))@V.conj().T])
    Pi=W@W.conj().T
    assert np.linalg.norm(Pi@Pi-Pi)<1e-10
    gate=np.kron(np.eye(2*d)-Pi,np.eye(2))+np.kron(Pi,[[0,1],[1,0]])
    z0=np.kron(np.kron([1.,0,0,0],np.r_[psi,np.zeros(d)]),[1.,0])
    ff=np.tile([0.,1],8*d)
    records=[]
    for j in range(r):
        S=expm(-1j*h*j*G)
        B=np.kron(np.eye(2),np.kron(S,np.eye(2)))
        H=np.zeros((16*d,16*d),complex)
        for k,U in enumerate([B,gate,B.conj().T,np.eye(4*d)]):
            link=np.zeros((4,4));link[(k+1)%4,k]=1
            H+=np.kron(link,U)
        H+=H.conj().T.copy()
        D,V=np.linalg.eigh(H)
        v=V.conj().T@z0
        O=(V.conj().T*ff)@V
        delta=D[:,None]-D[None,:]
        z=O*(v.conj()[:,None]*v[None,:])
        w=np.linalg.norm(C@S@psi)**2/c**2
        np.testing.assert_allclose(z[abs(delta)<1e-8].sum(),w/2,atol=2e-12)
        np.testing.assert_allclose((z/(1-1j*delta)).sum(),float(p)*w,atol=2e-12)
        assert abs(D).max()<=2+1e-10
        records.append(w)
    return np.array(records)
rng=np.random.default_rng(57)
for d in range(2,6):
    def herm():
        X=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        return (X+X.conj().T)/2
    G,C=herm(),herm()
    psi=rng.normal(size=d)+1j*rng.normal(size=d)
    check(G,C,psi/np.linalg.norm(psi),.42,d)
C=np.diag([0,1]);psi=np.array([1,0])
assert check(C,C,psi,1,2).max()<1e-13
out=check(np.array([[0.,1],[1.,0]]),C,psi,np.pi/2,2)
assert out[0]<1e-13 and out[1]>.9
print('Full Hamiltonian checked for dimensions 2-5. Initially null and invariant vs escaping inputs separated.')

