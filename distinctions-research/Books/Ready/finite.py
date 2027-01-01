"""One-bit and swap tests. Use normalized states and unnormalized Choi matrices."""
import numpy as np
from scipy.linalg import expm
I=np.eye(2)
Z=np.diag([1.,-1.])
X=np.array([[0.,1.],[1.,0.]])
def gibbs(h,beta):
    e=expm(-beta*h)
    return e/np.trace(e)
def logm_pos(r):
    w,U=np.linalg.eigh(r)
    return (U*np.log(w))@U.conj().T
def tr(A):
    return np.trace(A).real
def frame(G,C,tau,n):
    D=len(G)
    U=[expm(-1j*tau*(G+s*C)) for s in [-1,1]]
    assert max(np.ptp(np.linalg.eigvalsh(G+s*C))*tau for s in [-1,1])<np.pi
    T=sum(np.kron(u,u.conj()) for u in U)/2
    A=np.linalg.matrix_power(T,n)
    J=(A.conj().T@A).reshape(D,D,D,D).transpose(0,2,1,3).reshape(D*D,D*D)
    # Independent word computation as long as the number of words is small.
    if n<=4:
        W=[np.eye(D)]
        for _ in range(n):W=[u@w/np.sqrt(2) for u in U for w in W]
        V=np.array([(a.conj().T@b).ravel() for a in W for b in W]).T
        assert np.linalg.norm(V@V.conj().T-J)<1.e-12
    return np.linalg.eigvalsh(J)
def main():
    beta=.72; G=Z; C=.8*X+.32*Z
    H=np.kron(I,G)+np.kron(Z,C)
    O=gibbs(H,beta);tensor=O.reshape(2,2,2,2)
    P=np.kron(np.trace(tensor,axis1=1,axis2=3),np.trace(tensor,axis1=0,axis2=2))
    excess=tr(H@(P-O))
    both=tr((P-O)@(logm_pos(P)-logm_pos(O)))
    assert abs(beta*excess-both)<1e-12
    print("swap per copy %.9f, beta times price %.9f, symmetrized entropy %.9f"%(excess,beta*excess,both))
    for label,c in [('shared sector',Z*.6),('irreducible',C)]:
        for n in [1,2,3,4]:
            eig=frame(G,c,.68,n)
            print(label,n,'rank',sum(eig>1e-10),'frame minimum %.8f'%max(0,eig[0]))
        assert (eig[0]>1e-7)==(label=='irreducible')
    rng=np.random.default_rng(31)
    for d in range(2,6):
        for _ in range(20):
            def draw():
                a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
                return (a+a.conj().T)/2
            g,c=draw(),draw()
            tau=2.9/max(np.ptp(np.linalg.eigvalsh(g+s*c)) for s in [-1,1])
            assert frame(g,c,tau,d*d-1)[0]>1e-9
    print("80 full frame tests at D^2-1, D=2 to 5")
if __name__=='__main__':main()
