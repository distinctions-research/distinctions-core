"""Tests of private replacements, work and area."""
import numpy as np
from scipy.linalg import expm,solve_sylvester
from handles import X,Y,Z,I,k
from scipy.integrate import quad_vec
from numpy.linalg import norm
def comm(A,B):return A@B-B@A
def kernel():
    axes=[X,Y,Z]
    allops=[k(A,B) for A in [I,*axes] for B in [I,*axes]]
    G=.25*k(Z,I)+.43*k(I,Y)+.71*k(X,X)+.22*k(Y,Z)-.12*k(Z,Y)
    updates=[]
    for port,H in enumerate([.25*Z,.43*Y]):
        private=[k(A,I) if port==0 else k(I,A) for A in axes]
        for j in range(3):
            V=(.56*axes[j]-H)
            updates.append((k(V,I) if port==0 else k(I,V),private))
    def flat(A):return np.stack([A.real,A.imag]).ravel()
    columns=[]
    for C in allops:
        col=[flat(comm(G,C))]
        for V,basis in updates:
            B=np.stack([flat(comm(G+V,a)) for a in basis]).T
            y=flat(comm(G+V,C))
            col.append(y-B@np.linalg.lstsq(B,y,rcond=None)[0])
        columns.append(np.concatenate(col))
    T=np.array(columns).T
    s=np.linalg.svd(T,compute_uv=False)
    print('Calibrated operator kernel dimension',sum(s<1e-9),'minimum nonzero singular value',s[-3])
    assert sum(s<1e-9)==2
    for C in [G,np.eye(4),G@G]:
        params=np.array([np.trace(c@C).real/4 for c in allops])
        print('idle and retuned commutator residuals',norm(comm(G,C)),norm(T@params))
    assert norm(T@params)>.01
    # Pair of product preparations +X drift observable Y1. Mix +X,Z+ and -X,Z-.
    natural=(1/3)*4-(2/3)*2
    changed=(1/3)*5-(2/3)*3
    print('Product mixture, signed effective fields before and after',natural,changed)
    assert abs(natural)<1e-12 and abs(changed)>.3
    C=k(Y,I)+.2*k(Z,Z)
    e,V=np.linalg.eigh(G);p=np.exp(-e);p/=p.sum()
    W=V.conj().T@C@V
    exact=sum(2*(p[i]-p[j])*(e[j]-e[i])*abs(W[i,j])**2 for i in range(4) for j in range(i+1,4))
    def work(t):
        U=[V.conj().T@expm(-1j*t*(G+sign*C))@V for sign in [1,-1]]
        return np.mean([np.sum(abs(u)**2*(e[:,None]-e[None,:])*p) for u in U])
    assert abs(exact-(work(1e-4)+work(-1e-4))/1e-8)<1e-6
    print('Passive test, predicted curvature %.8f'%exact)
    r=2.5;S=solve_sylvester(r*np.eye(4)-1j*(G+C),1j*(G-C),r*np.eye(4))
    R=(np.eye(4)-(S+S.conj().T)/2)/2
    def form(t):
        F=(expm(-1j*t*(G+C))-expm(-1j*t*(G-C)))/2
        return r*np.exp(-r*t)*F.conj().T@F
    M=quad_vec(form,0,18)[0]
    print('Native indicator Sylvester versus quadrature %.4g'%norm(M-R))
    assert norm(M-R)<1e-10
def area():
    Om=k(I,np.array([[0,1.],[-1,0]]))
    for g in [-1.,-.15,0,.01,.5,1.2]:
        V=np.eye(4);V[3,0]=-g
        L=np.zeros((4,2));L[1,0]=np.sqrt(abs(g));L[3,1]=-np.sign(g)*L[1,0]
        F=Om-V@Om@V.T
        assert norm(L@Om[:2,:2]@L.T-F)<1e-14
        assert abs(.5*np.trace(L@L.T)-abs(g))<1e-10
        assert min(np.linalg.eigvalsh(L@L.T+1j*F))>-1e-12
    print('Six canonical impulse and minimum noise tests passed.')
if __name__=='__main__':kernel();area()
