"""All-time finite inequalities, endpoint tests and a first-passage comparison."""
import numpy as np
from scipy.linalg import eigh_tridiagonal
from passive import physical,finite,example,spectral
def matrices(beta,L,m,a,b):
    K=np.diag(np.ones(L),1)+np.diag(np.ones(L),-1)
    K[0,0]=beta
    X=np.eye(L+1);Y=K/2
    for i in range(2,m+1):X,Y=Y,K@Y-X
    A=np.zeros_like(K)
    for j in range(a,b+1):A[j,j+m]=A[j+m,j]=.5
    P=np.diag(A.sum(axis=1))
    return Y,A,P
def sys(beta,L):
    d=np.zeros(L+1);d[0]=beta
    return eigh_tridiagonal(d,np.ones(L))
def profile(beta=.6,L=96,m=1):
    a=4;b=L-5
    S,A,P=matrices(beta,L,m,a,b)
    x,v=sys(beta,L)
    time=np.arange(0,160,.25)
    psi=(np.exp(-1j*np.outer(time,x))*v[0])@v.T
    act=lambda M:((psi@M)*psi.conj()).sum(axis=1).real
    err=1-act(P); C=act(A)
    assert np.max(abs(C-S[0,0])-err)<1e-12
    return time,C,err
def checks():
    count=0;minimum=1
    for L in [22,39,64]:
        for m in range(1,(L+1)//4+1):
            for x in np.linspace(-1,1,9):
                S,A,P=matrices(x,L,m,m,L-2*m)
                for sig in (-1,1):
                    y=np.linalg.eigvalsh(np.eye(L+1)-P+sig*(S-A))[0]
                    minimum=min(y,minimum);count+=1
                t=x/2 if m==1 else (x**m-x**(m-2))/2
                assert abs(S[0,0]-t)<2e-13
    assert minimum>-1.e-11
    print('Order inequalities',count,'smallest eigenvalue',minimum)
    t,c,e=profile()
    for a in [2,9,28,56,96,135]:
        i=np.argmin(abs(t-a));print('t, signed read, blank, discrepancy',a,*np.round([c[i],e[i],abs(c[i]-.3)],7))
    B=example();target=spectral(B,2)
    q=finite(B,2,74,320,4)
    r=finite(B.conj(),2,-74,320,4)
    assert np.max(abs(q-r))<2e-10
    print('Conjugate backwards, max difference',np.max(abs(q-r)))
if __name__=='__main__':checks()
