"""One fixed passive machine. Reconstruct B from outward cosine moments for known c."""
import numpy as np
from passive import rule,example
from numpy.polynomial.polynomial import polyvander,polyval
def observations(B,c,N=180):
    n=len(B);L=max(n,2*n-4)
    k,w=rule(N); z=np.exp(-1j*k)
    M=(1+c*z**2)[:,None,None]*np.eye(n)-z[:,None,None]*B
    return np.einsum('jk,k,kab->jab',np.cos(np.arange(L+1)[:,None]*k),w,(1-c)*abs(np.linalg.inv(M))**2)
def diag(C,c):
    n=C.shape[1]; t=C.sum(axis=1)
    # U_m moments of the endpoint. F(z)=sum B^j z^j/(1+c z^2)^(j+1).
    from math import comb
    D=[]
    for m in range(n+1):
        t0=2*t[m::-2].sum(axis=0)-(t[0] if m%2==0 else 0)
        D.append(t0-sum((-c)**j*comb(m-j,j)*D[m-2*j] for j in range(1,m//2+1)))
    return np.array(D)
def solve(C,c,N=180):
    n=C.shape[1]; d=diag(C,c); A=[1.]
    for m in range(1,n+1):
        A.append(-sum(A[m-j]*d[j].sum() for j in range(1,m+1))/m)
    eig=np.roots(A)
    assert max(abs(eig.imag))<1e-7
    eig=np.sort(eig.real)
    weights=np.linalg.solve(polyvander(eig,n-1).T,d[:n])
    idx=np.argmax(np.min(weights,axis=1))
    assert np.min(weights[idx])>0
    x=eig[idx]; v=np.sqrt(weights[idx])
    k,w=rule(N);u=np.exp(1j*k)
    Q=abs(np.polyval(A,u+c/u))**2
    r=n-2
    sets=[]
    for parity,num in [(0,2*r+1),(1,2*r)]:
        if not num:sets.append(np.empty((0,n,n)));continue
        T=np.cos(np.arange(num)[:,None]*k)
        Y=(C[:num]+(-1)**parity*C[:num].transpose(0,2,1))/2
        H=(T*((1-c)*w*np.sin(k)**parity/Q))@T.T
        sets.append(np.linalg.solve(H,Y.reshape(num,-1)).reshape(num,n,n))
    def M(u):
        m=np.arange(2*r+1)
        f=(u[:,None]**m+u[:,None]**(-m))/2
        return (np.einsum('km,mij->kij',f,sets[0])+
          ((u-1/u)/(2j))[:,None,None]*np.einsum('km,mij->kij',f[:,:-1],sets[1]))
    # Compare u and 1/(cu) on a balanced circle to reduce extrapolation
    u=np.exp(2j*np.pi*np.arange(41)/41)/np.sqrt(abs(c)); uu=1/(c*u)
    h=M(u);g=M(uu)
    P=polyvander(u+c/u,r);R=polyvander(uu+c/uu,r)
    B=np.diag(d[1]).astype(complex)
    for i in range(n):
        for j in range(i):
            L=h[:,i,j,None]*R-g[:,i,j,None]*P
            _,_,V=np.linalg.svd(L,full_matrices=False)
            q=V[-1].conj()
            factor=np.polyval(np.polyder(A),x)*v[i]*v[j]/polyval(x,q)
            B[i,j]=q[-1]*factor;B[j,i]=B[i,j].conjugate()
    return B,idx
def test():
    rng=np.random.default_rng(71)
    for n in range(2,8):
        errors=[]
        for _ in range(5):
            H=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            B=H+H.conj().T;B*=.56/np.linalg.norm(B,2)
            c=.375
            M=observations(B,c);L,j=solve(M,c)
            u=np.exp(-1j*np.angle(np.linalg.eigh(B)[1][:,j]))
            errors.append(np.max(abs(L-u[:,None]*B*u[None,:].conj())))
        print('Fixed apparatus, n=%d, five runs, worst entry error %.5g'%(n,max(errors)))
        assert max(errors)<1e-3
if __name__=='__main__':test()
