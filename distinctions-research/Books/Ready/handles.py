"""Exact witness and sharp support costs. NumPy complex128, fixed seeds."""
import numpy as np
from scipy.linalg import expm
from numpy.linalg import norm,eigh,eigvalsh
I=np.eye(2);X=np.array([[0,1],[1,0]]);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1.,-1.])
k=np.kron
PB=k(X,Z);PA=k(Z,X);YA=k(Y,I);YB=k(I,Y)
D=(k(YB,PB.T)-k(YA,PA.T))/2
id4=np.eye(4)
CZ=np.diag([1,1,1,-1])
swap=id4[[0,2,1,3]]
U=k(expm(-1j*np.pi*Z/4),expm(1j*np.pi*Z/4))@swap@CZ
vec=lambda A:A.reshape(-1)/2
v=vec(id4)
def outer(z):return np.outer(z,z.conj())
def witness(K):
    rho=sum(outer(vec(h)) for h in K)
    d=np.trace(D@rho).real;p=1-(v@rho@v).real
    E=lambda a:sum(h@a@h.conj().T for h in K)
    test=lambda P,W:np.trace(W@(E((id4+P)/4)-E((id4-P)/4))).real/4
    assert abs(test(PB,YB)-test(PA,YA)-d)<1e-12
    assert abs(d)<=p+1e-11
    return d,p
def test():
    rng=np.random.default_rng(526)
    assert norm(D@v)<1e-14 and norm(D@vec(U)+vec(U))<1e-14
    assert np.allclose(eigvalsh(D),np.repeat([-1.,0,1],[4,8,4]))
    for _ in range(160):
        m=rng.integers(1,10)
        K=np.linalg.qr(rng.normal(size=(4*m,4))+1j*rng.normal(size=(4*m,4)))[0]
        witness(K.reshape(-1,4,4))
    print('160 channels, signs and Choi normalization checked')
    for t in [.001,.02,.25,.77,1]:
        assert np.allclose(witness([np.sqrt(t)*U,np.sqrt(1-t)*id4]),(-t,t))
    # Four pure choices with spectator +Z differ in general.
    K=[]
    for i in [1,-1]:
        for j in range(2):
            a=eigh(i*X)[1][:,1];b=eigh(i*Y)[1][:,1]
            K.append(np.outer(k([1.,0.],b),k(a,id4[:2,:2][j]).conj()))
    assert np.allclose(sum(h.conj().T@h for h in K),id4)
    assert abs(witness(K)[0])<1e-12
    fixed=sum(np.trace(YB@h@k(X,(I+Z)/2)@h.conj().T) for h in K)/4
    assert np.isclose(fixed,.5)
    print('Spurious fixed +Z witness %.3f, corrected coefficient zero'%fixed.real)
    for s in [.04,.02,.01,.005]:
        A=expm(-1j*s*k(X,X)/2);K=[np.sqrt(s)*A@U,np.sqrt(1-s)*A]
        d,p=witness(K)
        print('Matched real plane, s=%.3g d=%.8g p=%.8g'%(s,d,p))
        assert abs(d+s)<2*s*s and abs(p-s)<2*s*s
    _,P=eigh(2*PB+PA)
    ys=[]
    for j in range(4):
        a=P[:,j];b=round(a@PB@a);c=round(a@PA@a)
        ys.append(eigh(b*YB-c*YA)[1][:,-1])
        assert abs(a@ys[-1])<1e-9
    for m in [1,2,3,4,5,7,11,17]:
        out=m+(m+3)//4
        for t in [.001,.08,.25]:
            W=np.zeros((out,m,4,4),complex)
            for r in range(m):
                j=r%4;a=P[:,j]
                W[r,r]=id4+(np.sqrt(1-4*t)-1)*outer(a)
                W[m+r//4,r]=2*np.sqrt(t)*np.outer(ys[j],a.conj())
            J=W.transpose(0,2,1,3).reshape(4*out,4*m)
            assert norm(J.conj().T@J-np.eye(4*m))<1e-12
            T=W.reshape(out,m,16)/2
            L=np.einsum('nrj,jk,nsk->rs',T.conj(),D,T)
            assert norm(L-t*np.eye(m))<1e-10
            p=1-((3+np.sqrt(1-4*t))/4)**2
            assert norm((T@v).conj().T@(T@v)-(1-p)*np.eye(m))<1e-12
            assert norm(np.einsum('nr,nsj,jk->rsk',(T@v).conj(),T,(D@D+D).T/2))<1e-10
    print('24 full internal-support isometries, exact matrix identities passed')
if __name__=='__main__':test()
