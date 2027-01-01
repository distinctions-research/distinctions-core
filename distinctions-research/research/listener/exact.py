"""Tracial-wing theorem and invariant, two-qubit detector.
Python 3 + NumPy + SciPy. No files written. Coordinates q=(+1,0,-1,singlet).
The untouched spin-one twin is represented in the conjugate basis.
"""
import numpy as np
from scipy.special import gammaln, roots_genlaguerre
from numpy.polynomial.legendre import leggauss
from math import gamma
from scipy.linalg import eigh, expm

Q=np.array([1,0,-1,0])
R=np.repeat([1,-1],4)
UQ=np.tile(Q,2)
TWIN=np.array([1,0,-1])
mismatch=(TWIN[None,:]-Q[:,None]).ravel()
MATCH=mismatch[:,None]==mismatch[None,:]
ROOT2=np.sqrt(2.)
P=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
I=np.eye(2)
def kr(*aa):
    ans=np.ones((1,1))
    for a in aa:ans=np.kron(ans,a)
    return ans

def check(a,b,tol=2e-10):
    np.testing.assert_allclose(a,b,atol=tol,rtol=tol)

def integrated_choi(amps,weights,mask=True):
    # amps shape [sample, bath/pilot, receiver state, initial triplet]
    z=amps.reshape(len(weights),-1,12)
    C=np.einsum("nab,nac,n->bc",z,z.conj(),weights,optimize=True)/3
    C=C*MATCH if mask else C
    check(np.trace(C),1.)
    assert np.linalg.eigvalsh(C).min()>-1e-10
    check(np.einsum('aiaj->ij', C.reshape(4,3,4,3)),np.eye(3)/3)
    return C

def spinweights(L):
    j,m,w=[],[],[]
    for a in np.arange(L%2/2,min(L/2,5*np.sqrt(L))+.01):
        b=np.arange(-a,a+1)
        v=np.exp(gammaln(L+1)-gammaln(L/2-a+1)-gammaln(L/2+a+1)-L*np.log(2.))*(2*a+1)/(L/2+a+1)
        j.extend([a]*len(b));m.extend(b);w.extend([v]*len(b))
    w=np.array(w)
    check(w.sum(),1.,2e-10)
    return np.array(j),np.array(m),w/w.sum()

def finite(L,t,s,beta=1.5,lam=1.,g=2.):
    j,m,w=spinweights(L)
    allamp=np.zeros((len(j),2,4,3),complex)
    for qi,q0 in enumerate(TWIN):
        n=m[:,None]+q0-UQ[None,:]+(s-R[None,:])/2
        valid=abs(n)<=j[:,None]
        H=np.zeros((len(j),8,8))
        d=np.arange(8)
        H[:,d,d]=2*(R*n-s*m[:,None])+(R-s)*beta*L
        H[:,[3,7],[3,7]]+=lam*L
        def join(i,k,value):
            H[:,i,k]=H[:,k,i]=value*valid[:,i]*valid[:,k]
        def up(a):
            return np.sqrt(np.maximum(0,(j-a)*(j+a+1)))
        for i in range(4):
            join(i,i+4,2*up(n[:,i]))
        for i in (0,4):
            join(i,i+3,-ROOT2*g*up(n[:,i]))
            join(i+1,i+3,2*g*n[:,i+1])
            join(i+2,i+3,ROOT2*g*up(n[:,i+3]))
        E,V=np.linalg.eigh(H)
        amp=np.einsum('nak,nk,nk->na',V,np.exp(-1j*t*E),V[:,qi+int(s<0)*4,:])
        allamp[:,:,:,qi]=amp.reshape(len(j),2,4)
    return integrated_choi(allamp,w)

def continuum(t,s,kappa=4.,n=96,nz=24):
    # X²+Y²+Z² ~ Gamma(3/2,2) and cos(theta) is uniform.
    y,w=roots_genlaguerre(n,.5);w=w/gamma(1.5)
    z,wz=leggauss(nz);wz=wz/2
    a=np.sqrt((1-z*z)/2)
    u=np.stack([-a,z,a],axis=1)
    H=-2*s*np.diag(TWIN)-2*kappa*y[:,None,None,None]*np.einsum('za,zb->zab',u,u)[None]
    E,V=np.linalg.eigh(H)
    v=np.einsum('...ak,...k,...bk->...ab',V,np.exp(-1j*t*E),V)
    v*=np.exp(-2j*t*s*TWIN)[None,None,None,:]
    amp=np.zeros((n*nz,1,4,3),complex)
    amp[:,0,:3,:]=v.reshape(n*nz,3,3)
    return integrated_choi(amp,(w[:,None]*wz[None,:]).ravel())

def raw(L,t,s,beta=1.5,lam=1.,g=2.):
    # Independent full-dimensional check of the finite sectors.
    C=np.array([[1,0,0,0],[0,1/ROOT2,1/ROOT2,0],[0,0,0,1],[0,1/ROOT2,-1/ROOT2,0]]).T
    D=np.array([(kr(a,I)-kr(I,a))/2 for a in P])
    B=np.outer(C[:,3],C[:,3])
    one=lam*kr(B,I)+g*sum(kr(a,b) for a,b in zip(D,P))
    mu=(np.sqrt(lam**2+12*g*g)-lam)/2
    check(np.linalg.eigvalsh(one)[0],-mu)
    W=kr(I,C,np.eye(2**L))
    Sig=[sum(kr(np.eye(2**i),a,np.eye(2**(L-i-1))) for i in range(L)) for a in P]
    H=kr(I,lam*L*B,np.eye(2**L))+kr(beta*L*P[2],np.eye(4*2**L))
    H+=sum(kr(a,np.eye(4),b)+g*kr(I,c,b) for a,b,c in zip(P,Sig,D))
    E,V=eigh(H)
    V=W.T@V
    A=((V*np.exp(-1j*t*E))@V.conj().T).reshape(2,4,2**L,2,4,2**L)
    Z=A[:,:,:,int(s<0),:3,:].transpose(4,0,2,1,3)
    return integrated_choi(Z.reshape(2**L,-1,4,3),np.ones(2**L)/2**L,False)

def fingerprint(a,b):
    p,q=3*np.real(a[3,3]),3*np.real(b[3,3])
    avg=(np.vdot(a,a).real+np.vdot(b,b).real)/2
    mixed=np.vdot(a,b).real
    sing=(np.trace(a[9:,9:])+np.trace(b[9:,9:])).real/2
    gap=(avg-mixed)/2
    check(gap,np.linalg.norm(a-b)**2/4)
    assert gap>=(p-q)**2/36-1e-10
    return np.array([p,q,p-q,gap,sing])

def build():
    a=np.array([1,0])
    b=np.array([.5,np.sqrt(3)/2])
    H=np.outer(b,b)+.5*np.outer(a,a)
    check(abs(expm(-2j*np.pi/np.sqrt(3)*H)@a),[0,1])
    sing=np.array([0,1,-1,0])/ROOT2
    cross=np.kron(sing,sing).reshape(2,2,2,2).transpose(0,2,1,3).ravel()
    proj=kr(np.outer(sing,sing),np.eye(4))
    check(cross@proj@cross,.25)

def positive_contacts():
    # Three aligned half-spins compressed to A=3/2, plus spin B=1/2.
    m=np.arange(1.5,-2.,-1.)
    raising=np.diag(np.sqrt((1.5-m[1:])*(1.5+m[1:]+1)),1)
    A=np.array([kr(a,I) for a in [(raising+raising.T)/2,(raising-raising.T)/2j,np.diag(m)]])
    B=np.array([kr(np.eye(4),a)/2 for a in P])
    F=A+B
    M=0.75*np.eye(8)-sum(a@b for a,b in zip(A,B))
    P1=M/2
    check(P1@P1,P1)
    check(np.trace(P1),3)
    check(sum(f@f for f in F),6*np.eye(8)-4*P1)
    Q2=np.eye(8)-P1
    V=2*np.eye(16)-sum(kr(a+5*b,s) for a,b,s in zip(A,B,P))/2
    assert np.linalg.eigvalsh(V).min()>-1e-10
    for a,b in zip(A,B):check(P1@(a+5*b)@P1,0.)
    rng=np.random.default_rng(9123)
    for _ in range(40):
        z=rng.normal(size=3)
        h=sum(a*w for a,w in zip(A+5*B,z))/2
        T=P1@h@Q2@h@P1
        check(np.linalg.eigvalsh(T)[-3:],(z@z)*np.array([.75,.75,1.]))

def no_go():
    # Finite Cauchy-Schwarz estimate on the off-diagonal block.
    rng=np.random.default_rng(12669)
    for n in (2,4,8,16):
        T=rng.normal(size=(2*n,2*n))+1j*rng.normal(size=(2*n,2*n))
        K=T@T.conj().T
        D=np.diag(np.r_[np.zeros(n),np.ones(n)])
        A=np.eye(2*n)-D
        K=K/np.linalg.norm(K,2)
        for scale in (.1,.03,.01):
            X=D+scale*A
            Y=X@K@X
            assert np.linalg.norm(D@Y@A)**2<=np.trace(A@Y@A).real+1e-12

def main():
    build()
    no_go()
    positive_contacts()
    print("Positive singlet-only implementation, 40 orientation checks passed.")
    for L in (1,2,3,4):
        for s in (-1,1):
            check(raw(L,.36,s),finite(L,.36,s))
    print('Full Hilbert-space and magnetization blocks agree, L=1,...,4.')
    print('t=.36, kappa=4. Columns p+, p-, difference, relational swap gap, singlet occupancy.')
    for n in (32,128,512,2048):
        y=fingerprint(*(finite(n,.36,s) for s in (1,-1)))
        print(n,y)
    z=fingerprint(*(continuum(.36,s) for s in (1,-1)))
    print('limit',z)
    zz=fingerprint(*(continuum(.36,s,n=192,nz=48) for s in (1,-1)))
    check(z,zz,2e-9)
    assert max(abs(z-y))<.02
    for t in (.01,.005,.0025):
        z=fingerprint(*(continuum(t,s,kappa=1.) for s in (1,-1)))
        print('t',t,'directional gap / t^4',z[2]/t**4)
    check(z[2]/t**4,14/3,.001)
    z=fingerprint(*(continuum(.05,s,kappa=20.) for s in (1,-1)))
    u=(1-2j)**(-.5)
    J=2*(1-u.real)-(u**3).imag
    bound=8*.05/15*J-64/3*.05**3
    print('t=.05, analytic directional lower bound',bound,'observed',z[2])
    assert z[2]>bound>.012
if __name__=='__main__':main()
