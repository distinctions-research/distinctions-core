"""Readout and steering checks. Frequencies use hbar = 1."""
from math import comb
import numpy as np
from scipy.special import gammaln
from scipy.linalg import eigh,expm
from scipy.stats import binom
from pulse import pauli
def channels(L,M):
    """Row h, column k. Condition on h reference letters orthogonal to the signal."""
    N=L+M
    h,k=np.indices((M+1,min(L,M)+1))
    f=lambda n:gammaln(n+1)
    good=k<=h
    K=k[good];H=h[good]
    c=np.zeros(k.shape,float)
    c[good]=np.exp(np.log(N+1-2*K)+f(M-K)+f(N-K-H)+f(L)+f(H)-f(N+1-K)-f(K)-f(M-H)-f(L-K)-f(H-K))
    np.testing.assert_allclose(c.sum(1),1,atol=2e-10)
    k=k[0]
    return c,k*(N+1-k)/(2*L*M)
def detector(L,M,g,angles):
    c,q=channels(L,M)
    a=np.atleast_1d(angles)
    p=binom.pmf(np.arange(M+1)[None,:],M,np.sin(a[:,None])**2)
    w=p@c
    z=np.hypot(g,q/2)
    return w@((g/z*np.sin(z*np.pi/(2*g)))**2),w[:,0]
def spin(n):
    j=n/2
    m=np.arange(j,-j-1,-1)
    up=np.diag(np.sqrt((j-m[1:])*(j+m[1:]+1)),1)
    return [0.5*(up+up.T),-0.5j*(up-up.T),np.diag(m)]
def swap_q(L,M):
    return np.eye((L+1)*(M+1))/4-sum(np.kron(a,b) for a,b in zip(spin(L),spin(M)))/(L*M)
def direct(L,M):
    q=swap_q(L,M)
    e,U=eigh(q)
    c,vs=channels(L,M)
    for k,v in enumerate(vs):
        a=np.sum(np.abs(U[:M+1,abs(e-v)<1e-8])**2,axis=1)
        np.testing.assert_allclose(c[:,k],a,atol=2e-10)
    for g in [.05,.27]:
        H=np.kron(np.diag([0,1]),q)+g*np.kron(pauli[0],np.eye(len(q)))
        V=expm(-1j*np.pi/(2*g)*H)
        for angle in [0,.2,.5,1.1,np.pi/2]:
            init=np.zeros(len(H));init[:M+1]=np.sqrt(binom.pmf(np.arange(M+1),M,np.sin(angle)**2))
            prob=np.linalg.norm((V@init)[len(q):])**2
            assert abs(prob-detector(L,M,g,angle)[0][0])<2e-10
def steering(L,t,m):
    sq=0;F=0;P=[]
    for l in range(L//2+1):
        n=L-2*l; w=(comb(L,l)-(comb(L,l-1) if l else 0))*(n+1)/2**L
        terms=[np.kron(a,b*2) for a,b in zip(pauli,spin(n))]
        D=sum(terms);Dp=2*terms[2]-D
        U=expm(-1j*t/(4*m)*D)
        V=np.linalg.matrix_power(U@expm(-1j*t/(2*m)*Dp)@U,m)
        ideal=expm(-1j*t*terms[2])
        sq+=w*np.linalg.norm((V-ideal)[:,:n+1])**2/(n+1)
        B=[.73,1.,1.55]
        e,Q=eigh(sum(a*b for a,b in zip(terms,B)))
        sign=(Q*np.where(e>=0,1.,-1.))@Q.conj().T
        F+=w*np.mean(abs(e))
        P.append([w*b*np.trace(sign@a).real/len(e) for a,b in zip(terms,B)])
    s=np.sum(P,0)
    assert abs(F-s.sum())<1e-9
    assert s[2]-s[0]>=(1-B[0]/B[2])*F/3-1e-10
    return np.sqrt(sq)
def bus(L,M):
    # fixed two-station permutation of tensor factors
    from scipy.sparse.linalg import expm_multiply
    N=(L+1)*(M+1)**2*4
    def op(j):
        q=swap_q(L,M)
        r=np.kron(np.kron(q,np.eye(M+1)),np.kron(np.diag([0,1]),np.eye(2)))
        r+=.19*np.kron(np.eye(N//4),np.kron(pauli[0],np.eye(2)))
        dims=[L+1,M+1,M+1,2,2]
        if j:r=r.reshape(dims*2).transpose(0,2,1,4,3,5,7,6,9,8).reshape(N,N)
        return r
    h,k=op(0),op(1)
    c=np.linalg.norm(h@k-k@h,2)
    assert c<=2/L+1e-9
    v=np.zeros(N);v[-4]=1
    for t in [.05,.3,1.]:
        delta=expm_multiply(-1j*t*(h+k),v)-expm_multiply(-1j*t*h,expm_multiply(-1j*t*k,v))
        assert np.linalg.norm(delta)<=.5*t*t*c+1e-9
    print("two-station commutator",L,M,round(c,6))
if __name__=='__main__':
    for L,M in [(1,1),(1,3),(2,4),(4,2),(7,6),(12,8)]:direct(L,M)
    print("60 direct resonant pulses and conditional spin weights passed")
    for L in [4,12,32,64]:
        z=[steering(L,.7,m) for m in [4,16,64,256]]
        assert z[-1]<z[-2]<z[-3]
        print("L",L,"steering vector error",np.round(z,8),"finite shear sign checked")
    for L,M in [(2,2),(4,2),(8,2)]:bus(L,M)
    for M in [4,16,64,128]:
        x,y=detector(1024,M,.01,[0,.6])
        print("M",M,"match, miss at .60, weak limit",round(x[0],7),x[1],y[1])
