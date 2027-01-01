"""Finite checks for travel times and arrival bounds. Run with assertions enabled."""
from functools import reduce
from itertools import product
from math import pi, sqrt, ceil
import numpy as np
from scipy.linalg import expm
from scipy.fft import dst
from scipy.sparse.csgraph import shortest_path

I=np.eye(2, dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1.,-1.]).astype(complex)
pauli=(I,X,Y,Z)
rng=np.random.default_rng(231229)
def tensor(*factors):return reduce(np.kron,factors)
def site(a,j,n):return tensor(np.eye(2**j),a,np.eye(2**(n-j-1)))
def cr(a,b):return a@b-b@a
def op(a):return np.linalg.norm(a,2)
def close(a,b,tol=2e-11):
    assert np.max(np.abs(a-b))<tol, np.max(np.abs(a-b))

def algebra():
    n=4
    gam=[tensor(*([Z]*j+[X]+[I]*(n-1-j))) for j in range(n)]
    H=0.
    for i in range(n-1):
        v=1j*gam[i]@gam[i+1]
        close(v,site(Y,i,n)@site(X,i+1,n))
        H=H+v/2
    for i,gm in enumerate(gam):
        close(1j*cr(H,gm),(gam[i+1] if i+1<n else 0)-(gam[i-1] if i else 0))
    def controlled(ctrl,gate):return (np.eye(2**n)+ctrl+(np.eye(2**n)-ctrl)@gate)/2
    enc=controlled(site(X,1,n),site(X,2,n))@controlled(site(Y,1,n),site(Y,0,n))
    for sigma,i,j in ((X,0,1),(Y,1,2),(Z,0,2)):
        close(enc@site(sigma,1,n)@enc.conj().T,1j*gam[i]@gam[j])
    eta=[tensor(*([X]*j+[A]+[I]*(n-1-j))) for j in range(n) for A in (Z,Y)]
    for j in range(n):
        close(1j*eta[2*j]@eta[2*j+1],site(X,j,n))
        if j+1<n:close(1j*eta[2*j+1]@eta[2*j+2],site(Z,j,n)@site(Z,j+1,n))
    print("Three-mode endpoint code and doubled Majorana links passed.")

def tilt():
    n=3
    words=list(product(range(4),repeat=n))
    basis=np.stack([tensor(*[pauli[i] for i in w]) for w in words])
    levels=np.array([max([0]+[i for i,x in enumerate(w) if x!=0]) for w in words])
    for trial in range(16):
        H=sum(rng.normal()*site(s,j,n) for j in range(n) for s in (X,Y,Z))
        widths=[]
        diagonal=(trial%2==0)
        for j in range(n-1):
            if diagonal: K=rng.uniform(.1,1.9)*tensor(Z,Z)
            else:
                K=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
                K=(K+K.conj().T)/2
            H+=tensor(np.eye(2**j),K,np.eye(2**(n-j-2)))
            widths.append(np.ptp(np.linalg.eigvalsh(K)))
        lb=1j*(H@basis-basis@H)
        L=np.einsum("aij,bij->ab",basis.conj(),lb)/2**n
        close(L+L.conj().T,0)
        close(L[np.abs(levels[:,None]-levels[None,:])>1],0)
        blocks=[L[np.ix_(levels==i+1,levels==i)] for i in range(n-1)]
        for w,b in zip(widths,blocks):assert op(b)<=w+1e-10
        if diagonal:close(blocks[1]@blocks[0],0)
        lam=rng.uniform(.3,2.)
        weights=np.r_[0,np.cumsum(np.arcsinh(lam/np.array(widths)))]
        x=weights[levels]
        tL=np.exp(x[:,None]-x[None,:])*L
        rate=lam*(1 if diagonal else 2)
        assert np.linalg.eigvalsh((tL+tL.conj().T)/2)[-1] < rate+1e-10
        t=rng.uniform(.02,.45)
        tail=expm(t*L)[np.ix_(levels==n-1,levels==0)]
        assert op(tail)<np.exp(rate*t-weights[-1])+1e-10
    print("16 full finite operator-space weighted-growth tests passed.")

def curves():
    r=np.array([1.,1.,-1.,-1.])
    mats=(np.outer(r,r),(4/np.sqrt(3))*(np.eye(4)-.25))
    for i,M in enumerate(mats):
        close(M.mean(axis=0),0)
        close(np.mean(M*M),1.)
        q=max(np.linalg.norm(a-b)/2 for a in M for b in M)
        close(q,[2,sqrt(8/3)][i])
    # Complete 3-site diagonal model. Haar on a diagonal observable is
    # exactly averaging over the four states at the selected site.
    for _ in range(40):
        rates=rng.uniform(.1,10,size=3)
        u=rng.normal(size=3)
        theory=sum(2*rates[i]*rates[i+1]*(u[i]-u[i+1])**2/(rates[i]+rates[i+1]) for i in (0,1))
        for M in mats:
            K=[M[:,:,None],M[None,:,:]]
            H=sum(K)
            C=sum(np.average(u[i:i+2],weights=rates[i:i+2])*K[i] for i in (0,1))
            Y=[u[i]*H-C for i in range(3)]
            centered=[y-y.mean(axis=i,keepdims=True) for i,y in enumerate(Y)]
            close(sum(r*z for r,z in zip(rates,centered)),0)
            close(sum(2*r*np.mean(z*z) for r,z in zip(rates,centered)),theory)
    print("Two equal diffusion families, 40 rate vectors and distinct crossing norms passed.")

def witness():
    for k in range(1,11):
        # Optimize spin signs explicitly after conditioning on tags.
        matched=max(sum(a==1 and b==0 for a,b in zip(t,t[1:])) for t in product([0,1],repeat=k+1))
        assert matched==ceil(k/2)
        assert 2*k <= 2*(2*matched)
        if k%2==0:assert 2*k==2*(2*matched)
    print("Tag and spin witness attained factor two for all tested even lengths.")

def propagate(V,t):
    """Exponential of the open skew tridiagonal generator via sine transform."""
    n=V.shape[0]
    s=np.arange(n)
    phase=(1j)**(s%4)[:,None]
    modes=dst(V*phase.conj(),type=1,norm="ortho",axis=0)
    modes*=np.exp(-2j*t*np.cos(pi*(s+1)/(n+1)))[:,None]
    z=phase*dst(modes,type=1,norm="ortho",axis=0)
    assert np.max(abs(z.imag))<1e-9
    return z.real

def packets():
    V=rng.normal(size=(17,3))
    A=np.diag(np.ones(16),-1)-np.diag(np.ones(16),1)
    close(propagate(V,3.8),expm(3.8*A)@V)
    print("links  half-width  transfer distance  max mode error  normalized time")
    for k in (4096,16384,65536,131072):
        m=round(2*sqrt(k)); displacement=k-10*m
        x=np.arange(k+1)[:,None]
        def env(dx):
            s=(x-(np.array([2,5,8])*m+dx))/m
            a=np.maximum(0,1-s*s)**4
            return a/np.linalg.norm(a,axis=0)
        start=env(0)
        close(start.T@start,np.eye(3))
        result=propagate(start,displacement/2)
        close(result.T@result,np.eye(3),tol=1e-9)
        err=max(np.linalg.norm(result-env(displacement),axis=0))
        assert err < 18*k/m**3
        # The displayed time includes the passive translation only.
        print(k,m,displacement,"%.8g"%err,"%.7f"%(displacement/(2*k)))
    assert err<0.01

def graph():
    # A triangle with a slower direct route and a branched parallel route.
    # Also test noninteger width calibrations and rounding.
    cables=[(0,1,2.,.8),(1,2,1.75,1.3),(0,2,6.1,1.),
            (0,3,1.5,.9),(3,2,3.,1.25),(1,3,.6,.5)]
    def times(n):
        M=np.zeros((4,4))
        for i,j,l,w in cables:
            M[i,j]=M[j,i]=(l if n is None else round(n*l)/n)/(2*w)
        return shortest_path(M,directed=False)
    d=times(None)
    assert d[0,2]<6.1/2
    for n in (7,41,137,314):
        assert np.max(np.abs(times(n)-d))<=1.5/n
    print("Shortest-route calculation passed, terminal time %.8f."%d[0,2])

def equal_spectra():
    a=np.arange(6)
    z=np.repeat([1.,-1.],3)
    cyclic=2*np.isin((a[None,:]-a[:,None])%6,[0,1,3])-1
    binary=np.outer(z,z)
    for M,Q in ((binary,2),(cyclic,sqrt(8/3))):
        close(M.mean(0),0);close(M.mean(1),0)
        close(max(np.linalg.norm(x-y)/sqrt(6) for x in M for y in M),Q)
        for k in range(1,6):
            vertices=np.indices((6,)*(k+1)).reshape((k+1,-1))
            edge=M[vertices[:-1],vertices[1:]]
            patterns=(2**np.arange(k))@((1+edge)/2)
            close(np.bincount(patterns.astype(int)),6*3**k)
    close(cyclic.reshape((2,3,2,3)).mean(axis=(1,3)),np.outer([1,-1],[1,-1])/9)
    # Full vector moment test via exact quadrature over all single-site
    # permutations reduced to their local twirls on each diagonal product.
    for M in (binary,cyclic):
        K=[M[:,:,None], M[None,:,:]]
        H=sum(K)
        rates=np.array([1.2,.7,3.1])
        u=np.array([.4,-1.7,2.1])
        c=[np.average(u[i:i+2],weights=rates[i:i+2]) for i in (0,1)]
        C=sum(c[i]*K[i] for i in (0,1))
        for idx in (0,1):
            corr=0
            for i in range(3):
                Y=u[i]*H-C
                corr+=rates[i]*np.mean(Y*(K[idx]-K[idx].mean(axis=i,keepdims=True)))
            close(corr,0)
    print("Six-level isospectral chains, binary averaging and endpoint cross moments passed.")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable Python assertions.")
    algebra();tilt();curves();witness();packets();graph();equal_spectra()

