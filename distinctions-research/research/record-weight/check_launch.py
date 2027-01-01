"""Reproduce finite battery estimates for the signed exchange. No external files."""
import os
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name]='1'
from math import comb,pi,sqrt
import numpy as np
from scipy.linalg import expm,toeplitz,svdvals
from scipy.special import ai_zeros,airy
from scipy.integrate import quad
from numpy.linalg import norm,eigh,eigvalsh
rng=np.random.default_rng(1293)
z1=-ai_zeros(1)[0][0]
CA=4*z1**3/27
def close(a,b,tol=1.e-9):
    assert np.allclose(a,b,atol=tol,rtol=tol),(a,b)
def dagger(x):
    return x.T.conj()
def herm(n):
    x=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return (x+dagger(x))/2/np.sqrt(n)
def spectra(L):
    hist=[0]*(L+3)
    for i in range(L//2+1):
        h=comb(L,i)-(comb(L,i-1) if i else 0)
        q=L-2*i+1
        hist[q-1]+=h*(q+1)
        hist[q+1]+=h*(q-1)
    z=2**(L+1)
    assert sum(hist)==z and hist[-1]
    assert sum(m*x for m,x in enumerate(hist))==2*(2*L+L%2)*comb(L,L//2)
    assert sum(m*m*x for m,x in enumerate(hist))==3*L*z
    assert sum(m**4*x for m,x in enumerate(hist))==(15*L**2+6*L)*z
    return np.array([x/z for x in hist])
def operator_check():
    for _ in range(64):
        n=7
        h,h1,a=herm(n),herm(n),herm(n)
        U=expm(-1j*h)
        U1=-1j*U@a
        r=dagger(U)@h@U-h
        r1=dagger(U1)@h@U+dagger(U)@h1@U+dagger(U)@h@U1-h1
        diff=-dagger(U)@h1@U+h1
        close(diff,-r1-1j*((h+r)@a-a@(h+r)))
        X=herm(n)
        P=1j*(X@h-h@X)
        A=dagger(U)@X@U-X
        diff=dagger(U)@P@U-P
        close(diff,-1j*(h@A-A@h))
        _,v=eigh(h)
        close(np.diag(dagger(v)@diff@v),np.zeros(n))
    print('Complete force, derivative defect, coherent and stationary identities: 64 tests')
def clock_check():
    # Four source labels at L=1, full sign space, all finite battery levels.
    d=np.array([1,1,1,-3])
    N=5
    states=[(s,t,x,b) for s in [0,1] for t in [1,-1] for x in range(4) for b in range(N)]
    n=len(states)
    idx={v:i for i,v in enumerate(states)}
    G=np.array([s*t*d[x]+b for s,t,x,b in states])
    U=np.eye(n)
    for x in range(4):
        for b in range(abs(d[x]),N):
            i=idx[0,1,x,b];j=idx[1,np.sign(d[x]),x,b-abs(d[x])]
            U[[i,j],:]=U[[j,i],:]
    close(U@U,np.eye(n))
    close(G[:,None]*U,U*G)
    assert min(G)==-3
    psi=np.zeros(n)
    for x in range(4):psi[idx[0,1,x,4]]=0.5
    bvec=np.array([b for _,_,_,b in states])
    close((U@psi)**2 @ bvec,4-1.5)
    K=4
    j=np.arange(1,K+1)
    h=np.diag(np.sqrt(j*(K-j+1))/2,1)
    h=h+h.T+np.eye(K+1)*(K/2)
    W=np.kron(np.eye(K+1),U)
    W[:n,:n]=np.eye(n)
    allh=W@(np.kron(h,np.eye(n))+np.diag(np.tile(G,K+1)))@W.T
    e,v=eigh(allh)
    init=np.r_[psi,np.zeros(n*K)]
    close(e[0],-3)
    close(init@allh@init,4+K/2)
    for j,t in enumerate(np.linspace(0,2*pi,25)):
        st=(v@(np.exp(-1j*t*e)*(dagger(v)@init))).reshape(K+1,n)
        close(norm(st[0])**2,np.cos(t/2)**(2*K))
        if j==12:close(st[-1],U@(np.exp(-1j*t*G)*psi))
        if j==24:close(st.ravel(),init)
    print('Exact sign-loaded clock: all 400 levels, peak launch, stock and refund')
def trial(N):
    x=np.sin(pi*np.arange(1,N+1)/(N+1))
    return x/norm(x)
def apply(p,x):
    return np.convolve(x,p[::-1])[len(p)-1:]
def bound(p,x):
    m=np.arange(len(p))
    h=np.abs(m[:,None]-m)
    mu=(x*x)@np.arange(len(x))
    h2=h**2
    r=np.divide(CA*h2,2*(mu+h)**2+CA*h2,out=np.zeros_like(h,float),where=h!=0)
    return p@r@p
def finite():
    for L in list(range(1,101))+[127,128,251,512,1024]:
        p=spectra(L)
        if L>64:continue
        m=np.arange(len(p))
        for u in range(L):
            tail=4*(u*u/L+2+1/L)*np.exp(-u*u/(2*L))
            assert p[m>2+u].sum()<=tail
        for N in [5,13,32,96]:
            row=np.resize(np.pad(p,(0,N)),N)
            A=toeplitz(np.r_[p[0],np.zeros(N-1)],row)
            x=trial(N)
            close(A@x,apply(p,x))
            F=svdvals(A)[0]**2
            assert norm(A@x)**2<=F+1.e-12
            assert bound(p,x)<=1-norm(A@x)**2+1.e-12
            h=abs(m[:,None]-m)
            d=np.ceil(N/np.maximum(h,1))
            r=np.where(h==0,1.,np.cos(pi/(d+1)))
            assert F<=p@r@p+1.e-12
            for b in range(2):
                y=rng.random(N);y/=norm(y)
                assert bound(p,y)<=1-norm(A@y)**2+1.e-12
    print('105 exact spin laws, 256 finite ceilings, 768 reserve checks and clipping tails')
def asymptotics():
    def airy_f(x):
        return airy(x-z1)[0]
    def integral(f):
        return quad(f,0,30)[0]
    norm2=integral(lambda x:airy_f(x)**2)
    mean=integral(lambda x:x*airy_f(x)**2)/norm2
    derivative=integral(lambda x:airy(x-z1)[1]**2)/norm2
    close(derivative*mean**2,CA)
    for L in [3,8,101,400]:
        p=spectra(L);m=np.arange(len(p))
        var=p@m**2-(p@m)**2
        N=int(2000*sqrt(L))
        x=trial(N)
        rate1=(1-norm(apply(p,x))**2)*N**2/var
        y=airy_f(np.arange(1,6*N+1)*mean/N)
        y/=norm(y);mu=np.arange(len(y))@y**2
        rate2=(1-norm(apply(p,y))**2)*mu**2/var
        print('L=%3d | hard coefficient %.6f | Airy coefficient %.6f'%(L,rate1,rate2))
        assert abs(rate1/pi**2-1)<0.01 and abs(rate2/CA-1)<0.01

def small_registers():
    X=np.array([[0,1],[1,0]])
    Y=np.array([[0,-1j],[1j,0]])
    Z=np.diag([1,-1])
    count=0
    for L in range(1,4):
        d=2**(L+1);D=np.zeros((d,d),complex)
        p=spectra(L)
        for P in [X,Y,Z]:
            for j in range(L):
                D+=np.kron(P,np.kron(np.eye(2**j),np.kron(P,np.eye(2**(L-1-j)))))
        ds,V=eigh(D)
        close(ds,np.rint(ds))
        ds=np.rint(ds).astype(int)
        close(np.bincount(abs(ds),minlength=L+3)/d,p)
        # Columns are the joint purified states projected into their signed
        # excitation sectors. Flags are stored even for zero eigenvalues.
        cols=[]
        for m in range(L+3):
            P=V[:,ds==m]
            R=V[:,ds==-m] if m else V[:,:0]
            cols.append(np.vstack([P@dagger(P),R@dagger(R)]).ravel()/np.sqrt(d))
        cols=np.array(cols).T
        close(dagger(cols)@cols,np.diag(p))
        for W in [2,9,32]:
            x=trial(W)
            K=np.array([[x[:W-abs(m-n)]@x[abs(m-n):] if abs(m-n)<W else 0.
                         for m in range(L+3)] for n in range(L+3)])
            full=norm(apply(p,np.r_[np.zeros(L+2),x]))**2
            close(full,p@K@p)
            # Equal spacing dtheta = 2pi/Q is exact for this band-limited integrand.
            angles=np.arange(2*(W+L+3))*pi/(W+L+3)
            weights=abs(np.exp(1j*np.outer(angles,np.arange(W)))@x)**2/len(angles)
            A=np.exp(1j*np.outer(angles,np.arange(L+3)))
            close(dagger(A)@(weights[:,None]*A),K)
            for t in [0.,.71]:
                state=cols*np.exp(-1j*t*np.arange(L+3))[None,:]
                for k in range(L):
                    Y0=state.reshape(4*2**k,2**(L-k),d,L+3)
                    Y0=Y0.transpose(0,2,1,3).reshape(-1,2**(L-k),L+3)
                    diff=np.einsum('abj,jk,cbk->ac',Y0,K-1.,Y0.conj(),optimize=True)
                    close(np.trace(diff),0.)
                    dist=np.sum(np.abs(eigvalsh(diff)))/2
                    limit=pi**4*(sqrt(15*k*k+1)+3*k+1)/(8*(W+1)**2)
                    assert dist<=min(limit,1)+1.e-10
                    count+=1
    print('Fragment tests on purified signed records:',count)
if __name__=='__main__':
    operator_check()
    clock_check()
    finite()
    asymptotics()
    small_registers()
    print('Signed launch tests passed.')
