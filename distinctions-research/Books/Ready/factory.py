"""Independent checks for the finite sign instrument. Python 3.10+, NumPy and SciPy."""
from math import comb,sqrt,pi,sin,cos,tan,log2
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.stats import binom

def tensor(A,n):
    x=np.ones((1,1))
    for _ in range(n):x=np.kron(x,A)
    return x

def W(n):
    """Rows labelled by total weight and lower branch positions."""
    rows={(0,()):np.ones(1)}
    for j in range(1,n+1):
        out={}
        for (k,events),vec in rows.items():
            r=len(events)
            for bit in (0,1):
                m=k+bit
                a=sqrt((j-r-m)/(j-2*r)); b=sqrt((m-r)/(j-2*r))
                for low,coef in enumerate(((a,-b),(b,a))[bit]):
                    if not coef:continue
                    key=(m,events+((j,) if low else ()))
                    if key not in out:out[key]=np.zeros(2**j)
                    out[key][bit::2]+=coef*vec
        rows=out
    return np.stack(list(rows.values())),list(rows)

def spectrum(n,nu):
    d=(1-nu**2)/4
    for r in range(n//2+1):
        m=n-2*r; g=comb(n,r)-(comb(n,r-1) if r else 0)
        for k in range(m+1):
            t=sum(comb(k,l)*comb(m-k,l)*nu**(2*l) for l in range(min(k,m-k)+1))
            yield g,d**r*2.**(-m)*t,(k+r,r)

def rank_D(n,nu,eps):
    left=1-eps
    used=0
    for g,w,_ in sorted(spectrum(n,nu),key=lambda z:-z[1]):
        if w*g>=left-1e-14 and w:
            import math
            return used+max(1,min(g,math.ceil(left/w-1e-8)))
        used+=g;left-=w*g
    raise ArithmeticError

def code(E):
    return sum(comb(i-1,j+1) for j,i in enumerate(E))

def verify():
    worst=0;seen=set()
    for n in range(1,8):
        S,keys=W(n)
        assert np.linalg.norm(S@S.T-np.eye(2**n))<1e-12
        for k,E in keys:
            r=len(E); key=(n,r,code(E),k)
            assert key not in seen
            seen.add(key)
            assert code(E)<comb(n,r)
            assert bool(r and code(E)>=comb(n-1,r))==bool(r and E[-1]==n)
        for nu in (0,.36,.91,1):
            phi=.73
            rho=np.array([[1,nu*np.exp(-1j*phi)],[nu*np.exp(1j*phi),1]])/2
            A=tensor(rho,n);wt=np.array([i.bit_count() for i in range(2**n)])
            twirl=A*(wt[:,None]==wt[None,:])
            exact={k:w for g,w,k in spectrum(n,nu)}
            err=np.max(abs(S@twirl@S.T-np.diag([exact[k,len(E)] for k,E in keys])))
            worst=max(worst,err);assert err<3e-14
            # Apply the sign mixer first. Its weight count is binomial.
            H=np.array([[1,1],[-1,1]])/sqrt(2)
            Z=S@tensor(H@rho@H.T,n)@S.T
            prob=np.diag(Z).real
            k=np.array([t[0] for t in keys]);r=np.array([len(t[1]) for t in keys])
            assert np.max(abs(np.bincount(k,weights=prob)-binom.pmf(np.arange(n+1),n,(1-nu*cos(phi))/2)))<1e-13
            for K in range(n//2+1):
                assert prob[r>K].sum()<=binom.sf(K,n,(1-nu)/2)+1e-13
    print('Spin rotation, binomial output, overflow, reversible branch codes through N=7. Twirl residual %.3g'%worst)
    for n in (8,16,32,64):
        print('N=%d log2 D, 95%% return [pure, q=1/N, q=.1, q=.5]'%n, [round(log2(rank_D(n,v,.05)),5) for v in (1,1-2/n,.8,0)])

def clock():
    # The path theorem checks autonomous completion rather than full local compilation.
    T=20; L=1024
    energies,V=eigh_tridiagonal(np.zeros(L+1),np.ones(L))
    for t in [64.,96.,128.]:
        psi=V[:T]@(np.exp(-1j*t*energies)*V[0])
        bad=np.vdot(psi,psi).real
        bound=(sqrt(T*(T+1)*(2*T+1)/6)/t+2*(2*np.e*t/L)**L)**2
        assert bad<=bound
        print('Clock early probability and upper bound',t,'%.7f'%bad,'%.7f'%bound)
def shear():
    beta=2*pi*(sqrt(2)-1)
    Q=2**29
    a=round(Q*tan(beta/2));b=round(Q*sin(beta))
    X,Y=Q,0
    def apply(x,y):
        x-=round(a*y/Q);y+=round(b*x/Q);x-=round(a*y/Q)
        return x,y
    def undo(x,y):
        x+=round(a*y/Q);y-=round(b*x/Q);x+=round(a*y/Q)
        return x,y
    error=0
    for i in range(1000):
        error=max(error,abs(complex(X,Y)/Q-np.exp(1j*i*beta)))
        Z=apply(X,Y)
        assert undo(*Z)==(X,Y)
        X,Y=Z
    print('Integer steering, 1000 steps, max phase vector error %.4g'%error)
    assert error<1e-5
if __name__=='__main__':
    verify();clock();shear()
