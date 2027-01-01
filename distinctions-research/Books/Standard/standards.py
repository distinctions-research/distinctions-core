"""Checks for standards.md. NumPy and SciPy only."""
import itertools
from math import pi,sin,cos,sqrt
import numpy as np
from numpy.linalg import norm,eigvalsh
from scipy.linalg import expm
from scipy.optimize import minimize
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import expm_multiply
rng=np.random.default_rng(359987)
J=np.array([[0.,-1.],[1.,0.]])
X=np.array([[0.,1.],[1.,0.]])
HAD=np.array([[1.,1.],[1.,-1.]])/sqrt(2)
def close(x,y):
    assert np.max(abs(np.asarray(x)-np.asarray(y)))<2e-9,(x,y)
def sine(d):return np.sin(np.arange(1,d+1)*pi/(d+1))*sqrt(2/(d+1))
def T(d,k):return (np.eye(d,k=k)+np.eye(d,k=-k))/2

def stock():
    for d in range(1,23):
        c=sine(d)
        a,b=[np.kron([1,s],c)/sqrt(2) for s in [1,-1]]
        n=np.r_[np.arange(d)+1,np.arange(d)]
        diff=(np.outer(a,a)-np.outer(b,b))*(n[:,None]==n[None,:])
        close(sum(abs(eigvalsh(diff)))/2,cos(pi/(d+1)))
        z=np.zeros(d);z[-1]=1
        for j in range(d-1,0,-1):
            a=c[j]/z[j]
            b=sqrt(max(0,1-a*a))
            z[j-1:j+1]=np.array([[a,b],[-b,a]])@z[j-1:j+1]
        close(z,c)
        sd=norm(c*(np.arange(d)-np.arange(d)@(c*c)))
        for k in range(1,d+1):
            r=c@T(d,k)@c
            assert k*r<=2*sd*sqrt(max(0,1-r*r))+1e-10
    for m in range(1,8):
        for K in range(1,7):
            c=np.repeat(sine(m),K)/sqrt(K)
            d=len(c)
            vals=np.array([c@T(d,k)@c for k in range(1,K+1)])
            close(vals,1-np.arange(1,K+1)/K*(1-cos(pi/(m+1))))
            close(min(vals),eigvalsh(T(d,K))[-1])
            weights=rng.dirichlet(np.ones(2**K))
            full=np.zeros((2**K,2,d))
            for x in range(2**K):
                s=x.bit_count()
                full[x,0,s:]=c[:d-s]
                full[x,1,:s]=c[d-s:]
            close(np.sum(full**2,axis=(1,2)),np.ones(2**K))
            assert weights@(full[:,0,:]@c)>=min(vals)-1e-12
    print('Single comparison d=1 to 22. Joint return tested for 42 divisible cases')
    for d,K in [(3,2),(5,2),(7,3),(11,4),(13,7)]:
        mats=np.stack([T(d,k) for k in range(1,K+1)])
        def vals(c):
            c=c/norm(c)
            return c@mats@c
        res=minimize(lambda v:-v[-1],np.r_[sine(d),0.],
            bounds=[(0.,1.)]*(d+1),method='SLSQP',
            constraints=[{'type':'ineq','fun':lambda v:vals(v[:-1])-v[-1]},
                         {'type':'eq','fun':lambda v:norm(v[:-1])**2-1}],
            options={'ftol':1e-13,'maxiter':2000})
        lo=min(vals(np.maximum(res.x[:-1],0.)))
        def upper(q):
            q=np.abs(q)/norm(q,1)
            return eigvalsh(np.tensordot(q,mats,axes=1))[-1]
        sol=minimize(upper,np.ones(K)/K,bounds=[(0.,1.)]*K,method='SLSQP',
            constraints=[{'type':'eq','fun':lambda q:np.sum(q)-1}],
            options={'ftol':1e-14,'maxiter':2000})
        hi=upper(sol.x)
        print('Finite reference',d,K,'primal/dual',round(lo,9),round(hi,9))
        assert -1e-10<hi-lo<1e-6

def signs():
    copy=np.array([[1,1,0,0],[0,0,1,1],[0,0,1,-1],[-1,1,0,0]])/sqrt(2)
    close(copy.T@copy,np.eye(4))
    for s in [-1,1]:
        y=np.array([1,-1j*s])/sqrt(2)
        close(J@y,1j*s*y)
        close(copy@np.kron(y,[1,0]),np.kron(y,y))
        for tau in [.2,.5,pi/4,1.3]:
            z=HAD@np.diag([1.,1j*s])@expm(-1j*X*tau)[:,0]
            close(abs(z[0])**2-abs(z[1])**2,s*sin(2*tau))
    for _ in range(4):
        u,v=rng.normal(size=2)+1j*rng.normal(size=2)
        H=np.array([[0,u.conjugate(),v.conjugate()],[u,0,0],[v,0,0]])
        for t in [.05,1.,2.4]:
            z=expm(-1j*t*H)[:,0]
            close(abs(z[1]/z[2])**2,abs(u/v)**2)
    print('Orientation distribution, exchange anchor and untimed energy ratios verified')

def calibration():
    x,w=np.polynomial.legendre.leggauss(16)
    for repeat in range(5):
        n=4
        M=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        G=(M+M.conj().T)/5
        b=1.+rng.uniform()
        t=.67
        U=expm(-1j*t*G)
        V=[expm(-1j*t*(z+1)*G/2) for z in x]
        a=abs(U[2,0])**2
        def signed(s,z):
            mean=0.
            for y,wt in zip(V,w):
                for eps in [-1,1]:
                    v=y@z
                    v[2]*=1j*s*eps
                    meter=b*np.vdot(v,G@v).real+7.4
                    mean+=t*eps*meter*wt/4
            return mean
        A=[];B=[];truth=[]
        for s in [1,-1]:
            A.append(signed(s,np.eye(n)[:,0]))
            z=np.diag([1,1j*s,1,-1j*s])@U[:,0]
            B.append(signed(s,z))
            truth.append(abs((U@z)[2])**2-abs(z[2])**2)
        c=sqrt(np.dot(A,A)/2)
        close(c/a,b)
        rec=[(np.dot(A,B)/(2*c)+s*np.mean(B))*a/c for s in [1,-1]]
        close(rec,truth)
    coeff=0j
    for m in itertools.product(range(4),repeat=4):
        th,eta,th2,eta2=np.array(m)*pi/2
        v=U[:,0].copy()
        v[[1,0]]*=np.exp(1j*np.array([th,eta]))
        v=U@v
        v[[2,0]]*=np.exp(1j*np.array([th2,eta2]))
        delta=abs((U@v)[0])**2-abs(v[0])**2
        coeff+=np.exp(-1j*(th+th2-eta-eta2))*delta/256
    close(coeff,U[1,0]*U[2,1]*U[0,2]*U[0,0].conj()**3)
    print('Affine gain, branch recovery and 256 quarter-turn schedules verified')


def controller():
    # Real static head performing an actual oriented pulse on an evolving target.
    command=np.block([[np.eye(2),np.zeros((2,2))],[np.zeros((2,2)),J]])
    total=1.
    a=.43
    width=4
    init=np.array([1.,0.,0.,0.])
    for M in [16,64,256]:
        dim=width*(M+1)
        cut=int(M*sin(pi*a/(2*total))**2)+1
        for g in [0.,.82]:
            A=lil_matrix((dim,dim),dtype=float)
            H=g*np.kron(X,np.eye(2))
            for j in range(M+1):
                b=slice(j*width,j*width+width)
                A[b,b]=H
                if j:
                    c=slice((j-1)*width,j*width)
                    V=command if j==cut else np.eye(width)
                    hop=pi/(2*total)*sqrt(j*(M+1-j))*V
                    A[b,c]=hop
                    A[c,b]=hop.T
            v=np.zeros(dim,complex);v[:width]=init
            y=expm_multiply((-1j*total)*A.tocsr(),v)
            aim=np.zeros_like(v)
            aim[-width:]=(-1j)**M*expm(-1j*(total-a)*H)@command@expm(-1j*a*H)@init
            err=norm(y-aim)
            bound=total*sqrt(pi/M)*norm(H@command-command@H,2)/sin(pi/2*min(a/total,1-a/total))
            assert err<=bound+1e-10
            if g:print('Controlled head, M, joint error, bound',M,round(err,7),round(bound,7))

if __name__=="__main__":
    stock();signs();calibration();controller()

