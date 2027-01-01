"""Independent noisy record blocks. Numerical checks for repair.
Only NumPy, SciPy and the standard library. No files or network required.
"""
import numpy as np
from itertools import product, combinations
from math import comb, sqrt, prod, pi, log
from scipy.optimize import linprog
from scipy.linalg import expm
from scipy.stats import binom
from scipy.integrate import quad
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply

I=np.eye(2,dtype=complex)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex)
Z=np.diag([1.,-1.]).astype(complex)
chars='IXYZ'
matrices=dict(zip(chars,(I,X,Y,Z)))

def tensor(letters):
    out=np.ones((1,1),complex)
    for c in letters:out=np.kron(out,matrices[c])
    return out

def mul_letters(a,b):
    return ''.join(chars[chars.index(x)^chars.index(y)] for x,y in zip(a,b))

def block():
    Gs=['XZZXI','IXZZX','XIXZZ','ZXIXZ']
    G=[tensor(x) for x in Gs]
    U=np.eye(32); P=U.copy()
    for g in G:
        for b in G: np.testing.assert_allclose(g@b,b@g)
        P=P@(U+g)/2
    assert np.isclose(P.trace(),2)
    e,A=np.linalg.eigh(P@(U+tensor('ZZZZZ'))/2)
    a=A[:,-1]; V=np.column_stack((a,tensor('XXXXX')@a))
    np.testing.assert_allclose(V@V.conj().T,P,atol=1e-12)
    errors=[tensor('I'*j+x+'I'*(4-j)) for j in range(5) for x in 'XYZ']
    E=[U]+errors
    D=np.column_stack([op@V for op in E])
    np.testing.assert_allclose(D.conj().T@D,U,atol=1e-12)
    # Normalizer cosets with consistent logical signs
    for p in 'XYZ':
        reps={3:[],5:[]}
        for pattern in product(range(2),repeat=4):
            name=p*5;O=tensor(name)
            for act,g,s in zip(pattern,G,Gs):
                if act:O=O@g;name=mul_letters(name,s)
            reps[5-name.count('I')].append(O)
            np.testing.assert_allclose(V.conj().T@O@V,matrices[p],atol=1e-12)
        for w,f in [(3,1/5),(5,-1/3)]:
            assert len(reps[w])=={3:10,5:6}[w]
            O=np.mean(reps[w],axis=0)
            np.testing.assert_allclose(D.conj().T@O@D,
                np.kron(np.diag([1]+[f]*15),matrices[p]),atol=1e-12)
        H=2.5*np.mean(reps[3],axis=0)-1.5*np.mean(reps[5],axis=0)
        np.testing.assert_allclose(H@H,U,atol=1e-12)
    # Table for the physical Pauli channel, t is a new syndrome and
    # j is the residual logical Pauli index after a physical jump.
    out=[]
    for s,op in enumerate(E):
        jumps=[]
        for a in errors:
            B=(D.conj().T@a@op@V).reshape(16,2,2)
            t=np.argmax(np.linalg.norm(B,axis=(1,2)))
            coeff=np.array([np.trace(x@B[t])/2 for x in (I,X,Y,Z)])
            j=np.argmax(abs(coeff))
            assert abs(abs(coeff[j])-1)<1e-11
            jumps.append((t,j))
        assert sorted(t for t,j in jumps)==[i for i in range(16) if i!=s]
        assert sum(j!=0 for t,j in jumps)==(12 if s else 0)
        out.append(jumps)
    print("Five physical qubits. 16 syndromes, all logical cosets and 240 jumps verified.")
    return out

def interpolation(m,l):
    if l>=m:return 0.
    optimum=0.
    for nodes in combinations(range(1,m+1),l+1):
        w=[5**i*prod(j/(j-i) for j in nodes if i!=j) for i in nodes]
        optimum=max(optimum,abs(sum(w)-1)/sum(abs(x) for x in w))
    return optimum

def lp(m,l):
    x=np.arange(1,m+1,dtype=float)
    G=(5.**(-x))[:,None]*np.column_stack([x**j for j in range(l+1)])
    A=np.column_stack((np.vstack((G,-G)),-np.ones(2*m)))
    b=np.r_[np.ones(m),-np.ones(m)]
    result=linprog(np.r_[np.zeros(l+1),1.],A_ub=A,b_ub=b,
                   bounds=[(1.,1.)]+[(None,None)]*l+[(0,None)])
    assert result.success
    return result.fun

def stochastic(m,l,p):
    s=sqrt(1-24*p/25)
    c=(1-4*p/5)/s; d=4*sqrt(p*(1-p))/(5*s)
    a=1/s; b=-sqrt(p/(1-p))/(5*s)
    p0=sum(comb(m,j)*(a*c)**(m-j)*(b*d)**j for j in range(l+1))
    K=sum(comb(m,j)*a**(2*(m-j))*b**(2*j) for j in range(l+1))
    return binom.sf(l,m,d*d)+(1-p0)**2/K

def weighted_ls(m,l,p):
    x=np.arange(m+1,dtype=float)
    y=5.**(-x); w=np.sqrt(binom.pmf(x,m,p))
    B=np.column_stack([(x/m)**j for j in range(l+1)])*(w*y)[:,None]
    u=w*(1-y)
    return np.linalg.norm(u-B[:,1:]@np.linalg.lstsq(B[:,1:],u,rcond=None)[0])**2

def optimization_checks():
    for m in range(1,7):
        for l in range(m):
            assert abs(interpolation(m,l)-lp(m,l))<1e-8
            for p in (.07,.35,.8,.91):
                assert abs(stochastic(m,l,p)-weighted_ls(m,l,p))<1e-10
        assert abs(interpolation(m,m-1)-4**m/(6**m-1))<1e-12
    print("m, worst absolute error for l from 0 to m")
    for m in range(2,7):print(m,np.round([interpolation(m,l) for l in range(m+1)],8))
    assert abs(interpolation(2,1)-16/35)<1e-12
    p=.25;q=16*p*(1-p)/(25-24*p);r=p/(25-24*p)
    print("Independent syndrome probability",p,"predicted l/m threshold",q)
    print("m, l, lower and upper bounds on stationary mean-square error")
    for m in (100,1000,10000):
        for l in (int(.12*m),int(.20*m)):
            z=binom.sf(l,m,q)
            print(m,l,z,min(1.,z/binom.cdf(l,m,r)))


def generator(table,G,R,J,profile):
    # State is indexed by two syndrome labels, Alice Z sign and Bob X/Y
    def idx(a,b,s,j):return 2*(2*(16*a+b)+s)+j
    rows=[];cols=[];vals=[]
    def put(i,k,w):rows.append(i);cols.append(k);vals.append(w)
    for a,b,s in product(range(16),range(16),range(2)):
        speed=2*J*profile[(a>0)+(b>0)]*(-1)**s
        put(idx(a,b,s,1),idx(a,b,s,0),speed)
        put(idx(a,b,s,0),idx(a,b,s,1),-speed)
        for j in (0,1):
            k=idx(a,b,s,j)
            put(k,k,-2*(G+R))
            put(idx(0,b,s,j),k,R);put(idx(a,0,s,j),k,R)
            for t,u in table[a]: put(idx(t,b,s^(u in (1,2)),j),k,G/15)
            for t,u in table[b]: put(idx(a,t,s,j),k,(1 if u in (0,j+1) else -1)*G/15)
    return coo_matrix((vals,(rows,cols)),shape=(1024,1024)).tocsr()

def signal(table,G,R,J,profile):
    T=pi/(4*J)
    op=generator(table,G,R,J,profile)
    z=np.zeros(1024);z[0]=1.
    out=expm_multiply(op*T,z)
    y=out[1::2].sum()
    Q=np.array([[-G,G],[R+G/15,-R-13*G/15]])
    survival=(expm(T*Q)[0]).sum()
    sig=lambda t:G/(R+16*G/15)*(-np.expm1(-(R+16*G/15)*t))
    def mismatch(t):
        p=sig(t)
        return 2*p*(1-p)*abs(profile[1]-1)+p*p*abs(profile[2]-1)
    err=(1-y)/2
    bound=1-survival**2+J*quad(mismatch,0,T)[0]
    assert -1e-9<err<bound+1e-9
    return err,bound
def export(G,R):
    def h(u):
        p=(15/16)*(-np.expm1(-(16*G/15)*u/R))
        return (-p*log(p/15)-(1-p)*np.log1p(-p))/log(2)
    return R*quad(lambda u:np.exp(-u)*h(u),0,np.inf,epsabs=2e-12)[0]

if __name__=="__main__":
    table=block()
    optimization_checks()
    G=1.;J=1.
    profiles=[[1,1/5,1/25],[1,51/35,19/35],[1,1,9/25],[1,1,1]]
    print("Physical error Gamma=1, J=1. kappa / conditional export bits per time per block")
    print("Sign error and upper bound for six-body, minimax eight, flat-single eight, exact ten")
    for R in (1.,10.,100.,1000.):
        print("kappa",R,"entropy rate",round(export(G,R),7))
        print(np.array([signal(table,G,R,J,v) for v in profiles]))
    for v in profiles: assert abs(signal(table,0.,1.,J,v)[0])<1e-12
    R=1e5
    assert abs(export(G,R)-(log(15*R)+np.euler_gamma)/log(2))<.002
    print("Repair checks passed.")


def diffusion_check(table, G, R):
    """Full labelled generator in the ZZ sector, no binary lumping."""
    r=R+16*G/15; a=G; p=G/r; mu=8*G/15
    pi=np.array([1-p]+[p/15]*15)
    L=np.zeros((16,16))
    for s,row in enumerate(table):
        assert sum(j in (1,2) for t,j in row)==(8 if s else 0)
        for t,j in row:
            L[s,t]+=(1 if j in (0,3) else -1)*G/15
        L[s,0]+=R;L[s,s]-=R+G
    np.testing.assert_allclose(pi[:,None]*L,(pi[:,None]*L).T,atol=1e-13)
    A=np.kron(L,np.eye(16));B=np.kron(np.eye(16),L)
    x=np.array([0]+[1]*15)
    def diffusion(f1,f2):
        H=np.array([1.,f1,f2])[x[:,None]+x[None,:]].ravel()
        K=np.linalg.solve(A+B,A@H)
        pi2=np.kron(pi,pi)
        return -2*np.sum(pi2*((H-K)*(A@(H-K))+K*(B@K)))
    b=r-a
    dmin=2*mu*p*(1-p)*b/(b+2*mu)
    dflat=2*mu*p*(r+2*mu*p)/(r+2*mu)
    np.testing.assert_allclose(diffusion(b/(2*(b+2*mu)),0.),dmin,atol=1e-11)
    np.testing.assert_allclose(diffusion(1.,1.),dflat,atol=1e-11)
    for f1,f2 in [(.2,.04),(.6,.2),(1.4,.6),(-.9,1.6),(.4,.16)]:
        assert diffusion(f1,f2)>=dmin-1e-12
    print("repair rate, minimal and transparent work diffusion",R,dmin,dflat)

if __name__=="__main__":
    for R in (1.,10.,100.,1000.):
        diffusion_check(table,1.,R)
    print("Diffusion checks passed.")
