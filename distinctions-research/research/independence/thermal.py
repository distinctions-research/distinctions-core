"""Numerical checks for thermal. Python 3, NumPy, SciPy. No network or data."""
from functools import reduce
from itertools import product
import numpy as np
from scipy.linalg import expm

k = np.kron
I = np.eye(2, dtype=complex)
X = np.array([[0,1],[1,0]], dtype=complex)
Z = np.diag([1.,-1.]).astype(complex)
rng = np.random.default_rng(38022)
maxerr = 0.
count = 0

def check(a,b):
    global maxerr,count
    gap = float(np.max(np.abs(a-b)))
    assert gap < 5e-10,(a,b,gap)
    maxerr = max(maxerr,gap)
    count += 1

def tr(a):
    return np.trace(a).real

def star(a):
    return a.conj().T

def fmat(a,fun):
    w,u = np.linalg.eigh(a)
    assert w.min() > 0
    return (u*fun(w))@star(u)

def D(a,b):
    return tr(a@(fmat(a,np.log)-fmat(b,np.log)))

def gibbs(h,beta):
    r = expm(-beta*h)
    return r/tr(r)

def td(a,b):
    return np.abs(np.linalg.eigvalsh(a-b)).sum()/2

def ket(x):
    return np.outer(x,x.conj())

def drop(a,dims,index):
    rem = len(a)//dims[index]
    return np.trace(a.reshape((*dims,*dims)),axis1=index,axis2=len(dims)+index).reshape(rem,rem)

def thermal():
    K = (Z+.41*X)/2
    L = (-.27*Z+.68*X)
    swap = np.eye(8).reshape((2,)*6).swapaxes(0,2).reshape(8,8)
    for beta,theta in product((.18,.87,1.51),(.13,.72,np.pi/2)):
        G = rng.standard_normal((4,4))+1j*rng.standard_normal((4,4))
        H = (G+star(G))/7 + k(K,I)+k(I,L)
        rho = gibbs(H,beta)
        TA,TB = gibbs(K,beta),gibbs(L,beta)
        rho0 = k(TA,TB)
        def eA(a):
            return k(I,drop(k(TA,I)@a,[2,2],0))
        def eB(a):
            return k(drop(k(I,TB)@a,[2,2],1),I)
        V = H-eA(H)-eB(H)+eA(eB(H))
        F = fmat(rho,np.sqrt)@fmat(rho0,lambda x:x**(-.5))
        cost = 0.
        for side in [0,1]:
            # Swap A,C, or B,C. Bath C matches the private Hamiltonian.
            Kc,tau,es = [(K,TA,eA),(L,TB,eB)][side]
            R = swap if side==0 else k(I,np.eye(4).reshape((2,)*4).swapaxes(0,1).reshape(4,4))
            U = expm(-1j*theta*R)
            def apply(a):
                return star(U)@a@U-a
            def adj(a):
                b = star(U)@k(a,I)@U
                return drop(k(np.eye(4),tau)@b,[4,2],1)
            energy = k(H,I)+k(np.eye(4),Kc)
            bare = (k(K,I) if side==0 else k(I,L))
            check(apply(k(bare,I)+k(np.eye(4),Kc)),0)
            omega = k(rho,tau)
            omega0 = k(rho0,tau)
            out = U@omega@star(U)
            rho1 = drop(out,[4,2],1)
            W = tr(omega@apply(energy))
            other = drop(rho,[2,2],side)
            sig = k(tau,other) if side==0 else k(other,tau)
            check(beta*W,D(out,omega))
            check(beta*W,D(rho1,rho)+D(rho,sig)-D(rho1,sig))
            if np.isclose(theta,np.pi/2):
                check(rho1,sig)
                check(beta*W,D(sig,rho)+D(rho,sig))
                if side==0:
                    M=drop(k(I,other)@fmat(rho,np.log),[2,2],1)
                    hat = gibbs(-M,1.)
                    C=tr(other@fmat(other,np.log))-np.log(tr(expm(M)))
                    check(D(sig,rho),C+D(tau,hat))
                    assert C>=-1e-10
            V0 = apply(energy)
            V1 = apply(energy-k(V,I))
            check(tr(omega0@(V0@V0-V1@V1)),2*tr(rho0@V@(V-adj(V))))
            sqrt = fmat(omega,np.sqrt)
            affinity = tr(sqrt@star(U)@sqrt@U)
            check(affinity,tr(rho0@star(F)@adj(F)))
            assert np.exp(-beta*W/2) <= affinity+1e-10
            rate = np.sin(theta)**2
            check(1-affinity,rate*tr(rho0@star(F-es(F))@(F-es(F))))
            cost += (1-np.exp(-beta*W/2))/rate
        assert 1-tr(fmat(rho,np.sqrt)@fmat(rho0,np.sqrt))**2 <= cost+1e-10
    print('Gibbs costs, private energy mismatch and equilibrium bounds passed')

def edge(n):
    q = 2**n
    ident = np.eye(q)
    xb,zb = [reduce(k,[a]*n) for a in (X,Z)]
    ops = [reduce(k,[a if j in (i,i+1) else I for j in range(n)])
           for i in range(n-1) for a in [X,Z]]
    v = rng.normal(size=2*q)+1j*rng.normal(size=2*q)
    r = ket(v/np.linalg.norm(v))
    ref = drop(r,[q,2],0)
    proj = np.zeros_like(r)
    for op in (ident,xb,zb,1j*xb@zb):
        proj += k(op,drop(k(op,I)@r,[q,2],0))/q
    for op in ops:
        check(op@zb-zb@op,0)
        u = k(op,I)
        r = (r+u@r@u)/2
    check(r,proj)
    for i in range(n):
        check(drop(r,[2]*(n+1),i),k(np.eye(q//2)*2/q,ref))
    if n==3:
        h = k(ident,ident)-k(zb,zb)
        for t in (.11,.51,np.pi/4):
            u = expm(-1j*t*h)
            r0,r1 = [drop(u@k((ident+s*zb)/q,(ident+xb)/q)@star(u),[q,q],0)
                     for s in (-1,1)]
            check(td(r0,r1),abs(np.sin(2*t)))
    print('Odd spin sweep including external reference passed for n =',n)

def bell(q):
    z = np.diag([1]*(q//2)+[-1]*(q//2))
    eye = np.eye(q)
    v = eye.reshape(-1)/np.sqrt(q)
    w = z.reshape(-1)/np.sqrt(q)
    P = ket(v)
    H = np.eye(q*q)-P
    def work(r):
        return tr(H@(k(eye/q,drop(r,[q,q],0))-r))
    check(work(P)-work(ket(w)),1.)
    classical = [np.diag([1/q if (i+s)%q==j else 0 for i in range(q) for j in range(q)])
                 for s in [0,1]]
    check(work(classical[0])-work(classical[1]),1/q)
    rho = (np.eye(q*q)+np.expm1(1.)*P)/(q*q+np.expm1(1.))
    check(work(rho),np.e/(q*q-1+np.e)-1/(q*q))
    for t in (0,.27,np.pi/2):
        u = np.eye(q*q)+np.expm1(1j*t)*P
        a,b = [drop(ket(u@(v+s*1j*w)/np.sqrt(2)),[q,q],0) for s in [1,-1]]
        check(a,(eye+np.sin(t)*z)/q)
        check(td(a,b),np.sin(t))
    print(f'{q:3d} {1.:.5f} {1/q:.5f} {work(rho):.7f} {td(a,b):.5f}')

if __name__=='__main__':
    thermal()
    for n in (3,5):
        edge(n)
    print('  q     all     sep     Gibbs  signal')
    for q in (2,4,8,16):
        bell(q)

def running():
    """Check a hidden exchange chain with and without the final bridge."""
    Y=1j*X@Z
    K=(I-Z)/2
    eye8=np.eye(8)
    def place(a,i):
        return reduce(k,[a if n==i else I for n in range(3)])
    KA,KR,KB=[place(K,i) for i in range(3)]
    tau=gibbs(K,.85)
    prodstate=k(k(tau,tau),tau)
    def exchange(i,j):
        return sum(place(a,i)@place(a,j) for a in [X,Y])/2
    h0=KA+KR+KB
    arr=np.eye(16).reshape((2,)*8)
    v=[expm(-1j*th*arr.swapaxes(i,3).reshape(16,16)) for i,th in [(0,.5),(2,.91)]]
    rates=[.7,1.4]
    outer=k(eye8,tau)
    def loss(o,i):
        return o-drop(outer@star(v[i])@k(o,I)@v[i],[8,2],1)
    for bridge in [0.,.25]:
        h=h0+.43*exchange(0,1)+bridge*exchange(1,2)
        check(h@h0-h0@h,0)
        def eq(o):
            return sum(rates[i]*loss(o,i) for i in range(2))-1j*(h@o-o@h)
        A=np.array([eq(a.reshape(8,8)).ravel() for a in np.eye(64)]).T
        b=rates[0]*loss(h-KA,0)
        L=np.linalg.lstsq(A,b.reshape(-1),rcond=1e-11)[0].reshape(8,8)
        L=(L+star(L))/2
        check(eq(L),b)
        f=[h-KA-L,-L]
        rate=2*sum(rates[i]*tr(prodstate@f[i]@loss(f[i],i)) for i in range(2))
        defects=[star(v[i])@k(f[i],I)@v[i]-k(f[i],I) for i in range(2)]
        check(rate,sum(rates[i]*tr(k(prodstate,tau)@d@d) for i,d in enumerate(defects)))
        u=expm(-1j*1.6*h)
        b1=star(u)@place(Z,2)@u
        weak=np.linalg.norm(b1@place(X,0)-place(X,0)@b1)
        if bridge==0.:
            check(rate,0.)
            check(weak,0.)
            assert np.linalg.norm(h@KA-KA@h)>.01
        else:
            assert rate>.0001 and weak>.0001
        print(f'Bridge {bridge:.2f}, thermal rate {rate:.8g}, transfer commutator {weak:.8g}')

if __name__=='__main__':
    running()
    print(f'{count} equalities checked, max residual {maxerr:.3g}')
