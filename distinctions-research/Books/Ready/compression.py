"""Finite readiness costs for the compression supplement. Requires NumPy."""
from itertools import product
import numpy as np

rng = np.random.default_rng(127)
eps = 2e-10


def phi(p):
    return np.abs(p[:, None] - p).sum() / 2


def stochastic(p):
    # A convex mixture of permutations
    return rng.dirichlet(np.ones(3)) @ np.array([rng.permutation(p) for _ in range(3)])


def classical():
    checked = 0
    for size in [2, 3, 4, 8, 16]:
        for _ in range(100):
            p = rng.dirichlet(np.ones(size))
            u, v = stochastic(p), stochastic(p)
            for w in [.5, rng.random()]:
                d = np.abs(u-v).sum() / 2
                q = w*u+(1-w)*v
                assert 2*min(w, 1-w)*d <= phi(p)-phi(q)+eps
                checked += 1
        n = 1000
        b = (size-1)/(n-1+size*(size**2-1)/6)
        p = np.eye(size)[0]
        for _ in range(n):
            gaps = p[:-1]-p[1:]
            k = np.argmax(gaps)
            assert gaps[k]+eps >= b
            v = p.copy()
            v[k] -= b
            v[k+1] += b
            q = (p+v)/2
            assert abs(phi(p)-phi(q)-b) < eps
            p = q
        assert abs(phi(p)+n*b-(size-1)) < eps
    print('Classical budget:', checked, 'biased and fair checks, 5000 sharp updates')


def signs(n):
    return np.array(list(product([-1., 1.], repeat=n)))


def qubit():
    for n in range(1,11):
        X = signs(n)
        for h in [0, 2, 7]:
            angles = np.arcsin(1/np.sqrt(np.arange(n+h,h,-1)))
            for t in range(1,n+1):
                y = np.exp(1j*(X[:,:t] @ angles[:t]))
                for i in range(t):
                    d = abs(np.mean(X[:,i]*y))
                    if h == 0 and t == n and i == t-1:
                        predicted = 1/np.sqrt(n)
                    else:
                        predicted = np.sqrt((n+h-t)/((n+h)*(n+h-1-i)))
                    assert abs(d-predicted)<eps
        theta = np.arcsin(1/np.sqrt(n))
        y = np.exp(1j*(theta*X.sum(axis=1)))
        d = np.abs(X.T@y)/len(X)
        assert np.max(abs(d - np.sin(theta)*np.cos(theta)**(n-1)))<eps
        # One-bit model, updating the conditional mean
        p = np.ones(len(X))
        for i in range(n):
            p = np.where(X[:,i]>0,p,(1-2/n)*p-2/n)
        assert np.max(abs(abs(X.T@p)/len(X)-2/n*(1-1/n)**(n-1)))<eps
        # Conditional prefix optimum
        target = rng.random(n)
        target /= np.linalg.norm(target)
        R = np.sqrt(np.cumsum(target**2))
        angles = np.arccos(np.r_[0., R[:-1]] / R)
        y = np.exp(1j*(X @ angles))
        for j in range(n):
            m = y.reshape(2**j, 2, -1).mean(axis=2)
            assert np.max(abs(abs(m[:,1]-m[:,0])/2-target[j]))<eps
        # Attenuated case at a constant newest contrast.
        eta=.92
        d = np.sum(eta**(-2*np.arange(1,n+1)))**(-.5)
        y = np.ones(len(X), dtype=complex)
        for j in range(n):
            a = np.arcsin(min(1.,d/(eta*abs(y.mean()))))
            y *= eta*np.exp(1j*X[:,j]*a)
            assert abs(abs((y*X[:,j]).mean())-d)<eps
        assert abs(y.mean())<1e-6
    print('Exhaustive signs through N=10: scheduled, fixed, prefix, deadline and loss tests passed.')


def tree(n):
    # Entries are complex coordinates in a single Bloch plane.
    if n==0:
        return 1., np.array([1.+0j]), np.ones(1), {}
    a,A,x,P = tree(n-1)
    b,B,y,Q = tree(n-1)
    p = rng.uniform(.05,.95)
    d = rng.uniform(0,(a+b)/2)
    sep = max(abs(a-b), 2*d)
    angle = np.arccos(np.clip((a*a+b*b-sep**2)/(2*a*b),-1.,1.))
    points = np.r_[A,B*np.exp(1j*angle)]
    weights = np.r_[p*x,(1-p)*y]
    z = points@weights
    r = np.sqrt(p*a*a+(1-p)*b*b-p*(1-p)*sep**2)
    assert abs(abs(z)-r)<eps
    req = {'':d}
    req.update({'0'+k:t for k,t in P.items()})
    req.update({'1'+k:t for k,t in Q.items()})
    return r,points*np.exp(-1j*np.angle(z)),weights,req


def biased():
    n=8
    for _ in range(10):
        _,pts,w,req=tree(n)
        for prefix,target in req.items():
            j=len(prefix)
            i=int('0'+prefix,2) << (n-j)
            m=2**(n-j-1)
            def center(lo):
                sl=slice(lo, lo+m)
                return pts[sl]@w[sl]/w[sl].sum()
            assert abs(center(i+m)-center(i))/2+eps>=target
    print('Correlated tree: all 2550 prefix demands verified.')


def unitary(n):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]


def reported():
    checked=0
    for n in [2,3,5,8]:
        for _ in range(100):
            p=rng.dirichlet(np.ones(n))
            def evolve():
                U=unitary(n)
                return (U*p)@U.conj().T
            u,v=evolve(),evolve()
            # One Kraus operator per report, arbitrary input/readout bases.
            U,V=unitary(n),unitary(n)
            a=rng.random(n)
            K=[(U*np.sqrt(x))@V.conj().T for x in (a,1-a)]
            d=abs(np.trace(K[0]@(u-v)@K[0].conj().T).real)
            q=sum(L@((u+v)*.5)@L.conj().T for L in K)
            assert d+phi(np.linalg.eigvalsh(q))<phi(p)+eps
            checked+=1
    for n in [1,2,5,9,50,100]:
        r=1.
        for k in range(n,0,-1):
            s=1/np.sqrt(k)
            c=np.sqrt(1-s*s)
            assert abs(r*s*s-1/n)<eps
            r*=c*c
        assert abs(r)<eps
    print('Actual reports:',checked,'random quantum instruments and 6 sharp schedules passed.')


if __name__=='__main__':
    classical()
    qubit()
    biased()
    reported()
