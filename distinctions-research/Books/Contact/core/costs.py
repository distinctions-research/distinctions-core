"""Small independent checks for §§29–30, 33, 40–42. Double precision, fixed seed."""
import numpy as np
from scipy.linalg import expm
from itertools import product, combinations
from functools import reduce
rng=np.random.default_rng(12184)
pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
def op(n,d):return reduce(np.kron,[pauli[d[i]] if i in d else np.eye(2) for i in range(n)])
def dist(a,b):return float(np.sum(np.abs(np.linalg.eigvalsh(a-b)))/2)
def projector(x):return np.outer(x,x.conj())
def reduced(x,d):
    a=x.reshape(d,-1)
    return a @ a.conj().T
for n,k in [(4,2),(5,3),(6,3)]:
    d=2**(n-k)
    terms=[op(n,{i:a,n-k+i:a}) for i in range(n-k) for a in (0,2)]
    terms+=[op(n,{i:2}) for i in range(2*(n-k),n)]
    G=sum(2.**(-i)*term for i,term in enumerate(terms,1))
    pert=sum(rng.normal()*op(n,{i:a})for i in range(n) for a in range(3))
    pert+=sum(rng.normal()*op(n,{i:a,i+1:b})for i in range(n-1) for a,b in product(range(3),repeat=2))
    scores=[]
    for t in (0.,1.e-7):
        eig,V=np.linalg.eigh(G+t*pert)
        assert np.min(np.diff(eig))>1.e-3
        rs=[reduced(v,d) for v in V.T]
        diam=max(dist(a,b) for a,b in combinations(rs,2))
        scores.append((1+diam)/2)
    assert scores[0]<.50000000001 and scores[1]<.5001
    print("Bell matching and connected perturbation",n,k,scores)
for d,m in [(16,2),(8,4)]:
    D=d*m; U=np.linalg.qr(rng.normal(size=(D,D))+1j*rng.normal(size=(D,D)))[0]
    r=[reduced(x,d) for x in U.T]
    for i,x in enumerate(U.T):
        Q=np.linalg.qr(x.reshape(d,m))[0]
        P=Q@Q.conj().T
        a=[np.trace(P@r[j]).real for j in range(D) if j!=i]
        assert min(a)<=(m*m-1)/(D-1)+1e-11
        assert abs(sum(a)-(m*m-1))<1e-9
print("Reduced support identity and stationary threshold checked")
D=12
def herm():
    z=rng.normal(size=(D,D))+1j*rng.normal(size=(D,D))
    return z+z.conj().T
for _ in range(10):
    G,L=herm(),herm()
    G-=np.trace(G)/D*np.eye(D)
    C=1j*(G@L-L@G)
    assert abs(np.trace(C))<1.e-9 and abs(np.trace(C@G))<1.e-9
    U=expm(-1j*L)
    A=U@G@U.conj().T
    for a in np.linspace(0,2,17):
        assert np.linalg.norm(A-G)<=2*np.linalg.norm(A-a*G)+1.e-10
    for s in [0,.02,.3,.7,1]:
        spec=np.ones(D)*s/D;spec[0]+=1-s
        states=[(1-s)*projector(v)+s*np.eye(D)/D for v in U.T]
        assert np.allclose(np.linalg.eigvalsh(states[0])[::-1],spec)
        assert np.isclose(dist(*states[:2]),1-s)
print("Internal conjugation and entropy equality checked")
# Triangle-free graph with arbitrary cross-axes on every bond and arbitrary fields
n=4;E=[(0,1),(1,2),(2,3),(0,3)]
J=rng.uniform(.1,2,size=(4,3));g=rng.normal(size=(4,3))
G=C=extras=0j
for e,(i,j) in enumerate(E):
    for a in range(3):
        term=J[e,a]*op(n,{i:a,j:a})
        G+=term;C+=g[e,a]*term
        extras+=rng.normal()*op(n,{i:a})
        for b in range(3):
            if a!=b: extras+=rng.normal()*op(n,{i:a,j:b})
value=sum(4*J[e,a]**2*J[f,b]**2*(g[e,a]-g[f,b])**2
          for e,f in combinations(range(len(E)),2) if set(E[e])&set(E[f])
          for a,b in product(range(3),repeat=2) if a!=b)
cost=lambda B:np.linalg.norm(G@B-B@G)**2/(2**n)
assert np.isclose(value,cost(C)) and np.isclose(cost(C+extras),value+cost(extras))
print("Anisotropic Dirichlet cost and orthogonal residual",value,cost(extras))
