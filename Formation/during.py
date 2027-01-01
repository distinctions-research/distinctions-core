"""Finite controls for During.md. These do not simulate the large-N limit."""
from force import generate,exterior,check
from fractions import Fraction as F
from itertools import combinations
from math import pi
import numpy as np
from scipy.linalg import expm
assert F(1,4)*(1-2*F(4,9)**2)==F(49,324)
assert F(49,324)**2>F(228,10000)
p=(1-2*F(2012,3000)**4)/4
assert p*p-F(36,1000)**2/2>F(215,10000)>F(21,1000)
assert F(49,100)*F(21,1000)>F(1,100)
assert (-96+18+50+8,104-96-9,104-192+36+50)==(-20,-1,-2)
def geometry():
    nball=ntable=0
    for n in range(4,25,2):
        for k,assignment in enumerate(generate(n)[0]):
            ntable+=1
            A=np.eye(n)+np.roll(np.eye(n),1,axis=1)
            for i in range(1,n): A[i,assignment[i]]+=1
            M=A.T@A
            eig,vec=np.linalg.eigh(M)
            C=(vec*np.cos(pi/6*np.sqrt(np.maximum(0,eig))))@vec.T
            assert np.linalg.eigvalsh(np.eye(n)-M/9-C)[0]>-1e-12
            assert np.linalg.eigvalsh(C)[0]>-1e-12
            for j in range(1,n,2):
                ids=[(j-1)%n,j,(j+1)%n]
                if -k%n in ids:continue
                nball+=1
                a,b,c=ids
                def D(i,l):return C[i,i]*C[l,l]-C[i,l]**2
                P=(1-D(a,b)**2-D(b,c)**2+D(a,c)**2)/4
                assert P>=49/324-1e-10
    print('All-table test',ntable,'tables and',nball,'eligible triples')
def test(n,q,lam):
    tables,_=generate(n)
    d,S,W=exterior(n,q,tables,lam)
    S=S.toarray()
    H=S+S.T+W.toarray()
    U=expm(-1j*pi/(6*lam)*H)
    L=len(tables)
    occupations=np.array([sum(1<<i for i in I) for I in combinations(range(2*n),q)])
    inds=np.tile(np.arange(d),L)
    rho=np.zeros_like(H)
    rho[:d,:d]=np.eye(d)/d
    Z=np.array([[(-1)**(int(i&k).bit_count()) for i in occupations] for k in range(4**n)])
    check(Z.T@Z/len(Z),np.eye(d))
    for _ in range(3):
        rho=U@rho@U.conj().T
        pinched=rho*(inds[:,None]==inds[None,:])
        check(np.trace(pinched),1)
        check(np.trace(S@rho),np.trace(S@pinched))
        assert np.linalg.eigvalsh(pinched)[-1]<=1/d+1e-10
        rho=pinched
    # At full fixed-charge and table trace, retain the coherent table between readings.
    triple=(occupations>>n)&7
    both=np.isin(triple[:,None]^triple[None,:],[2,5])
    V=U.reshape(L,d,L,d).transpose(1,3,0,2)
    P=0.;P2=0.
    for i in range(d):
        A=np.zeros((L,L),complex)
        B=A.copy()
        for j in np.flatnonzero(both[i]):
            A+=V[i,j]@V[i,j].conj().T
            B+=V[j,i].conj().T@V[j,i]
        P+=np.trace(A).real/(d*L)
        P2+=np.trace(A@B).real/(d*L)
    assert 0<P2<P<1
    print('Three inspections with coherent tables',n,q,'P and joint',round(P,7),round(P2,7))
if __name__=='__main__':
    geometry()
    test(3,3,.71)
    test(4,2,.31)
