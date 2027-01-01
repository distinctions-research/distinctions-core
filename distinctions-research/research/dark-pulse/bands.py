"""Trace identities, spin multiplicities, and response roots. No external data."""
import numpy as np
from math import comb
from scipy.optimize import brentq
from scipy.linalg import expm
from fractions import Fraction as F
from pathlib import Path
def sectors(L):
    return [(k+1,comb(L,i)-(comb(L,i-1) if i else 0)) for i in range((L+1)//2)
            for k in [L-2*i] if k]
def prob(L):
    a=sectors(L)
    return np.array([q for q,m in a]), np.array([m*(q*q-1)/sum(mm*(qq*qq-1) for qq,mm in a) for q,m in a])
def low(L):
    q,w=prob(L)
    def price(z):return z-8.5-.30*np.sum(w*(q*q-4)/(q*q-z/4))
    return brentq(price,8.5,8.8)
def check():
    rng=np.random.default_rng(9891)
    I=np.eye(2)
    P=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
    for q in range(2,33):
        j=(q-1)*.5;c=j*(j+1)
        m=np.arange(-j,j+1)
        jp=np.diag(np.sqrt((j-m[:-1])*(j+m[:-1]+1)),-1)
        J=np.array([.5*(jp+jp.T),-.5j*(jp-jp.T),np.diag(m)])
        bases=np.array([np.kron(a,b) for a,b in zip(P,J)])
        D=bases.sum(axis=0);Id=np.eye(2*q)
        pp=(D+(j+1)*Id)/q;pm=Id-pp
        assert np.allclose(pp@pp,pp) and np.allclose(D@pp,j*pp)
        assert abs(np.trace((pp-pm)@D)-4*c)<1e-9
        for a in range(4):
            y=rng.normal(size=3);y-=y.mean();y/=np.linalg.norm(y)
            X=np.einsum('a,aij->ij',-y,bases)
            W=np.trace(pp@X@pm@X).real
            assert np.isclose(W,c*(4*c-3)/(5*q),atol=1e-11)
            assert np.isclose(1/3+W/(q*c),8/15-4/(5*q*q))
            # Direct trace norm second difference.
            d=.00035
            def value(t):
                dy=np.einsum('a,aij->ij',np.exp(-t*y),bases)
                return sum(abs(np.linalg.eigvalsh(dy)))/(4*c)
            assert abs((value(d)+value(-d)-2)/d**2-(8/15-4/(5*q*q)))<5e-7
        if q<11:
            # Exact finite matrix quench, propagating both flag sectors.
            for t in [.051,.32,.71]:
                d=1.e-6
                def work(z):
                    U=expm(-2j*t*(D+z*X))
                    return (np.trace(U@pp@U.conj().T@X)-np.trace(U.conj().T@pm@U@X)).real/(4*c)
                response=(work(d)-work(-d))/(2*d)
                assert abs(response-W/(c*q)*(1-np.cos(2*q*t)))<5e-8
    for L in list(range(1,101))+[160,256,512]:
        bins=sectors(L)
        assert sum(q*m for q,m in bins)+(0 if L%2 else comb(L,L//2)-comb(L,L//2-1))==2**L
        weights=[m*(q*q-1) for q,m in bins]
        assert sum(weights)==(2*L+L%2)*comb(L,L//2)
        assert sum(weights)**2>=L*4**L
        avg=sum(F(m,q*q) for m,(q,n) in zip(weights,bins))/sum(weights)
        assert F(0)<avg<=F(1,4)
        a=low(L)
        assert 8.5<=a<8.8
        if L>1:assert 8.8-1.2*float(avg)<a
        if 2<=L<=64:
            q,w=prob(L)
            b=4*q[q>2]**2;g=.3*w[q>2]*(1-16/b)
            C=np.diag(np.r_[8.5,b])
            C[0,1:]=np.sqrt(g*b);C[1:,0]=-np.sqrt(g*b)
            eigs=np.linalg.eigvals(C)
            assert max(abs(eigs.imag))<1e-8 and abs(min(eigs.real)-a)<1e-9
            assert all(np.sort(eigs.real)[1:]<np.sort(b)+1e-7)
    print('31 spin sectors, 124 trace Hessians, 27 signed unitary step responses, 103 size tests and 63 coupled spectra passed.')
    for L in [1,2,3,4,8,16,32,64,128,256,512]:
        print('L =',L, 'low squared frequency in curvature units',round(low(L),9))
if __name__=='__main__':check()
