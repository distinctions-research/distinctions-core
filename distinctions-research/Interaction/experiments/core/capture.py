"""Detector without timestamps. Exact spectral integrals vs numerical quadrature."""
from maintenance import chain, pars, infer, delta
import numpy as np
from scipy.integrate import quad_vec
from math import pi
def assay(H,gamma):
    E,U=np.linalg.eigh(H)
    a=U*U[0,:].conj()
    # gamma/(gamma+i(E_j-E_k)) is the characteristic function for the waiting law
    C=gamma/(gamma+1j*(E[:,None]-E[None,:]))
    dist=np.einsum('ij,jk,ik->i',a,C,a.conj()).real
    assert min(dist)>-1e-13 and abs(dist.sum()-1)<1e-11
    odd=np.sum(abs(U[0,:])**2*2*E**2/(gamma**2+4*E**2))
    assert abs(odd-sum(dist[1::2]))<2e-14
    return dist,odd
def check():
    c0=delta**2/4
    for p in (0.,.4,1.1,1.7,2.34,pi):
        H=chain(p,40)
        c=pars(p)[2]
        err=[]
        for gamma in (8.,16.,32.,64.):
            prob,o=assay(H,gamma)
            assert o>=2*(H@H)[0,0].real/(gamma**2+4*np.linalg.norm(H,2)**2)-1e-14
            chat=c0*prob[2]/prob[4]
            err.append(abs(chat-c))
            if p==1.1:
                print("rate, odd, p2, p4, c estimate, truth",gamma,o,prob[2],prob[4],chat,c)
                E,U=np.linalg.eigh(H)
                I=quad_vec(lambda z:np.exp(-z)*abs(U@(np.exp(-1j*E*z/gamma)*U[0,:].conj()))**2,0,65,epsabs=1.e-14)[0]
                assert max(abs(I-prob))<1e-14
        assert err[-1]<.0006 and err[-1]<err[0]/20
        print("angle",p,"errors in intensity",err)
    # No exponential assumption for the relative short-window result
    H=chain(1.1,40)
    E,U=np.linalg.eigh(H)
    def hits(t):return abs(U@(np.exp(-1j*E*t)*U[0,:].conj()))**2
    for t in (.05,.025,.0125):
        q=.4*hits(.66*t)+.6*hits(t)
        assert abs(c0*q[2]/q[4]-pars(1.1)[2])<.1*t*t
    print("Unobserved common waiting law check passed.")
if __name__=='__main__': check()
