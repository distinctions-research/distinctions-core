"""Noncommuting tag observables. Direct tests of the moment and leakage inequalities."""
import numpy as np
from math import prod
from itertools import product
def check():
    rng=np.random.default_rng(7701)
    for n,r in [(4,1),(6,2),(8,3)]:
        signs=np.array(list(product([-1.,1.],repeat=n)))
        z=rng.normal(size=(len(signs),7))+1j*rng.normal(size=(len(signs),7))
        z/=np.linalg.norm(z,axis=1)[:,None]
        states=z[:,:,None]*z[:,None,:].conj()
        eig,P=np.linalg.eigh(states.mean(0));P=P[:,-r:]
        eps=1-eig[-r:].sum()
        for feedback in [False,True]:
            obs=np.zeros_like(states)
            contrasts=[]
            for j in range(n):
                c=0
                for prefix in product([-1.,1.],repeat=j if feedback else 0):
                    mask=(signs[:,:len(prefix)]==prefix).all(axis=1)
                    y=signs[mask,j,None,None]*states[mask]
                    e,U=np.linalg.eigh(y.mean(0))
                    c+=mask.mean()*abs(e).sum()
                    obs[mask]+=signs[mask,j,None,None]*((U*np.sign(e))@U.conj().T)
                contrasts.append(c)
            if not feedback:
                e,V=np.linalg.eigh(obs)
                for t in [.05,.3,1.,2.]:
                    mass=(abs(V.conj().transpose(0,2,1)@P)**2).sum(axis=2)
                    assert np.mean((mass*np.exp(t*e)).sum(axis=1))<=r*np.cosh(t)**n+1e-11
            singular=np.linalg.svd(obs@P,compute_uv=False)
            for k in range(1,8):
                raw=((singular**(2*k)).sum(axis=1)).mean()
                cap=r*((signs.sum(axis=1))**(2*k)).mean()
                assert raw<=cap+1e-9
                assert np.sum(np.maximum(0,np.array(contrasts)-eps)**2)<=(1+np.sqrt(eps))**2*(prod(range(1,2*k,2))*r)**(1/k)+1e-9
            print('N=%d prefix=%s optimal mean contrast %.6f, outside success rank %.6f'%(n,feedback,np.mean(contrasts),eps))
if __name__=='__main__':check()
