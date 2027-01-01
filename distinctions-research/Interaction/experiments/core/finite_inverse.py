"""Recover a varying two-axis profile from destination probabilities alone.
Fourier transform in the two transverse directions. Use a convergent moment
series for a matched detector. See §§38–39 for the analytic proof.
"""
import numpy as np
from math import comb
from maintenance import pars, delta
from signals import X,Y,Z
n=14
mu=1.5+delta**2
k=2*np.pi*np.arange(n)/n
ky,kz=[t.reshape(-1,1) for t in np.meshgrid(k,k,indexing='ij')]
exps=np.stack([np.exp(2j*ky[:,0]),np.exp(2j*kz[:,0])])
shift=np.roll(np.eye(n),1,axis=1)
Dx=(shift-shift.T)/(2j)
site=np.arange(n)
def phases(c):
    a=np.arccos(np.clip(4*(1/16+delta**2/4-c)/delta,-1,1))
    low,high=0*a,0*a+np.pi
    for _ in range(55):
        m=(low+high)/2
        above=(m+3*np.arcsin(delta*np.sin(m))>=a)
        low,high=np.where(above,low,m),np.where(above,m,high)
    return (low+high)/2
def measured(c,r,order=16):
    p=phases(c)
    def hop(k,phi):
        return np.sin(k+pars(phi)[0])+delta*np.sin(3*k+phi)
    H=np.kron(Dx,X)[None,:,:]+np.kron(np.eye(n)[None]*hop(ky,p[0])[:,:,None],Y)+np.kron(np.eye(n)[None]*hop(kz,p[1])[:,:,None],Z)
    assert np.max(abs(H-H.conj().transpose(0,2,1)))<1e-14
    L=-r*(H@H)
    # M_l = (-r H^2)^l. For even displacements only even powers contribute.
    M=L
    q=0.
    A=[None]
    p2=np.zeros_like(c)
    for ell in range(1,order+1):
        D=M.reshape(n*n,n,2,n,2)[:,site,:,site,:].transpose(1,0,2,3)
        q-=4**ell/2*np.trace(D[:,0],axis1=-2,axis2=-1).real.mean()/2
        A.append((exps@D.reshape(n*n,-1)).reshape(2,n,4)/(n*n))
        for a in range(1,ell):
            p2+=comb(2*ell,2*a)*(A[a].conj()*A[ell-a]).real.sum(-1)/2
        M=M@L
    return q,p2
def check():
    phi=np.array([1.52+.84*np.sin(k),1.43+.80*np.cos(2*k+.7)])
    c=pars(phi)[2]
    gamma=18.
    r=gamma**-2
    q,p=measured(c,r,20)
    q1,p1=measured(c,r,16)
    beta=4*r*(3+2*delta)**2
    print('q and p2 range',q,p.min(),p.max(),'tail bound 16',beta**17/(1-beta))
    assert max(abs(q1-q),abs(p-p1).max())<2.e-14
    def obs(q,p):return 2*mu**2*p/(3*q**2)
    y=obs(q,p)
    est=y.copy()
    tau=q/(2*mu)
    print('all 28 phases unknown, initial intensity error',abs(y-c).max())
    assert abs(est-c).max()>.0001
    for step in range(12):
        t,x=measured(est,tau)
        est+=y-obs(t,x)
        tau*=q/t
        print(step+1,'est rate',tau**-.5,'sup error in c',abs(est-c).max())
    assert abs(tau**-.5-gamma)<1.e-9 and np.max(abs(est-c))<1.e-10
    assert np.max(abs(phases(est)-phi))<1.e-8
if __name__=='__main__':check()
