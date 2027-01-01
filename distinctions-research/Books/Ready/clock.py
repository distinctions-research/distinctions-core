"""Sharp lower envelope for a native pointer probing the clock's own generator."""
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import solve_sylvester

def tangent(b):
    if b*b>=48: return 0.
    def f(t):
        if t < .0001:
            return b*b*(1/12+t*t/120+17*t**4/20160)-4
        return (2*b*b*np.tan(t/2)-t*(b*b+4*t*t))/t**3
    return brentq(f,0,np.pi)

def optimum(b,d):
    z=d*d/(1+np.sqrt(max(0.,1-d*d)))
    t=max(tangent(b),2*np.arcsin(np.sqrt(z/2)))
    w=min(1.,z/(2*np.sin(t/2)**2)) if t else 0
    return w*2*t*t/(b*b+4*t*t),np.array([0.,t,-t]),np.array([1-w,w/2,w/2])

def main():
    rng=np.random.default_rng(17339)
    for b in [1.,4.,10.]:
        print('b = %2g | tangent %.9f | full contrast %.9f'%(b,tangent(b),optimum(b,1)[0]))
    worst=0.
    for b in (0.25,1.,2.,4.,6.,6.92,7.,10.,30.):
        for d in np.linspace(0,1,51):
            f,E,p=optimum(b,d)
            G=np.diag(E)
            S=solve_sylvester(b*np.eye(3)-2j*G,np.zeros_like(G),b*np.eye(3))
            a=np.sqrt(p);rho=np.outer(a,a);v=a*np.exp(-1j*E)
            d_obs=np.linalg.svd(rho-np.outer(v,v.conj()),compute_uv=False).sum()/2
            worst=max(worst,abs(d_obs-d),abs(a@((np.eye(3)-S.real)/2)@a-f))
        for i in range(400):
            e=rng.normal(size=6)*rng.uniform(.1,14)
            A=rng.normal(size=(6,1+i%4))+1j*rng.normal(size=(6,1+i%4))
            rho=A@A.conj().T;rho/=np.trace(rho).real
            U=np.diag(np.exp(-1j*e))
            d=min(1,np.linalg.svd(rho-U@rho@U.conj().T,compute_uv=False).sum()/2)
            f=np.diag(rho).real@(2*e**2/(b**2+4*e**2))
            assert f+1e-11>=optimum(b,d)[0]
    print('459 attaining clocks, max residual %.3g, 3600 random spectra and states checked'%worst)
    assert worst<1e-10
if __name__=='__main__':main()
