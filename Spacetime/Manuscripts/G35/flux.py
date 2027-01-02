#!/usr/bin/env python3
"""Checks for Flux.md. Requires NumPy only."""
import numpy as np
from itertools import product

def eq(a,b):
    np.testing.assert_allclose(a,b,rtol=3e-12,atol=2e-13)

def charge_ladder(L):
    g=0.73
    kappa=0.28
    phi=np.pi/7
    J=g/(np.sqrt(3)*np.sin(phi))
    signs=(-1,1)
    for a in signs:
        k=2*np.pi*a/3
        eq(-2*J*np.cos(k+phi)-J*np.cos(phi),g*a)
        assert np.sign(np.sin(k+phi))==a
    nmax=2*L
    levels=np.arange(1,nmax,2)
    c=np.sqrt(2/(L+1))*np.sin(np.pi*np.arange(1,L+1)/(L+1))
    eq(c@c,1.)
    ob=np.ones(L-1)*.5
    Jpath=np.diag(ob,1)+np.diag(ob,-1)
    pmax=np.linalg.eigvalsh(Jpath)[-1]
    eq(pmax,np.cos(np.pi/(L+1)))
    eq(Jpath@c,pmax*c)
    X=list(product(signs,signs,range(nmax+1),signs))
    index={x:i for i,x in enumerate(X)}
    Q=np.zeros(len(X))
    W=np.arange(len(X))
    for i,(a,b,n,tau) in enumerate(X):
        k=np.pi*((tau+3*n)%6)/3
        e=kappa*(2-2*np.cos(k))+2*g*n-kappa*(2-(-1)**n)
        eq(e,2*g*n)
        eq(2*kappa*np.sin(k),np.sqrt(3)*kappa*tau*(-1)**n)
        Q[i]=g*(a+b)+e
        if n%2:
            j=index[b,-a,n+a,tau]
            assert W[i]==i and W[j]==j
            W[i]=j
            W[j]=i
    assert np.array_equal(W[W],np.arange(len(X)))
    eq(Q,Q[W])
    # Begin with three separate Bell pairs and a common coherent ladder.
    work=list(product(signs,repeat=3))
    code=np.zeros((len(work),len(X)))
    for r,(a,b,tau) in enumerate(work):
        code[r,[index[a,b,n,tau] for n in levels]]=c
    out=code[:,W]
    eq(out@out.T,np.eye(8))
    eq(out[:,W],code)
    # Physical output on every row has only the intended job values.
    residual=[]
    for r,(a,b,tau) in enumerate(work):
        amp=out[r,[index[b,-a,n,tau] for n in range(nmax+1)]]
        eq(amp@amp,1)
        residual.append(amp)
    residual=np.array(residual)
    # All four B,C alternatives have identical remaining amplitude at fixed A.
    eq(residual[:4],np.tile(residual[0],(4,1)))
    eq(residual[4:],np.tile(residual[-1],(4,1)))
    u,v=residual[0],residual[-1]
    eq(u@v,pmax)
    F=(u+v)@(u+v)/4
    eq(F,(1+pmax)/2)
    # Guessing the basis sign from the ladder alone.
    difference=np.outer(u,u)-np.outer(v,v)
    guess=.5+.25*np.abs(np.linalg.eigvalsh(difference)).sum()
    eq(guess,.5+.5*np.sin(np.pi/(L+1)))
    # Dephasing the ladder with a record of its input level.
    u0=np.zeros((L,nmax+1))
    v0=u0.copy()
    for j,n in enumerate(levels):
        u0[j,n-1]=v0[j,n+1]=c[j]
    eq(np.sum((u0+v0)**2)/4,.5)
    # Actual conserved covariance in the two transported logical frames.
    s=np.array([a for a,b,tau in work])
    X0=np.sum(s[:,None]*code**2*Q)/8
    X1=np.sum(s[:,None]*out**2*Q)/8
    eq(X0,g)
    eq(X1,X0)
    width=Q.max()-Q.min()
    eq(width,4*g*(L+1))
    assert abs(X1+g) <= width*np.sqrt(1-F)+1e-13
    # Verify the finite-time and limiting necessary conditions.
    T=80
    assert np.sqrt(4*g*g*T) <= np.sqrt(width**2/4-g*g)+2*width*np.sqrt((T//2)*(1-F))
    assert (1-F)/2>=g*g/width**2-1e-14
    return F,guess,width/g

def moving():
    h=np.linspace(-2.,2.,21)
    hp=np.linspace(-1.,3.,17)
    p=(1+h**2)
    r=(2+hp**2)
    p/=p.sum()
    r/=r.sum()
    joint=p[:,None]*r[None,:]
    def clock(k):
        return (np.hypot(k,2.)-np.hypot(k,1.))/2
    u=clock(h)
    v=clock(hp)
    for sign in (1,-1):
        cost=np.sum(joint*(u[:,None]-sign*v[None,:])**2)
        predicted=p@(u-p@u)**2+r@(v-r@v)**2+(p@u-sign*(r@v))**2
        eq(predicted,cost)
        print("recoil sign",sign,"mean square transported half-gap change",f"{cost:.9f}")
    # Rotations with fixed radius evade the product-patch argument.
    eq(clock(-h),u)

def transient():
    # A zero-gap job enters either of two opposite effective gaps,
    # using a coherent reserve.  Conserve one observable with eigenvalues +/-1.
    # z is the job sign. b is the coherent incoming reserve sign.
    # Store o=z*b and use output Q=o*Z_job. Read o as the physical flag.
    z=np.array([-1,1])
    v=np.zeros((2,2,2))  # reference, job, environment
    v[0,0,:]=v[1,1,:]=.5
    w=np.empty_like(v)
    w[:,0,:]=v[:,0,::-1]
    w[:,1,:]=v[:,1,:]
    eq(w,v)
    qin=np.tile(z,(2,1))
    qout=z[:,None]*z[None,:]
    for a,b in product(range(2),repeat=2):
        eq(qin[a,b],qout[a,b if a==1 else 1-b])
    weights=np.sum(w*w,axis=(0,1))
    eq(weights,[.5,.5])
    eq(weights@z,0)
    eq(weights@(z*z),1)
    print("transient split from zero gap, conditional Bell tests exact, E|jump|^2 = 1")
    # Half-gap vector martingale on a longer bounded tree.
    rng=np.random.default_rng(350)
    x=rng.normal(size=(128,3))*.15
    old=np.mean(np.sum(x*x,axis=1))
    cost=0.
    while len(x)>1:
        y=x[::2]*.5+x[1::2]*.5
        cost+=np.mean(np.sum((x-np.repeat(y,2,axis=0))**2,axis=1))
        x=y
    eq(old-x[0]@x[0],cost)
    print("seven-step dyadic martingale equality",f"{cost:.10f}")

if __name__=="__main__":
    print(" L    F_old      C_guess   total_width/g")
    for L in (1,2,3,4,8,16,32,64):
        F,guess,width=charge_ladder(L)
        print(f"{L:2d}  {F:.8f}  {guess:.8f}  {width:.0f}")
    transient()
    moving()
    print("Flux checks passed.")
