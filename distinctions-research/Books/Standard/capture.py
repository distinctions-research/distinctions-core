"""Finite checks for clock-free reconstruction under unequal capture.

Run with Python 3.11+, NumPy and SciPy.  One BLAS thread is preferred.
All matrices act on a single mobile excitation. Numerical quadrature is
deterministic; no detector counts or noise are simulated.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['MKL_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

A,B=1/16,1/32
X,Y,Z=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
def angles(s):
    return np.arcsin(2*s),np.arcsin(-3*s/A),np.arcsin(s/B)
def phase(s):
    t,p,q=angles(s)
    return np.cos(2*t+p-q)
def to_s(c):
    return np.array([brentq(lambda u:phase(u)-x,0,3/160,xtol=2e-16)
                     for x in c.flat]).reshape(c.shape)
def symbol(k,s):
    t,p,q=angles(s)
    return np.sin(k+t)+A*np.sin(3*k+p)+B*np.sin(5*k+q)
def optical(c):
    t,p,q=angles(to_s(c))
    return 1/(np.cos(t)+3*A*np.cos(p)+5*B*np.cos(q))
def kernel(a,mode,L):
    # Denominator at each address, step numerator, integration weights
    if mode=='guide':
        # The [0,pi] integral of the bipartite squared block can also
        # be integrated over a whole circle since F(-z)=parity F(z) parity.
        k=np.pi*(np.arange(L)+.5)/L
        z=np.exp(-1j*k)
        return 1+z[:,None]**2*(1-a),z,2*np.sin(k)**2/L
    u=np.pi*((np.arange(L)+.5)/L-.5)
    return np.cos(u[:,None])*a-1j*np.sin(u[:,None]),-2j*np.cos(u),np.ones(L)/L

def generic(h,a,rho,mode,L=180):
    d,b,w=kernel(a,mode,L)
    inv=np.linalg.inv(d[:,:,None]*np.eye(len(a))-rho*b[:,None,None]*h)
    return a[:,None]*np.einsum('k,kji->ji',w,abs(inv)**2)
def small():
    # Tests with unbalanced rates, a magnetic triangle, a bipartite
    # square, and a finite unitary chain before any appreciable return.
    a=np.array([.56,.86,.71,.47]); rho=.12
    h=np.array([[0,1,0,.42j],[1,0,.96,0],[0,.96,0,.7],[-.42j,0,.7,0]],complex)
    hc=h.copy();hc[2,0]=hc[0,2]=.9
    for mode in ('guide','markov'):
        p=generic(h,a,rho,mode)
        pc=generic(hc,a,rho,mode,L=360)
        for q in (p,pc):
            assert np.max(abs(q.sum(axis=0)-1))<1e-12
            assert np.max(abs(q@a-a))<1e-12
        assert np.max(abs(p*a-(p*a).T))<1e-12
        circulation=np.max(abs(pc*a-(pc*a).T))
        assert circulation>1e-6
        print(mode,'bipartite balance and triangle stationarity verified; triangle current',f'{circulation:.7g}')
    # Markov projection identity including unequal detector strengths.
    Droot=np.sqrt(a)
    S=(p*Droot[None,:])/Droot[:,None]
    N=len(a)
    L=np.kron(h,np.eye(N))-np.kron(np.eye(N),h.T)
    scales=(.5*(a[:,None]+a[None,:])).ravel()**(-.5)
    L=L*scales[None,:]*scales[:,None]
    ids=np.arange(N)*(N+1)
    pred=np.linalg.inv(np.eye(N*N)+rho*rho*L@L)[np.ix_(ids,ids)]
    assert np.max(abs(pred-S))<1e-12
    # Finite guide at four increasing lengths, read before boundary return.
    a=a[:3]; h=h[:3,:3]
    p=generic(h,a,rho,'guide')
    errs=[]
    for L in [20,40,80,160]:
        links=np.sqrt(a)
        H=np.kron(np.eye(3),np.diag(np.ones(L),1)+np.diag(np.ones(L),-1)).astype(complex)
        ids=np.arange(3)*(L+1)
        H[np.ix_(ids,ids)]=rho*h
        H[ids+1,ids]=H[ids,ids+1]=links
        U=expm(-1j*(.40*L)*H)
        q=(abs(U[:,ids].reshape(3,L+1,3))**2).sum(axis=1)
        errs.append(np.max(abs(p-q)))
    print('finite guide errors L=20,40,80,160',*[f'{e:.4g}' for e in errs])
    assert errs[-1]<.001 and errs[-1]<errs[0]/20
    # Check integral identities under randomly chosen rate triples.
    a0=a.copy()
    rng=np.random.default_rng(18)
    for _ in range(20):
        a,b,c=rng.uniform(.35,1.35,3)
        d,z,w=kernel(np.array([a,b,c]),'guide',256)
        v=1/abs(d)**2
        iab=w@(v[:,0]*v[:,1]);ibc=w@(v[:,1]*v[:,2])
        iabc=w@np.prod(v,axis=1)
        assert abs(iab-1/(a*b*(a+b-a*b)))<1e-11
        assert abs(iabc/(b*iab*ibc)-(1-b+b/(a+c-a*c)))<1e-11
        # Markov versus guide detector discrimination and short path floor.
        d,z,w=kernel(np.array([a,b,c]),'markov',256)
        v=1/abs(d)**2
        iab=(w*abs(z)**2)@(v[:,0]*v[:,1])
        ibc=(w*abs(z)**2)@(v[:,1]*v[:,2])
        iabc=(w*abs(z)**4)@np.prod(v,axis=1)
        assert abs(iab-4/(a*b*(a+b)))<1e-11
        assert abs(iabc/(b*iab*ibc)-(1+b/(a+c)))<1e-11
        assert np.min(p-a0[:,None]*(rho*abs(h))**2/2)>-1e-11
        assert p[2,0]>a0[2]*rho**4*abs(h[2,1]*h[1,0])**2/2
    print('Direct path floors and 20 unequal rate triple identities checked')

def cylinder(c):
    """Bloch reduction of a |x| x 18 x 18 two-component Pauli torus."""
    n=c.shape[1]; assert n>=6 and n%2==0
    k=2*np.pi*np.arange(18)/18
    ky,kz=np.meshgrid(k,k,indexing='ij')
    sy,sz=to_s(c)
    diag=np.eye(n)
    g=np.roll(diag,1,axis=1)
    h=np.kron((g-g.T)/(2j),X)[None,None,:,:]
    h=h+np.kron(symbol(ky[:,:,None,None],sy)*diag,Y)+np.kron(symbol(kz[:,:,None,None],sz)*diag,Z)
    assert np.max(abs(h-h.swapaxes(-1,-2).conj()))<1e-13
    return h

def observe(c,a,rho,mode,L=40):
    n=len(a)
    h=cylinder(c).reshape(18*18,2*n,2*n)
    d,b,w=kernel(a,mode,L)
    ids=np.arange(n)
    k=2*np.pi*np.arange(18)/18
    phase4=np.exp(4j*k)
    weights=np.array([np.repeat(phase4,18),np.tile(phase4,18)])/18**2
    p=np.zeros((n,n));q=np.zeros((n,n));p4=np.zeros((2,n))
    for i in range(L):
        v=np.linalg.inv(np.diag(np.repeat(d[i],2))-rho*b[i]*h)
        # P between x layers, transverse destinations summed.
        p+=w[i]*np.mean(abs(v)**2,axis=0).reshape(n,2,n,2).sum(axis=(1,3))*.5
        # Same transverse address, arbitrary x displacement.
        m=v.mean(axis=0)
        q+=w[i]*(abs(m)**2).reshape(n,2,n,2).sum(axis=(1,3))*.5
        # Same x layer, +4 displacement along y or z.
        for k0 in [0,1]:
            j=np.einsum('u,uij->ij',weights[k0],v).reshape(n,2,n,2)[ids,:,ids,:]
            p4[k0]+=w[i]*(abs(j)**2).sum(axis=(1,2))*.5
    p*=a[:,None]; q*=a[:,None];p4*=a
    assert np.max(abs(p.sum(axis=0)-1))<3e-8
    assert np.max(abs(p@a-a))<3e-8
    return q,p4


def coeff(a,mode):
    # Transverse rates are constant along each y and z circle here.
    d,b,w=kernel(a,mode,100)
    factor=a*((w*abs(b)**4)@abs(d)**(-6))/16
    return factor*((2*B)**2+(2*A)**2),factor*(-8*B*A)
def leading(q,p4,mode,eps):
    n=len(q)
    i=np.arange(n);j=(i+1)%n;k=(i+2)%n
    y=q[j,i];z=q[i,j];ratio=y/z
    if mode=='guide':
        s=ratio*ratio[j]
        R=q[k,i]/(y*y[j])
        a=np.array([brentq(lambda x:1-r*x+r/(1+v-x*v)-t,.1,min(.98,.98/v))
                    for r,v,t in zip(ratio,s,R)])
        rho=np.mean(np.sqrt(4*y*a*(a+a[j]-a*a[j])))
    else:
        # Detection strength retained in a=eps*gamma/omega, rho=eps.
        a=eps*np.sqrt(z/(y*(y+z)))
        rho=eps
    intercept,slope=coeff(a,mode)
    c=(p4/rho**4-intercept)/slope
    return np.r_[a,rho/eps,c.ravel()]

def decode(mode):
    # On the 6 x 18 x 18 example 6 detector strengths are repeated
    # across each layer, 12 phases control the two transverse axes.
    n=6
    a=np.array([.57,.79,.62,.67,.85,.7])
    c=phase(np.linspace(.006,.017,2*n).reshape(2,n))
    rho=.071
    if mode=='markov':
        a*=1.6
    q,p4=observe(c,a,rho,mode,L=74)
    q0,p40=observe(c,a,rho,mode,L=42)
    assert np.max(abs(q-q0))<5e-13
    assert np.max(abs(p4-p40))/np.max(abs(p4))<1e-10
    if mode=='guide':
        eps=np.sqrt(q[1,0])
    else:
        eps=np.sqrt(q[1,0]);a=a*(eps/rho);rho=eps
    z0=leading(q,p4,mode,eps)
    z=z0.copy()
    truth=np.r_[a,rho/eps,c.ravel()]
    hist=[]
    for r in range(15):
        hist.append(np.max(abs(z-truth)))
        if hist[-1]<3e-10:break
        z[n+1:]=np.clip(z[n+1:],phase(.0185),phase(.003))
        model=observe(z[n+1:].reshape(c.shape),z[:n],eps*z[n],mode,L=42)
        z+=z0-leading(*model,mode,eps)
    invc=z[n+1:].reshape(c.shape)
    print(mode,'6 by 18 by 18 lattice, joint errors',*[f'{v:.3g}' for v in hist])
    print('smallest measured +4 probability',f'{p4.min():.6g}',
          'max optical-factor error',f'{np.max(abs(optical(invc)-optical(c))):.5g}')
    assert hist[-1]<1e-8
    assert np.max(abs(optical(invc)-optical(c)))<1e-8


def entrance_moments():
    # Calibrate unknown entrances of a non-bipartite scalar apparatus from
    # finitely many moments of total emitted power and return probabilities.
    a=np.array([.56,.86,.71,.47]); rho=.12
    h=np.array([[.11,1,.76,.42j],[1,.02,.96,0],
                [.76,.96,-.21,.7],[-.42j,0,.7,.39]],complex)
    n=len(a); m=4*n-2
    assert rho*np.linalg.norm(h,2)+np.max(abs(1-a))<1
    L=512; k=np.pi*(np.arange(L)+.5)/L
    d,z,w=kernel(a,'guide',L)
    F=np.linalg.inv(d[:,:,None]*np.eye(n)-rho*z[:,None,None]*h)
    intensity=a[None,:,None]*abs(F)**2
    totals=intensity.sum(axis=1)
    p=np.einsum('t,tji->ji',w,intensity)
    U=np.sin(np.arange(1,m+2)[:,None]*k)/np.sin(k)
    moments=(U*w)@totals
    inferred=[]
    for i in range(n):
        c=moments[:,i]
        # Padé equation, numerator degree 2n−2 and denominator 2n.
        idx=np.arange(2*n-1,m+1)[:,None]-np.arange(1,2*n+1)
        T=np.where(idx>=0,c[idx],0)
        Q=np.r_[1.,np.linalg.solve(T,-c[2*n-1:])]
        N=np.convolve(c,Q)[:2*n-1]
        f=np.polynomial.polynomial.polyval(z,N)/np.polynomial.polynomial.polyval(z,Q)
        inferred.append(p[i,i]/(w@abs(f)**2))
    err=np.max(abs(inferred-a))
    assert err<5e-9
    print('scalar entrance strengths with magnetic triangle, moment cutoff',m,
          'largest error',f'{err:.3g}')
    # For independent verification of the pivot step only, take directional
    # intensities at z=-i exactly, after the finite moment uniqueness argument.
    Afit=np.diag(inferred);B0=rho*h
    F0=np.linalg.inv(np.diag(a)+1j*B0)
    x=abs(F0)**2
    ts=[]; rhs=[]; root=0
    for delta in [-.09,.13]:
        Bd=B0.copy();Bd[root,root]+=delta
        assert np.linalg.norm(Bd,2)+np.max(abs(1-a))<1
        y=abs(np.linalg.inv(np.diag(a)+1j*Bd))**2
        t=-1j*delta/(1+1j*delta*F0[root,root])
        ts.append([t.real,-t.imag])
        rhs.append((y-x-abs(t)**2*np.outer(x[:,root],x[root,:]))/2)
    pair=np.linalg.solve(ts,np.asarray(rhs).reshape(2,-1))
    tri=(pair[0]+1j*pair[1]).reshape(n,n)
    col=np.sqrt(x[:,root])+0j; col[root]=F0[root,root]
    row=np.diag(tri)/col/np.diag(F0).conj()
    Ffit=(tri/np.outer(col,row)).conj()
    Bfit=1j*(Afit-np.linalg.inv(Ffit))
    gauge=np.diag(np.r_[1,np.exp(-1j*np.angle(F0[1:,root]))])
    err=np.max(abs(Bfit-gauge@B0@gauge.conj().T))
    print('directional pivot test after intensity identification',f'{err:.3g}')
    assert err<1e-9

if __name__=='__main__':
    small()
    entrance_moments()
    for mode in ['guide','markov']:
        decode(mode)
    print('Unequal capture checks passed.')

