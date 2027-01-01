"""Finite checks, no external data."""
import numpy as np
from numpy.linalg import norm,lstsq,eigh
from scipy.linalg import expm
from functools import reduce
from itertools import product
P=dict(zip('IXYZ',[np.eye(2),np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]))
def mat(s):return reduce(np.kron,[P[x] for x in s]).astype(complex)
def comm(a,b):return a@b-b@a
def ad(a,b):return 1j*comm(a,b)
def pack(h,ports):
    words=[''.join(w) for w in product("IXYZ",repeat=int(round(np.log2(len(h)))))]
    B=np.array([mat(s) for s in words])
    coords=lambda x:(x.reshape(-1,len(words))@B.reshape(len(B),-1).conj().T/len(h)).real
    A=coords(ad(h,B)).T
    q=np.array([[s[i]!='I' for s in words] for i in ports],float)
    A[np.abs(A)<1e-13]=0
    assert norm(A+A.T)<1e-10
    return coords(h)[0],A,q
def rate(data,r,u):
    h,A,q=data
    r,u=np.asarray(r),np.asarray(u)
    R=r@q
    b=(r*u@q)*h
    k=lstsq(np.diag(R)-A,b,rcond=1e-12)[0]
    assert norm(R*k-A@k-b)<2.e-9
    return 2*np.sum(r[:,None]*q*(u[:,None]*h-k)**2)
def spectrum(data,r,u):
    h,A,q=data
    R=r@q
    J=np.flatnonzero(R)
    O=np.flatnonzero(R==0)
    k=np.divide((r*u@q)*h,R,out=np.zeros_like(h),where=R>0)
    base=np.sum(r[:,None]*q*(u[:,None]*h-k)**2)
    B=A[np.ix_(O,J)]
    C=A[np.ix_(O,O)]
    L=np.linalg.pinv(C,rcond=1e-10)
    D=(np.eye(len(C))-C@L)@B
    _,s,v=np.linalg.svd(D,full_matrices=True)
    m=v[np.count_nonzero(s>1e-9):].T
    assert norm(D@k[J])<1e-8
    d,e=eigh(m.T@(R[J,None]*m))
    W=m@e/np.sqrt(d)[None,:]
    G=W.T@(A[np.ix_(J,J)]+B.T@L@B)@W
    assert norm(G+G.T)<1.e-8
    f,z=eigh(1j*G)
    mass=abs(z.conj().T@W.T@(R[J]*k[J]))**2
    return lambda x:2*x*(base+np.sum(mass*f*f/(x*x+f*f)))
def first(h,a,b):
    for j in range(11):
        if norm(comm(a,b))>1e-8:return j
        b=ad(h,b)
    return None
def trials():
    rng=np.random.default_rng(123)
    worst=0
    for ports in [[0,2],[0,1,2]]:
        for _ in range(12):
            h=sum(c*mat(''.join(rng.choice(list("IXYZ"),3))) for c in rng.normal(size=18))
            r=rng.random(len(ports))+.2
            u=rng.normal(size=len(ports))
            data=pack(h,ports)
            exact=spectrum(data,r,u)
            assert abs(rate(data,r,np.ones(len(ports))))<1e-12
            for l in [.03,.15,1,9,40]:
                D=rate(data,l*r,u)
                worst=max(worst,abs(D-exact(l))/max(1,D))
    assert worst<1.e-8
    print('24 frequency sweeps, scaled disagreement',f'{worst:.3g}')
    for h,j in [(mat('ZIZ'),1),(mat('ZXI')+mat('IYZ'),2),(mat('ZXI')+mat('IXZ')+mat('IZI'),3),(mat('ZXI')+mat('IXZ'),None)]:
        data=pack(h,[0,2])
        assert first(h,mat('XII'),mat('IIX'))==j
        vals=[]
        for l in [.1,1,10,100]:
            D=rate(data,[l,l],[1,0])
            vals.append(float(round(D,7)))
            if j!=3:assert abs(D-({1:l,2:4*l/(l*l+4),None:0}[j]))<1.e-9
        print('first order',j,'rates',vals)
    h=mat('ZZI')+mat('IZZ')
    assert first(h,mat('XII'),mat('IIX')) is None
    assert norm(comm(mat('XII'),ad(h,ad(mat('ZXI')+mat('IXZ'),mat('IIX')))))>1.
    print('Commuting chain, pulses reveal mixed order two')
    h=.7*mat("ZI")+.22*mat("ZZ")+mat("IX")
    U=np.eye(4,dtype=complex); w=0
    seq=[(expm(1j*mat("XI")*.4),1),(mat("IZ"),0),(mat("XI"),1)]
    def run(theta):
        U=np.eye(4,dtype=complex)
        for g,u in seq:
            r=expm(1j*theta*u*h)
            U=r@g@r.conj().T@expm(-.7j*h)@U
        return U
    for g,u in seq:
        U=expm(-.7j*h)@U
        w+=u*U.conj().T@(g.conj().T@h@g-h)@U
        U=g@U
    eps=1e-4
    value=(2-np.trace(U.conj().T@(run(eps)+run(-eps))).real/4)/eps**2
    assert abs(value-norm(w)**2/4)<1.e-6
    print('Energy-twist curvature and mean square',round(value,7),round(norm(w)**2/4,7))
    count=100000
    for T in [1,10,100]:
        N=rng.poisson(2*T,count)
        bills=2*(rng.binomial(N//2,.5)-rng.binomial((N+1)//2,.5))
        # Each event flips a sign. Total flip intensity 2, P(odd)=(1-exp(-4T))/2
        theory=2*T+.5*(1-np.exp(-4*T))
        assert abs(np.mean(bills**2)/theory-1)<.025
        print('Sign flips',T,'simulated and exact',round(np.mean(bills**2),4),round(theory,4))
    t=.2; a=t-.02; d=.48+t/3
    qp,qm=[.5*np.sin(d-s*a)**2 for s in (1,-1)]
    for n in [4,64,4096]:
        e=np.array([[n*q*prob for prob in (0,1/n)] for q in (qp,qm)])
        assert abs(e[1,1]-e[0,1]-e[1,0]+e[0,0]-(qm-qp))<1e-14
    print('Listener q+, q-, difference at .2',qp,qm,qm-qp)
if __name__=="__main__":trials()
