"""Numerical checks for dimensional stability of reference readings."""
from collections import defaultdict
from itertools import product
from math import comb, sqrt
import numpy as np

def signs():
    edges = {(0,1):1.,(1,2):.5,(2,3):.8,(3,0):1.25,(0,2):.25}
    rng = np.random.default_rng(4753)
    conf = np.array(list(product([-1,1],repeat=4)))
    for _ in range(15):
        f = rng.normal(size=4)
        def h(z):
            return sum(j*(1-z[a]*z[b]) for (a,b),j in edges.items())
        def correction(z):
            return -sum(j*(f[a]+f[b])*z[a]*z[b]/2 for (a,b),j in edges.items())
        costs=[]
        for z in conf:
            r=[]
            for i in range(4):
                flip=z.copy()
                flip[i]*=-1
                r.append(f[i]*(h(flip)-h(z))-(correction(flip)-correction(z)))
                for j in range(i+1,4):
                    q=z.copy()
                    q[j]*=-1
                    p=flip.copy()
                    p[j]*=-1
                    np.testing.assert_allclose(abs(h(p)-h(q)-h(flip)+h(z)),4*edges.get((i,j),edges.get((j,i),0)),atol=1e-11)
            assert abs(sum(r))<2e-12
            costs.append(np.square(r)/2)
        expected=[.5*sum(j**2*(f[a]-f[b])**2 for (a,b),j in edges.items() if i in (a,b)) for i in range(4)]
        np.testing.assert_allclose(np.mean(costs,axis=0),expected,atol=1e-11)
    print("15 sign fields tested on all 16 configurations.")

def neighbors(x,mode):
    i,j,k=x
    yield i+1,j,k
    yield i-1,j,k
    if mode=='Heisenberg':
        yield i,j+1,k+i
        yield i,j-1,k-i
    else:
        yield i,j+1,k
        yield i,j-1,k
        if mode=='thin':
            yield i,j,(k-1)%7
            yield i,j,(k+1)%7
        else:
            yield i,j,k-1
            yield i,j,k+1

def reachable():
    counts={}
    for mode in ['cubic','thin','Heisenberg']:
        ball={(0,0,0)}
        shell=set(ball)
        counts[mode]=[]
        for r in range(1,31):
            shell={v for u in shell for v in neighbors(u,mode)}-ball
            ball|=shell
            assert all(abs(x)+abs(y)<=r and abs(z)<=r*r+7 for x,y,z in ball)
            if mode=='cubic':
                assert len(ball)==sum(2**k*comb(3,k)*comb(r,k) for k in range(4))
            addr={p if mode=='cubic' else p[:2] for p in ball}
            if mode!='cubic': assert len(addr)==2*r*(r+1)+1
            if mode=='thin': assert len(ball)<=7*len(addr)
            if mode=='Heisenberg' and r==4: assert (0,0,1) in ball
            counts[mode].append(len(ball)/len(addr))
        print("Mean endpoints per address",mode,"r=10,20,30",np.round(counts[mode][9::10],5))
    assert counts['Heisenberg'][29]>2*counts['Heisenberg'][9]
    assert 6<counts['thin'][29]<7

def axis_and_cube():
    # On a coordinate axis, nonnegative step sizes have adjacent squared sum <=2/c.
    # Slice-constant settings attain the resulting path optimum on the whole network.
    for c in [.4,1,1.8]:
        for r in range(1,14):
            if r%2==0:
                step=np.full(r,1/sqrt(c))
            else:
                k=r//2
                step=np.array([k+1-i%2 for i in range(r)],float)
                step*=sqrt(2/(c*((k+1)**2+k*k)))
                if k:
                    pair=np.zeros((k,k+1))
                    for j in range(k):
                        pair[j,j]=(k-j)/(k*(k+1))
                        pair[j,j+1]=(j+1)/(k*(k+1))
                    np.testing.assert_allclose(pair.sum(axis=0),1/(k+1))
                    np.testing.assert_allclose(pair.sum(axis=1),1/k)
            budget=c*(np.r_[0,step]**2+np.r_[step,0]**2)/2
            assert budget.max()<=1+1e-12
            np.testing.assert_allclose(step.sum(),sqrt((r*r+(r%2))/c),atol=1e-10)
    # Smooth admissible periodic fields with an affine trend, in three dimensions.
    rng=np.random.default_rng(249)
    c=np.array([.45,1.2,2.25])
    axes=tuple(range(3))
    def bills(y,t):
        return .5*sum(c[i]*((np.roll(y,-1,i)-y+t[i])**2+(np.roll(y,1,i)-y-t[i])**2) for i in axes)
    for k in range(6):
        y=rng.normal(size=(14,)*3)
        t=rng.normal(size=3)
        fac=np.sqrt(bills(y,t).max())
        y/=fac
        t/=fac
        assert np.sqrt(c@t**2)<=1
        for h in (1,3,7):
            z=y.copy()
            for i in axes:z=sum(np.roll(z,-j,i) for j in range(h))/h
            assert bills(z,t).max()<=1+1e-10
            L=np.sqrt(2/c.min())
            norm=np.sqrt(sum(c[i]*(np.roll(z,-1,i)-z+t[i])**2 for i in axes))
            assert norm.max()<=1+L*sqrt(2*c.sum())/h+1e-11
    print("Finite axial disparities and 18 smoothing tests passed.")

def torus(w,L):
    d=len(w)
    V=L**d
    pts=list(product(range(L),repeat=d))
    idx={p:i for i,p in enumerate(pts)}
    B=np.zeros((V*d,V))
    weights=np.tile(w,V)
    for i,p in enumerate(pts):
        for j in range(d):
            q=list(p)
            q[j]=(q[j]+1)%L
            B[d*i+j,i]=-1
            B[d*i+j,idx[tuple(q)]]=1
    D=B.T@(weights[:,None]*B)
    K=np.linalg.pinv(D,hermitian=True)
    b=np.zeros(V);b[0]=-1;b[-1]=1
    a=weights*(B@K@b)
    np.testing.assert_allclose(B.T@a,b,atol=1e-11)
    np.testing.assert_allclose(np.sum(a**2/weights),b@K@b,atol=1e-11)
    R=K.diagonal()[:,None]+K.diagonal()[None,:]-2*K
    k=np.array(pts[1:])
    val=2*((1-np.cos(2*np.pi*k/L))@w)
    expected=(2/V)*sum(1/val)
    np.testing.assert_allclose(R.mean(),expected,atol=1e-11)
    # Broad Gaussian-prior lower bound approaches the attained minimum.
    eigen,vec=np.linalg.eigh(D)
    b2=(vec[:,1:].T@b)**2
    risks=[sum(b2/(eigen[1:]+1/(m*m))) for m in (.1,1,100,1e6)]
    assert all(x<y for x,y in zip(risks,risks[1:]))
    np.testing.assert_allclose(risks[-1],b@K@b,atol=1e-8)
    return expected

def calibrate():
    for L in (3,4,5):
        equal=torus([1,1,1],L)
        unequal=torus([1.45,.35,1.2],L)
        assert equal<unequal
        print("Mean torus pair risk, equal/unequal, side",L,round(equal,7),round(unequal,7))

def adjust(x,i):
    y=list(x);y[i]+=1
    return tuple(y)
def spread(d,m):
    zero=(0,)*d
    field=defaultdict(float)
    layer={zero:1}
    rest=defaultdict(float)
    for j in range(2*m+1):
        assert len(layer)==comb(j+d-1,d-1)
        assert abs(max(layer.values())-1/len(layer))<1e-12
        nxt=defaultdict(float)
        if j>=m:
            for x,v in layer.items():rest[x]+=v/(m+1)
        active=min(1,(2*m-j)/(m+1))
        for x,v in layer.items():
            for i in range(d):
                out=v*(x[i]+1)/(j+d)
                nxt[adjust(x,i)]+=out
                field[(x,i)]+=active*out
        layer=nxt
    assert abs(sum(rest.values())-1)<1e-10
    e=sum(v*v for v in field.values())
    assert e<=sum(1/comb(j+d-1,d-1) for j in range(2*m))+1e-10
    F=defaultdict(float)
    shift=lambda x:(x[0]+m,)+x[1:]
    for (x,i),v in field.items():
        F[(x,i)]+=v
        F[(shift(x),i)]-=v
    for x,v in rest.items():
        for j in range(m):F[((x[0]+j,)+x[1:],0)]+=v
    div=defaultdict(float)
    for (x,i),v in F.items():
        div[x]+=v
        div[adjust(x,i)]-=v
    div[zero]-=1
    div[shift(zero)]+=1
    assert max(map(abs,div.values()))<1e-10
    return sum(v*v for v in F.values())
def flows():
    for d in (1,2,3,4):
        E=[spread(d,m) for m in (2,4,8)]
        print("Finite unit flow energy in dimension",d,"at radii 2,4,8",np.round(E,6))
        if d==1:np.testing.assert_allclose(E,[2,4,8],atol=1e-10)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    signs()
    reachable()
    axis_and_cube()
    calibrate()
    flows()
    print("Reference dimension checks passed.")
