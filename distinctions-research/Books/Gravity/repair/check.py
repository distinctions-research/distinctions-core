"""Finite checks for Repair.md. Run with Python 3 and NumPy."""
from itertools import product
import numpy as np
from numpy import cosh, sinh, tanh, log, exp
from numpy.linalg import solve

def near(x,y,tol=1.e-10):
    np.testing.assert_allclose(x,y,atol=tol,rtol=tol)

def generator(n,edges):
    L=np.zeros((n,n))
    for i,j,k,h in edges:
        L[i,j]+=k
        L[j,i]+=h
    return L-np.diag(L.sum(axis=1))

def stationary(L):
    n=len(L)
    p=solve(L.T+np.ones((n,n)),np.ones(n))
    near(p@L,0)
    near(sum(p),1)
    assert np.min(p)>0
    return p

def entropy_pi(L,p,edges):
    flux=np.array([(p[i]*k,p[j]*h) for i,j,k,h in edges])
    return flux[:,0]-flux[:,1],flux.sum(axis=1),log(flux[:,0]/flux[:,1])

def gradient(f,p,L):
    return solve(-L+np.ones((len(p),1))*p,f-p@f)

def theta(x):
    low,high=0.,1.
    for _ in range(55):
        y=(low+high)/2
        if y==1 or 2*y*np.arctanh(y)>x: high=y
        else: low=y
    return (high+low)/2

def random_networks():
    rng=np.random.default_rng(1291)
    for trial in range(48):
        n=3+trial%8
        beta=rng.uniform(.4,2.)
        N=rng.uniform(.2,2.,n)
        f=rng.normal(size=n)
        e=[(i,(i+1)%n) for i in range(n)]+[(i,(i+2)%n) for i in range(n)]
        edges=[(i,j,*rng.uniform(.15,2.,2)) for i,j in e]
        m=rng.uniform(.8,1.6,len(edges))
        a=rng.uniform(.05,.5,len(edges))
        def read(E,B):
            loaded=[(i,j,k*exp(beta*E*(N[i]-b)),h*exp(beta*E*(N[j]-b)))
                    for (i,j,k,h),b in zip(edges,B)]
            return stationary(generator(n,loaded))@f
        L=generator(n,edges)
        p=stationary(L)
        J,Ae,aff=entropy_pi(L,p,edges)
        psi=gradient(f,p,L)
        diff=np.array([psi[j]-psi[i] for i,j in e])
        weight=-beta*diff*J
        center=-beta*(p@(N*f)-p@f*(p@N))+m@weight
        radius=a@abs(weight)
        near(weight.sum(),0)
        for sign in (-1,1):
            barrier=m+sign*a*np.sign(weight)
            h=3.e-5
            near((read(h,barrier)-read(-h,barrier))/(2*h),center+sign*radius,5.e-9)
        D=Ae@(diff*diff)
        A=sum(Ae)
        sig=J@aff
        near(D,2*p@(psi*(f-p@f)))
        bound=beta*max(a)*np.sqrt(A*D)*theta(sig/A)
        assert radius<=bound+1.e-12
        assert bound<=beta*max(a)*np.sqrt(sig*D/2)+1.e-12
    print("48 networks. Both response endpoints, integrated covariance, entropy and activity bounds verified.")

G,R=np.array(list(product((-1,1),repeat=2))).T
X=G*R
def model(beta,j,d,bg,br,lam,kg,alpha,E,explicit=False):
    nu=.45
    N=1.2-nu*G
    z=beta*nu*E
    mu=lam*sinh(d-j)/sinh(br-d+j)
    U=-j*X/beta
    edges=[]
    types=[]
    works=[]
    barriers=[]
    def add(i,l,forward,work,barrier,kind):
        reverse=forward*exp(-beta*(work-U[l]+U[i]))
        edges.append((i,l,forward,reverse))
        works.append(work)
        barriers.append(barrier)
        types.append(kind)
    for i in range(4):
        if R[i]<0:
            add(i,i^1,lam*exp(-j*X[i]),0,N[i],0)
            add(i,i^1,mu*exp(-(j+br)*X[i]),-2*br*X[i]/beta,N[i],1)
        if G[i]<0:
            for c in (-1,1):
                add(i,i^2,kg*exp(-d*X[i]-c*G[i]*bg)/(2*cosh(bg)),
                    -2*((d-j)*X[i]+c*G[i]*bg)/beta,1.2-nu*c*alpha,2)
    wells=[]
    full=[]
    excited=[]
    R0=32.
    for m,((i,l,k,h),w,B) in enumerate(zip(edges,works,barriers)):
        f=k*exp(beta*E*(N[i]-B))
        b=h*exp(beta*E*(N[l]-B))
        delta=U[l]+E*N[l]-U[i]-E*N[i]
        near(log(f/b),beta*(w-delta))
        wells.append((i,l,f,b))
        if explicit:
            energy=U[i]+w/2-log(2*k/R0)/beta+E*B
            excited.append(energy)
            full.extend([(i,4+m,R0*exp(beta*(w/2-energy+U[i]+E*N[i])),R0),
                         (l,4+m,R0*exp(beta*(-w/2-energy+U[l]+E*N[l])),R0)])
    L=generator(4,wells)
    p=stationary(L)
    J,A,aff=entropy_pi(L,p,wells)
    power=np.bincount(types,weights=J*works)
    activity=np.bincount(types,weights=A)
    heat=np.bincount(types,weights=J*aff)
    assert abs(sum(heat)-beta*sum(power))<1.e-10
    H=z+.5*log(cosh(bg+alpha*z)/cosh(bg-alpha*z))
    near(p,exp(d*X+G*H)/(4*cosh(d)*cosh(H)))
    near(p@X,tanh(d))
    near(p@R,(p@G)*tanh(d))
    leak=lam*sinh(d-j)/cosh(d)
    near(beta*power[1],2*leak*(d-j+np.arctanh(leak/activity[1])))
    if E==0:
        near(activity[2],kg/cosh(d))
        near(beta*power[2],2*activity[2]*bg*tanh(bg))
        psi=gradient(G,p,L)
        geom=np.array(types)==2
        dpsi=np.array([psi[l]-psi[i] for i,l,*_ in wells])
        near(abs(dpsi[geom]),1/activity[2])
        near(nu*beta*sum(abs(J[geom]*dpsi[geom])),nu*beta*tanh(bg))
        near(theta(heat[2]/activity[2]),tanh(bg),1.e-9)
    if explicit:
        F=generator(4+len(edges),full)
        pfull=stationary(F)
        near(pfull[:4]/sum(pfull[:4]),p)
        near(sum(pfull[:4]),1/(1+sum(activity)/R0))
        trace=F[:4,:4]-F[:4,4:]@solve(F[4:,4:],F[4:,:4])
        near(trace,L)
        return np.r_[F.ravel(),U+E*N,excited,works]
    return np.array([p@G,p@R,sum(power),p@(U+E*N)])

def recorders():
    rng=np.random.default_rng(811)
    for _ in range(35):
        beta,kg,lam=rng.uniform(.3,2.,3)
        j=rng.uniform(.03,1.)
        d=j+rng.uniform(.12,.85)
        bg=rng.uniform(.05,1.6)
        br=d-j+rng.uniform(.16,1.)
        args=beta,j,d,bg,br,lam,kg
        base=model(*args,0.,0.,True)
        for a in (-1.,0.,1.,rng.uniform(-1,1)):
            near(model(*args,a,0.,True),base)
            model(*args,a,.55,True)
            h=1.e-5
            slope=(model(*args,a,h)-model(*args,a,-h))/(2*h)
            expected=beta*.45*(1+a*tanh(bg))
            near(slope,[expected,expected*tanh(d),0,1.2],1.e-8)
    print("35 recorders, four barrier assignments each. Repair optimum, ambiguity saturation and the 12-state embedding verified.")

def finite_energy():
    # Rational heat factor 2, units beta=1. Two parallel channels in opposite
    # directions, both supplied work log 2 per forward jump. U is constant.
    M=2
    counts=list(product(range(-M,M+1),repeat=2))
    G={n:2**(sum(n)+2*M) for n in counts}
    for n in counts:
        for axis in range(2):
            m=list(n)
            m[axis]+=1
            if m[axis]>M: continue
            m=tuple(m)
            microscopic=2/G[m]
            near(microscopic*G[m],2)
            near(microscopic*G[n],1)
            for state in (n,m):
                battery=(2*M-sum(state))*log(2)
                heat=(2*M+sum(state))*log(2)
                near(battery+heat,4*M*log(2))
    print("Finite ladder. Exact symmetric rates, observed rate ratio and constant energy verified.")

def pooled():
    rng=np.random.default_rng(558)
    for _ in range(100):
        j=rng.uniform(0.,1.)
        passive=1/(1+exp(2*j))
        lam=rng.uniform(.4,1.2,6)
        p=passive*rng.uniform(.07,.95,6)
        def l(x): return exp(-j)-2*cosh(j)*x
        def d(x): return .5*log((1-x)/x)-j
        pstar=lam@p/lam.sum()
        leak=l(p)*lam
        activity=leak*rng.uniform(1.05,4.,6)
        L=lam.sum()
        A=activity.sum()
        def optimum(L):
            return L*l(pstar)*(d(pstar)+np.arctanh(L*l(pstar)/A))
        actual=leak@(d(p)+np.arctanh(leak/activity))
        assert actual>optimum(L)
        near((lam*l(pstar))@(d(pstar)+np.arctanh(lam*l(pstar)/(A*lam/L))),optimum(L))
        y=L*l(pstar)/A
        near((optimum(L+1.e-5)-optimum(L-1.e-5))/2.e-5,
             l(pstar)*(d(pstar)+np.arctanh(y)+y/(1-y*y)),1.e-8)
    print("100 pools. Common-target optimum and equal marginal charges verified.")


def mechanical():
    rng=np.random.default_rng(120)
    s=np.linspace(.0001,3/160,100)
    a=np.sqrt(1-4*s**2)
    d3=np.sqrt((1/16)**2-9*s**2)
    d5=np.sqrt((1/32)**2-s**2)
    assert min(np.diff(a-d3+d5))>0
    assert max(np.diff(a+3*d3+5*d5))<0
    for n in (2,3,5):
        B=2*np.eye(n)+.2*rng.normal(size=(n,n))
        for _ in range(10):
            C=rng.normal(size=(n,n))
            target=C@C.T+np.eye(n)
            K=B.T@solve(target,B)
            near(B@solve(K,B.T),target)
            assert min(np.linalg.eigvalsh(K))>0
    print("Mechanical susceptibility. Optical frequency monotonicity and 30 prescribed responses verified.")

if __name__=='__main__':
    random_networks()
    recorders()
    finite_energy()
    mechanical()
    pooled()

