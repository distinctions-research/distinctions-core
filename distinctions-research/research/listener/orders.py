"""Finite checks for the hierarchy. Base-2,3,4,... internal contact order."""
import numpy as np
from onset import A,B,D,Q,vac,X,par,value
from scipy.linalg import expm
def exact(m,N,g,j,a,l,k):
    size=2**(m-1);gate=np.diag([0.]*(size-1)+[1.]);eye=np.eye(size)
    n=N**(1/(2*m+2));aux=np.zeros((size,size))
    for i in range(m-1):
        aux+=np.kron(np.eye(2**i),np.kron(X,np.eye(size//2**(i+1)))).real
    drive=np.kron(D,gate);port=np.kron(Q,gate)
    out=[]
    for s in [1,-1]:
        factors=[]
        for r in [1,-1]:
            free=g*(np.kron(A+r*B,eye)+np.kron(np.eye(4),aux))
            def evolution(c):
                h=free+c*port
                return expm(-1j*(l-a)/n*(h+s*j*drive))@expm(-1j*a*h/n)[:,0]
            x,y=evolution(0),evolution(k)
            x/=np.linalg.norm(x);y/=np.linalg.norm(y)
            # Difference vector for stability at tiny phase
            d=y-x
            f=np.vdot(x,d)
            factors.append(0.5*np.log1p(-np.linalg.norm(d-f*x)**2)+1j*np.angle(1+f))
        out.append(np.exp(N*(factors[0]+np.conj(factors[1]))))
    return .5*abs(out[0]-out[1])
def predicted(m,g,j,a,l,k):
    scale=g**(2*m)/(m+1)**2
    return np.exp(-k**2*scale*l**(2*m+2))*abs(np.sin(2*k*j*scale*(l**(m+1)-a**(m+1))**2))
if __name__=="__main__":
    for m in range(1,5):
        g,j,a,l=1.,5.,.4,1.
        k=np.pi*(m+1)**2/(4*j*(1-a**(m+1))**2)
        pars=(g,j,a,l,k)
        z=predicted(m,*pars)
        print("order",m,"limit",z)
        for b in (16,24,32,40):
            u=exact(m,2**b,*pars)
            if m==1 and b<=24:assert abs(u-abs(value(2**b,pars)))<1e-7
            print("log2 slots",b,"finite",u)
        assert abs(u-z)<.008
    print("One occupied mark with positive one-slot exchange")
    for N in (32,128,512,2048):
        n=N-1
        H=np.array([[0.,1.,0.],[1.,n,np.sqrt(n)],[0.,np.sqrt(n),1.]])
        p=abs(expm(-1j*H*np.pi*np.sqrt(N)/2)[2,0])**2
        print("N",N,"W population",p)
        assert N*(1-p)<3
