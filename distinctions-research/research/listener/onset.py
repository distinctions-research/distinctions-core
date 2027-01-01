"""First usable signal from a dark contact, with a late independently supplied bit."""
import numpy as np
from scipy.linalg import expm
from scipy.special import gammaln,betainc
from scipy.stats import binom
X=np.array([[0,1],[1,0]],complex);Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1]);I=np.eye(2)
swap=np.eye(4)[[0,2,1,3]];Q=(np.eye(4)-swap)/2
A=np.kron(X,I);B=np.kron(I,Y);D=np.kron(Z-I,I)
vac=np.eye(4)[0]
def par(g=3.,j=3.,a=.4,l=1.):
    k=np.pi/(j*g*g*(l*l-a*a)**2)
    return g,j,a,l,k
def limit(g,j,a,l,k):
    return np.exp(-k*k*g*g*l**4/4)*np.sin(k*j*g*g*(l*l-a*a)**2/2)
def value(N,pars,exponent=.25):
    g,j,a,l,k=pars;t=N**(-exponent)
    out=[]
    for s in (1,-1):
        u=[]
        for r in (1,-1):
            def path(c):
                h=g*(A+r*B)+c*Q
                return expm(-1j*(l-a)*t*(h+s*j*D))@expm(-1j*a*t*h)@vac
            x,y=path(0),path(k)
            x=x/np.linalg.norm(x);y=y/np.linalg.norm(y)
            z=np.vdot(x,y)
            # perpendicular norm avoids subtracting two nearly equal large numbers
            u.append(.5*np.log1p(-np.linalg.norm(y-z*x)**2)+1j*np.angle(z))
        out.append(np.exp(N*(u[0]+u[1].conjugate())))
    # The common phase can be nonzero at finite N.
    return (out[0]-out[1])/2
def price(r):
    return ((1+r)*np.log1p(r)+(1-r)*np.log1p(-r))/2
def cutoff(x,n,l=.4,h=.6):
    z=np.clip((x-l)/(h-l),0,1)
    c=np.exp(gammaln(10)-2*gammaln(5))
    d=4*c*(z*(1-z))**3*(1-2*z)/(h-l)**2
    return np.clip(betainc(5,5,z)-(1-x*x)*d/(2*n),0,1)
def logscores(n,l=.4,h=.6):
    from scipy.special import logsumexp
    x=np.arange(n+1);mask=cutoff(2*x/n-1,n,l,h)
    good=mask>0
    return [logsumexp(binom.logpmf(x[good],n,(1+r)/2)+2*np.log(mask[good])) for r in (0,.7)]
if __name__=='__main__':
    pars=par()
    print("g,j,a,l,k",pars,"limiting contrast",limit(*pars))
    for b in [8,12,16,20,24,28,32]:
        z=value(2**b,pars)
        print("N",2**b,"half difference",z,"trace distance",abs(z))
    assert abs(z.imag-limit(*pars))<.001
    for power in (.26,.30,.33):
        print("exponent",power,"contrast",*[abs(value(2**b,pars,power).imag) for b in (12,20,28)])
    print("cutoff .40, target exponent",price(.4))
    for n in (64,256,1024,4096,16384,65536,262144,1048576):
        a,b=logscores(n)
        print(n,'tracial negative log rate',-a/n,'working score',np.exp(b))
    assert abs(-a/n-price(.4))<.002 and abs(b)<1e-7
