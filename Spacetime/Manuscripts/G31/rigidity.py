"""Two recoiling receipts. Requires Python 3, NumPy and SciPy. No simulations of formation."""
from math import sqrt, exp, sinh, cosh, tanh, asinh, hypot, log
from scipy.optimize import brentq, root
import numpy as np

def momentum(m, a, lam=0.0):
    # x sinh(a)+lambda tanh(a) from section 3, m=x+allowed species offset.
    return m*sinh(a)+lam*tanh(a)

def energy(m, p, lam=0.0):
    if not lam:
        return hypot(m,p)
    z=abs(p)
    if z==0:
        return m
    a=brentq(lambda t:momentum(m,t,lam)-z,0.,asinh(z/m)+.01,xtol=2e-15)
    return m*cosh(a)+lam*tanh(a)**2/2

def solve(M,N,delta,a,b,lam=0.,kappa=0.,cubic=0.):
    # M and N are starting shifted masses. Internal transitions cancel their offsets.
    assert M>delta>0 and N>0 and min(lam,kappa,cubic)>=0
    p,q=momentum(M,a,lam),momentum(N,b)
    Em,En=energy(M,p,lam),energy(N,q)
    def wave(l):
        return l*(1+l*(kappa+cubic*l))
    ans=[]
    for j in (1,-1):
        eq1=lambda l:energy(M-delta,p-j*l,lam)+wave(l)-Em
        hi=delta
        while eq1(hi)<0:
            hi*=2.
        l=brentq(eq1,0.,hi,xtol=2e-15)
        eq2=lambda eta:energy(N+eta,q+j*l)-wave(l)-En
        hi=delta
        while eq2(hi)<0:
            hi*=2.
        eta=brentq(eq2,0.,hi,xtol=2e-15)
        assert max(abs(eq1(l)),abs(eq2(eta)))<5e-13
        ans.append(eta)
    return np.array(ans)

def decode(M,N,eta):
    A=eta*(1+eta/(2*N))
    D=np.sqrt(np.prod(A))
    return 2*D/(1+sqrt(1-2*D/M))

def det(M,N,d,a,b,**options):
    # Normalized determinant for U and W in section 3.
    def pair(x,y):
        r,s=np.log(solve(M,N,d,x,y,**options))
        return np.array([(r+s)/2,(r-s)/2])
    h=.0001
    return np.linalg.det(np.array([(pair(a+h,b)-pair(a-h,b))/(2*h),
                                   (pair(a,b+h)-pair(a,b-h))/(2*h)]))

def verify_correct():
    maxerr=0.
    crude=0.
    count=0
    for M,N in ((3.,1.9),(3.6,1.6)):
        for a in (-1.1,-.5,0.,.8,1.2):
            for b in (-.8,-.2,0.,.3,1.):
                for d in (.002,.12,.5,1.2):
                    r=solve(M,N,d,a,b)
                    mx=decode(M,N,r)
                    A=r*(1+r/(2*N))
                    for j,z in zip((1,-1),A):
                        assert abs(z-d*(1-d/(2*M))*exp(j*(a-b)))<3e-13
                    maxerr=max(maxerr,abs(d-mx))
                    crude=max(crude,abs(sqrt(np.prod(r))-d))
                    count+=1
    assert maxerr<2e-12 and crude>.05
    print("Exact-law inputs, max decoding error, max raw geometric mean error:",count,maxerr,crude)

def ambiguity():
    M,N=3.,1.9
    d,a,b=.42,.65,-.18
    for options in ({"lam":.9},{"kappa":.18},{"cubic":.4}):
        t=solve(M,N,d,a,b,**options)
        J=det(M,N,d,a,b,**options)
        assert abs(J)>1e-5
        a2=1.15
        f=lambda x:solve(M,N,x[0],a2,x[1],**options)-t
        result=root(f,[d,b+a2-a],tol=1e-11)
        assert result.success and max(abs(f(result.x)))<1e-12
        d2,b2=result.x
        assert abs(d2-d)>1e-4
        print(options,"det(U,W)",J)
        print("  Equal receipts %.11f %.11f"%tuple(t))
        print("  (delta,alpha,beta) = (%.11f,%.4f,%.11f) or (%.11f,%.4f,%.11f)"%(d,a,b,d2,a2,b2))
        print("  Incompatible threshold",.5*(d+d2))

def det_expansion():
    M,N=3.,1.9
    d=.0005
    a,b=.65,-.18
    lam=.9
    bp=1.5*lam*tanh(a)/(cosh(a)**3*(M+lam/cosh(a)**3)**2)
    kapp=.18
    signal=kapp*(2*sinh(2*a)*cosh(a)+cosh(2*a)*sinh(a)
                    -2*sinh(a+b)*cosh(b)-cosh(a+b)*sinh(b))
    for options,tar in [({"lam":lam},bp),({"kappa":kapp},signal),({"cubic":.4},0.)]:
        val=2*det(M,N,d/2,a,b,**options)/(d/2)-det(M,N,d,a,b,**options)/d
        print("Small-gap determinant divided by gap",options,"numeric",val,"analytic",tar)
        assert abs(val-tar)<.00025

def split():
    M=3.;delta=.42
    data=[]
    for z in (0.,.35):
        mf=M-delta+z
        prod=[]
        for a in (0.,.2,.55,1.):
            p=M*sinh(a)
            S=M*cosh(a)+z
            ls=[]
            for j in (1,-1):
                l=brentq(lambda k:hypot(mf,p-j*k)+k-S,0.,S,xtol=1e-14)
                ls.append(l)
            prod.append(ls[0]*ls[1])
            Z=M*M+2*M*z*cosh(a)+z*z
            assert abs(prod[-1]-(Z-mf*mf)**2/(4*Z))<1e-13
        print("Threshold offset",z,"products",prod)
        data.append(max(prod)-min(prod))
    assert data[0]<1e-12 and data[1]>.01


def directed():
    a,b=1.3,.7
    x,y=3.,1.9
    rp,rm=(a+b)/a,(a+b)/b
    def state(m,t):
        U,V=m*exp(t/a),m*exp(-t/b)
        return (a*U+b*V)/(a+b),(U-V)/(a+b)
    def mass(E,p):
        return ((E+b*p)**a*(E-a*p)**b)**(1/(a+b))
    worst=0.
    for t in (-.6,.2,.45):
        for u in (-.8,0.,.35):
            E,p=state(x,t)
            F,q=state(y,u)
            for delta in (.04,.3,.8):
                fracp=1-(1-delta/x)**rp
                fracm=1-(1-delta/x)**rm
                kp=(E+b*p)*fracp/(a+b)
                km=(E-a*p)*fracm/(a+b)
                assert abs(mass(E-a*kp,p-kp)-x+delta)<1e-13
                assert abs(mass(E-b*km,p+km)-x+delta)<1e-13
                ep=mass(F+a*kp,q+kp)-y
                em=mass(F+b*km,q-km)-y
                test=((1+ep/y)**rp-1)**a*((1+em/y)**rm-1)**b
                target=(x/y)**(a+b)*fracp**a*fracm**b
                worst=max(worst,abs(test/target-1))
    print("Asymmetric recovery identity, largest relative residual",worst)
    assert worst<2e-12

if __name__=="__main__":
    verify_correct()
    ambiguity()
    det_expansion()
    split()
    directed()
    print("All two-receipt checks passed.")
