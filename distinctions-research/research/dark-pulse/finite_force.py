"""Compact force assay checks. Analytic bounds are proved in finite force."""
import numpy as np
from scipy.fft import dct
from scipy.integrate import quad
from fractions import Fraction as F
from math import comb, pi, exp, sqrt

def f(x):
    return (1+x)*np.exp(-x)

def B(x):
    # Symmetric compact carrier, first 24 factors. Logarithmic remainder
    # in the inverse product <= x^2/(64*2^24)^2.
    r=np.ones_like(x,dtype=float)
    for j in range(1,25):
        v=x/(64*(2**j))
        r*=(1+(4*exp(-1)/(1-exp(-1))**2)*np.sin(v/2)**2)/(1+v**2)
    return r

def constants():
    u=F(1,64)
    d=[F(1)]
    for i in range(4):d.append(d[-1]*abs(F(1,2)-i))
    a=[sum(comb(i,j)*d[j]*F(1,2)**(i-j) for j in range(i+1)) for i in range(5)]
    assert a==[1,1,1,F(5,4),F(19,8)]
    c=[1]
    for i in range(1,5):c.append(sum(comb(i,j)*c[i-j] for j in range(1,i+1)))
    assert c==[1,1,3,13,75]
    C=sum(comb(4,i)*a[4-i]*c[i]*u**i for i in range(5))
    t=F(32,11)
    assert 2+2*C*(t+t*t)<60
    print("Fourth derivative total variation upper bound",float(2+2*C*(t+t*t)))

def probes():
    # Cosine transform on [0,192] with a common symmetric time cutoff.
    M=32768; X=192
    x=np.linspace(0,X,M+1)
    t=np.arange(M+1)*pi/X
    carrier=B(x)
    assert (carrier**2>=f(x)-1e-13).all()
    ideal=np.sqrt(f(x))/carrier
    inverse=dct(ideal,type=1)/(2*M)*X/pi
    assert np.max(abs(dct(inverse,type=1)*pi/X-ideal))<1e-12
    for T in [3.,6.,12.,24.,48.]:
        A=dct(inverse*(t<=T),type=1)*pi/X
        delta=20/(pi*T**3)
        assert np.max(abs(A-ideal))<=delta
        E=A*A*carrier**2
        assert np.max(abs(E-f(x))/carrier**2)<=delta*(2+delta)
    rng=np.random.default_rng(38811)
    for _ in range(200):
        # Any spatial probability and positive spectrum work.
        k=8*rng.random(50)**2
        m=90*rng.random(60)**3
        m[0]=0
        rho=rng.random(len(m));weights=rng.random(len(k));weights/=weights.sum()
        omega=np.hypot(m[:,None],k[None,:])
        F_true=rho@f(m);kappa=weights@f(k)
        E_true=rho@f(omega)@weights;control=rho@(B(omega)**2)@weights
        assert kappa*F_true<=E_true+1.e-11<=F_true+2.e-11
        assert E_true<=control+1.e-11
        # Pointwise perturbation in the proven envelope covers all finite assays.
        perturb=delta*rng.uniform(-1,1,size=omega.shape)
        G=(np.sqrt(f(omega))+B(omega)*perturb)**2
        E_read=rho@G@weights;err=delta*(2+delta)*control
        assert E_read-err<=F_true+1.e-11
        assert F_true<=min(control,E_read+err)/kappa+1.e-11
    print("5 numerical carrier truncations and 200 force intervals passed.")

def heat():
    for m in [0,.001,.1,1,3,15]:
        for r in [.1,1.,5.]:
            # x=r²/(4τ) is the integration variable.
            num=quad(lambda x:2*sqrt(x/pi)*exp(-x-(m*r)**2/(4*x)),0,np.inf,
                     epsrel=1e-11,epsabs=2e-12,limit=250)[0]
            assert abs(num-f(m*r))<1e-8
    print("18 heat mixtures passed.")

def obstruction():
    # A finite discrete analogue, same proof as the continuous residual test.
    z=np.linspace(.0001,5,501)
    U=np.column_stack([np.ones_like(z)]+[np.exp(-t*z) for t in [.1,.4,1.5,4]])
    target=f(2*np.sqrt(z))
    Q=np.linalg.qr(U)[0];h=target-Q@(Q.T@target)
    assert np.linalg.norm(h)>.01
    signed=.95*h/np.max(abs(h));v=1+signed;w=1-signed
    assert min(v.min(),w.min())>0
    assert np.max(abs(U.T@(v-w)))<1e-8
    assert target@(v-w)>1e-4
    print("Distinct spectra, identical finite moments, force gap",target@(v-w)/len(z))

def field_norm():
    import itertools
    # Multiplication table of Z[s], s⁴=2, checked by determinant over integers.
    def norm(coeff):
        out=[[0]*4 for _ in range(4)]
        for i,v in enumerate(coeff):
            for j in range(4):out[(i+j)%4][j]=(2 if i+j>=4 else 1)*v
        def det(m):
            if len(m)==1:return m[0][0]
            return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in m[1:]])
                       for i,v in enumerate(m[0]))
        return det(out)
    for coeff in itertools.product(range(-3,4),repeat=4):
        if any(coeff):assert abs(norm(coeff))>=1
    assert all(65521%j for j in range(2,256))
    print("2400 exact algebraic norm checks and prime trial division passed.")

if __name__=='__main__':
    constants();probes();heat();obstruction();field_norm()
