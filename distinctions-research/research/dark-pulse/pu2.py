"""Exact checks for 'Can the shared record stay round?' Uses Python 3 only."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

axes = range(3)
cyclic = [(0,1,2), (1,2,0), (2,0,1)]

def sqrt_exact(x):
    ans=F(isqrt(x.numerator),isqrt(x.denominator))
    assert ans*ans==x
    return ans

def ricci(length):
    # Sum the pair sectional curvatures obtained directly from the connection.
    A=[a*a for a in length]
    vol=length[0]*length[1]*length[2]
    u=[(A[j]+A[k]-A[i])/vol for i,j,k in cyclic]
    r=[0,0,0]
    for i,j,k in cyclic:
        sect=2*A[k]*u[k]/vol-u[i]*u[j]
        r[i]+=sect
        r[j]+=sect
    assert r==[2*u[j]*u[k] for i,j,k in cyclic]
    return A,r

def static_test():
    counts=[0]*3
    for length in product(map(F,range(1,9)),repeat=3):
        A,r=ricci(length)
        for i,j,k in cyclic:
            assert r[i]-r[j]==4*(A[i]-A[j])*(A[i]+A[j]-A[k])/(A[i]*A[j]*A[k])
        if 0 in r:
            counts[1]+=1
            i=r.index(max(r))
            assert r.count(0)==2 and A[i]==sum(A)/2==8/r[i]
        else:
            u=[sqrt_exact(r[j]*r[k]/(2*r[i])) for i,j,k in cyclic]
            if min(r)<0:
                counts[2]+=1
                assert sum(x<0 for x in r)==2 and max(r)>-min(r)
                i=r.index(max(r))
                u[i]=-u[i]
            else:
                counts[0]+=1
            assert A==[4/((u[i]+u[j])*(u[i]+u[k])) for i,j,k in cyclic]
    assert all(counts)
    print("Static tests, positive / singular / mixed",counts)

def shape_test():
    # Unit volume. z_i = exp(2 y_i).
    for a,b in product([F(1,5), F(2,3), F(1), F(2), F(3)],repeat=2):
        z,r=ricci([a,b,1/(a*b)])
        U=3+sum(t*t-2/t for t in z)
        assert U>=0 and (U==0)==(a==b==1)
        assert 3-U==sum(r)/2
        grad=[4*t*t+4/t for t in z]
        assert [t-sum(grad)/3 for t in grad]==[t-sum(r)/3 for t in r]
    for a,b in product(range(31),repeat=2):
        t=F(a,30)
        m2=F(b,30)
        assert m2*abs(-2+3*t)<=2-t
    print("Potential, trace-free gradient and Hessian bounds passed")

# A positive quadrature for angular moments through degree four of even
# functions. Directions given by squared components. 2/5 on axes, 3/5 on
# body diagonals with all signs averaged. Verify the moments directly.
angles=[(F(2,15),[int(i==j) for i in axes]) for j in axes]
angles.append((F(3,5),[F(1,3)]*3))
assert sum(w for w,n in angles)==1
for i,j in product(axes,repeat=2):
    assert sum(w*n[i]*n[j] for w,n in angles)==F(3 if i==j else 1,15)

def spectrum(shells):
    # Inputs = (energy density, speed squared). Units alpha=1.
    K=sum(weight*(1+z/3) for weight,z in shells)/2
    # Density times normalized energy along the isotropic trajectory.
    # sqrt(1-z+z exp(-2x)) has derivatives -z and 2z-z*z at zero.
    rho_xx=sum(w*(9+6*z+(2*z-z*z)) for w,z in shells)
    lam2=rho_xx/6-2*K
    for y in ([1,-1,0],[1,1,-2],[4,-5,1]):
        yy=sum(t*t for t in y)
        rho_yy=0
        for w,z in shells:
            for prob,n in angles:
                a=sum(n[i]*y[i] for i in axes)
                b=sum(n[i]*y[i]*y[i] for i in axes)
                rho_yy+=w*prob*(2*z*b-z*z*a*a)
        # Directional derivative twice of U.
        U_yy=sum((16-8)*t*t for t in y)
        omega2=(K*U_yy+rho_yy)/yy
        assert 5*omega2-4*lam2==36*K
        assert K<=lam2<=2*K
    print("lambda^2/K =",lam2/K,"omega^2/K =",omega2/K)
    return lam2/K,omega2/K

if __name__=="__main__":
    static_test()
    shape_test()
    assert spectrum([(F(4),F(0))])==(1,8)
    assert spectrum([(F(3),F(1))])==(2,F(44,5))
    spectrum([(F(3),F(0)),(F(2),F(1,3)),(F(5),F(7,9)),(F(4),F(1))])
