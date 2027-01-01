"""Reproduce the finite checks in chain. Run with Python 3 and NumPy."""
from math import comb, factorial
from fractions import Fraction
import numpy as np

def near(a, b, tol=2e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)

def convolutions(w, r):
    """Periodic Haar-normalized convolution on the finite check grid."""
    n = len(w)
    return np.fft.ifft((np.fft.fft(w) / n)**r).real * n

def gram_and_detector():
    # The window Gram for density 1+2s cos(theta) has a tridiagonal form.
    # Its r-copy version is the entrywise rth power.
    for n in (2, 7, 19):
        for s in (0.13, 0.45):
            for r in (1, 2, 5):
                g = (np.eye(n)+s*(np.eye(n,k=1)+np.eye(n,k=-1)))**r
                c = 1 - 2*s**r*np.cos(np.pi/(n+1))
                near(np.linalg.eigvalsh(g)[0], c)
                x = np.linalg.cholesky(g).T
                t = np.sqrt(c)*np.linalg.inv(x)
                near(t @ x, np.sqrt(c)*np.eye(n))
                near(np.linalg.norm(t, ord=2), 1.)
                # Sequential qubit effects with a margin for roundoff.
                residual = np.eye(n)
                for j, row in enumerate(t):
                    m = .99*np.outer(row, row)
                    inv = np.linalg.inv(residual)
                    f = inv.T @ m @ inv
                    near(residual.T @ f @ residual, m)
                    ev, vec = np.linalg.eigh(np.eye(n)-f)
                    assert np.min(ev) > 0
                    residual = (vec*np.sqrt(ev)) @ vec.T @ residual
                near(residual.T @ residual, np.eye(n)-.99*t.T @ t)
    print("18 Gram optima and serial instruments checked")

def two_copy_extremizers():
    n=8192
    sign=np.r_[np.ones(n//2),-np.ones(n//2)]
    for p in (.50,.51,.64,.90,.99,1.):
        w=(np.sqrt(p)+np.sqrt(1-p)*sign)**2
        near(w.mean(), 1.)
        near(np.mean(np.sqrt(w))**2, p)
        near(convolutions(w,2).min(), (2*p-1)**2)
    rng=np.random.default_rng(74517)
    for _ in range(50):
        w=rng.exponential(size=n)
        w/=w.mean()
        prob=np.sqrt(w).mean()**2
        assert convolutions(w,2).min() >= max(2*prob-1,0)**2-1e-11
    print("6 exact two-copy extremizers and 50 test densities checked")

def seam_density(p,r):
    """Real-line sum of r uniform [0,p] variables, periodized at the seam."""
    return sum((-1)**k*comb(r,k)*max(t-k*p,0)**(r-1)
               for t in range(r+1) for k in range(r+1))/(factorial(r-1)*p**r)

def threshold():
    # At or below the threshold use the seam. Above it verify that the
    # minimum is positive for a dense grid of the continuous density.
    grid=np.arange(10001)/10001
    for r in range(2,8):
        assert seam_density(Fraction(93,100*r),r) == 0
        assert seam_density(Fraction(1,r),r) == 0
        p=1.40/r
        v=np.zeros_like(grid)
        for offset in (0,1):
            for k in range(r+1):
                v+=(-1)**k*comb(r,k)*np.maximum(grid+offset-k*p,0.)**(r-1)
        v/=factorial(r-1)*p**r
        tau=(np.sqrt(p)-1/np.sqrt(r))**2/4
        b=(np.sqrt(p)+1/np.sqrt(r))**2/4
        delta=(r*b-1)/(4*r)
        assert v.min() >= tau**r*delta**(2*r-3)>0
        near(v.mean(),1.,1e-7)
    print("Arc obstruction, seam and positive superthreshold densities checked")

def aperture():
    z=np.exp(2j*np.pi*np.arange(512)/512)
    for b in (.32,.75,.99):
        v=abs(1+b*z)**2/(1+b*b)
        for R in (0,1,5,13):
            q=(1+b*b)*abs(sum((-b*z)**k for k in range(R+1)))**2
            coeff=np.fft.fft(q*v)/len(z)
            goal=np.zeros_like(coeff)
            goal[0]=1+b**(2*R+2)
            goal[R+1]=goal[-R-1]=-(-b)**(R+1)
            near(coeff, goal)
    print("12 finite-aperture detectors checked against all Fourier coefficients")

def shells():
    rng=np.random.default_rng(210433)
    d=48
    def unitary():
        return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
    a,b=unitary(),unitary()
    gates=(a,a.conj().T,b,b.conj().T)
    levels=[np.eye(d,dtype=complex)[:,:1]]
    while True:
        basis=np.hstack(levels)
        if basis.shape[1]==d:
            break
        out=np.hstack([g@levels[-1] for g in gates])
        out-=basis@(basis.conj().T@out)
        u,s,_=np.linalg.svd(out,full_matrices=False)
        fresh=u[:,s>1e-9]
        assert fresh.shape[1]>0
        levels.append(fresh)
    near(basis.conj().T@basis,np.eye(d))
    for i,front in enumerate(levels):
        for j,back in enumerate(levels):
            if abs(i-j)>1:
                for gate in gates:
                    near(front.conj().T@gate@back,0.)
    print("Word shells for two dense random unitaries checked", [x.shape[1] for x in levels])

if __name__=="__main__":
    gram_and_detector()
    two_copy_extremizers()
    threshold()
    aperture()
    shells()
