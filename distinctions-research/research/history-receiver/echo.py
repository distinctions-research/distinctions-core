"""Deterministic checks of echo. Requires NumPy, no external inputs."""
import numpy as np

sx = np.array([[0., 1.], [1., 0.]], complex)
sy = np.array([[0., -1j], [1j, 0.]], complex)
sz = np.diag([1., -1.]).astype(complex)
pauli = np.stack([sx, sy, sz])
eye = np.eye(2)


def near(x, y, tol=1e-9):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def dagger(u):
    return u.conj().swapaxes(-1, -2)


def step(q, beta):
    """The infinite-range example away from its character seam."""
    u = eye
    for angle, axis, rate in zip(np.moveaxis(q, -1, 0), pauli, [beta, 1., 1.]):
        c, s = np.cos(angle*rate), np.sin(angle*rate)
        u = u @ (c[..., None, None]*eye-1j*s[..., None, None]*axis)
    return u


def tangent(q, beta):
    y = np.cos(q[1])*eye-1j*np.sin(q[1])*sy
    z = np.cos(q[2])*eye-1j*np.sin(q[2])*sz
    h = np.stack([beta*dagger(z)@dagger(y)@sx@y@z, dagger(z)@sy@z, sz])
    b = .5*np.einsum("ajk,bkj->ab", pauli, h).real
    return h, b


def wrap_and_scaling():
    for m in (4, 6, 17, 171):
        z = np.exp(2j*np.pi/m)
        near(z**m, 1.)
        # The other eigenvalue equals one.
        loss = .5*np.mean(abs(z**np.arange(1,m+1)-1)**2)
        near(loss, 1.)
        assert loss >= 1.-2/(m*abs(z-1))-1e-13
    rng = np.random.default_rng(4123)
    q = np.array([.52, .16, -.87])
    beta = .33
    h, b = tangent(q, beta)
    near(abs(np.linalg.det(b)), beta*abs(np.cos(2*q[1])))
    p = rng.uniform(-.5, .5, (1024, 3))
    linear = np.einsum('ki,ijh->kjh', p, h)
    mag = np.linalg.norm(p@b.T, axis=1)
    target = (np.cos(mag)[:, None, None]*eye
              -1j*np.sinc(mag/np.pi)[:, None, None]*linear)
    errors = []
    for n in (8,16,32,64,128,256,512):
        v = dagger(step(q,beta)) @ step(q+p/n,beta)
        errors.append(np.max(np.linalg.norm(
            np.linalg.matrix_power(v,n)-target, axis=(-2,-1))))
    ratios = np.array(errors[:-1])/errors[1:]
    assert np.all((ratios>1.92)&(ratios<2.08))
    print("Wrapped phases and smooth echo. Max norm errors", np.round(errors,7))


def calibration():
    # For beta=1 the step has finite Fourier support. A scalar phase with
    # position-dependent derivative exercises the drift covariance, too.
    n = 24
    k = np.arange(n)*2*np.pi/n
    grids = np.stack(np.meshgrid(k,k,k,indexing="ij"),axis=-1)
    k1 = grids[...,0]
    v = np.exp(-1j*(k1+.35*np.sin(k1)))[...,None,None]*step(grids,1.)
    u = np.fft.ifftn(v, axes=(0,1,2))
    weight = np.sum(abs(u)**2,axis=(-2,-1))*.5
    m = np.fft.fftfreq(n)*n
    label = np.stack(np.meshgrid(m,m,m,indexing='ij'),axis=-1).reshape(-1,3)
    prob = weight.ravel()
    mean = prob @ label
    cov = (label-mean).T @ (prob[:,None]*(label-mean))
    near(mean, [1.,0.,0.])
    near(cov, np.diag([1+.35**2/2,1.,1.]))
    # beta nonintegral. Infinite first moment from the analytic marginal.
    j = np.arange(1, 100001)
    beta = .33
    masses = (np.sin(np.pi*beta)**2/(2*np.pi**2)
              *((j-beta)**-2+(j+beta)**-2))
    mean_abs = np.cumsum(2*j*masses)
    increments = np.diff(mean_abs[[99,999,9999,99999]])
    near(increments[-1], 2*np.sin(np.pi*beta)**2/np.pi**2*np.log(10), 1e-4)
    print("Covariance diagonal", np.diag(cov), "heavy-tail decade gains", increments)


def spherical_readout():
    # Midpoint Fibonacci sphere with paired antipodes.
    k = np.arange(16000)
    z = 2*(k+.5)/len(k)-1
    r = np.sqrt(1-z*z)
    phi = k*np.pi*(3-np.sqrt(5))
    n = np.stack([r*np.cos(phi), r*np.sin(phi), z],axis=1)
    n = np.vstack([n,-n])
    b = np.array([[2.,0.,0.,.5],[0.,3.,0.,0.],[.3,0.,1.,0.]])
    v = n@b
    L = np.linalg.pinv(b@b.T)@b
    near(v@L.T,n)
    C = n.T@n/len(n)
    near(C,np.eye(3)/3., 1e-5)
    s = np.array([.5,.2,.7])
    tet = np.array([[1.,1.,1.],[1.,-1.,-1.],[-1.,1.,-1.],[-1.,-1.,1.]])/np.sqrt(3)
    prob = (1+n@s) @ ((1+n@tet.T)/4)/len(n)
    near(3*prob@tet, C@s)
    dirs = n[::500]
    tv = np.mean(abs(n@dirs.T), axis=0)
    near(tv,np.full_like(tv,.5),1e-4)
    print("Isotropic TV range", np.min(tv),np.max(tv), "tetrahedron",prob)


def vortex():
    # Spectral quadrature on a large square. Time stays well below wraparound.
    size = 384
    dx = 1/6
    x = (np.arange(size)-size//2)*dx
    x, y = np.meshgrid(x,x,indexing="ij")
    psi = (x+1j*y)*np.exp(-x*x-y*y)
    psi /= np.linalg.norm(psi)
    f = np.fft.fft2(psi)
    k = 2*np.pi*np.fft.fftfreq(size,d=dx)
    kx,ky = np.meshgrid(k,k,indexing="ij")
    kabs = np.hypot(kx,ky)
    h = kx[...,None,None]*sx+ky[...,None,None]*sy
    history=[]
    for t in (.05,.5,2.,8.,16.):
        u = (np.cos(kabs*t)[...,None,None]*eye
             -1j*t*np.sinc(t*kabs/np.pi)[...,None,None]*h)
        K = np.fft.ifft2(f[...,None,None]*u,axes=(0,1))
        E = dagger(K)@K
        near(E.sum(axis=(0,1)),eye)
        traceless = .5*np.einsum("xyab,kba->xyk",E,pauli).real
        tv = abs(traceless).sum(axis=(0,1))
        history.append(tv)
        if t==.05:
            i=size//2
            rows=np.stack([traceless[i,i],traceless[i+6,i],traceless[i,i+6]])
            rows /= np.linalg.norm(rows,axis=1,keepdims=True)
            assert abs(np.linalg.det(rows))>.98
    assert history[-1][2] < .05 and history[-1][2] < history[1][2]/8
    near(history[-1][0],2/np.pi, .01)
    print("Rank-two vortex. Full-bin TV x, y, z over five times")
    print(np.round(history,6))


if __name__ == "__main__":
    wrap_and_scaling()
    calibration()
    spherical_readout()
    vortex()
