"""Checks for frequency. Only NumPy is required. No generated files."""
import numpy as np

I = np.eye(2, dtype=complex)
S = np.asarray([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
TAU = 2*np.pi
AX = (0, 1, 2)


def dagger(a):
    return np.swapaxes(a.conj(), -1, -2)


def sigma(v):
    return np.einsum("...a,aij->...ij", v, S)


def rotation(v):
    """exp(-i v.sigma), smoothly extended through v=0."""
    a = np.linalg.norm(v, axis=-1)[..., None, None]
    return np.cos(a)*I - 1j*np.sinc(a/np.pi)*sigma(v)


def hs(a):
    return np.linalg.norm(a, axis=(-1, -2))/np.sqrt(2)


def smooth_transfer():
    """Trigonometric-polynomial U, exact spectral derivatives up to roundoff."""
    n = 12
    x = np.moveaxis(np.asarray(np.meshgrid(
        *([np.fft.fftfreq(n)*n]*3), indexing="ij")), 0, -1)
    k = (TAU/n)*np.moveaxis(np.indices((n, n, n)), 0, -1)
    drift = np.array([1., -2., 1.])
    u = np.exp(-1j*(k @ drift))[..., None, None]*I
    for j in range(3):
        u = u @ rotation(k*np.eye(3)[j])
    assert np.max(hs(dagger(u) @ u-I)) < 2e-14

    def derivative(a, j):
        xj = x[..., j].reshape(x.shape[:3] + (1,)*(a.ndim-3))
        return np.fft.fftn((-1j*xj)*np.fft.ifftn(a, axes=AX), axes=AX)

    amplitudes = np.fft.ifftn(u, axes=AX)
    probabilities = hs(amplitudes)**2
    mean = np.sum(probabilities[..., None]*x, axis=AX)
    centered = x - mean
    cov = np.sum(probabilities[..., None, None] *
                 centered[..., :, None]*centered[..., None, :], axis=AX)
    assert abs(probabilities.sum()-1) < 3e-14
    assert np.max(abs(mean-drift)) < 2e-14
    # Components of H_j, columns b_j are stored as b[...,j,:].
    H = np.stack([1j*dagger(u) @ derivative(u, j) for j in range(3)], axis=-3)
    a = np.trace(H, axis1=-2, axis2=-1)/2
    b = np.einsum("...jmn,anm->...ja", H, S)/2
    assert np.max(abs(a-drift)) < 2e-14
    assert np.max(abs(b.imag)) < 2e-14
    b = b.real
    gram = b @ np.swapaxes(b, -1, -2)
    gradcov = np.mean(gram, axis=AX)
    error = np.max(abs(gradcov-cov))
    assert error < 3e-14
    assert np.max(abs(cov-np.eye(3))) < 3e-14
    # This front varies with k despite isotropic covariance.
    assert np.max(abs(gram-np.eye(3))) > 0.8
    determinants = np.linalg.det(b)
    assert determinants.min() < -0.9 and determinants.max() > 0.9
    mc = 0.
    for i, j in ((0, 1), (1, 2), (2, 0)):
        bi, bj = b[..., i, :], b[..., j, :]
        defect = derivative(bj, i) - derivative(bi, j) + 2*np.cross(bi, bj)
        mc = max(mc, np.max(abs(defect)))
    assert mc < 1e-13
    h = np.array([0.037, -0.26, 0.17])
    shifted = np.fft.fftn(amplitudes*np.exp(-1j*(x@h))[..., None, None], axes=AX)
    assert abs(np.mean(hs(shifted-u)**2)
               - 4*np.sum(probabilities*np.sin((x@h)/2)**2)) < 1e-13
    print(f"Parseval covariance error {error:.2e}, weak-identity sample error {mc:.2e}")


def degree_check(n=40):
    """A nonconstant front with one positive preimage of the north pole."""
    k = (TAU/n)*np.moveaxis(np.indices((n, n, n)), 0, -1)
    v = np.sin(k)
    u = -2+np.sum(np.cos(k), axis=-1, keepdims=True)
    denom = u*u + np.sum(v*v, axis=-1, keepdims=True)
    b = []
    for j in range(3):
        dv = np.cos(k)*np.eye(3)[j]
        du = -v[..., j, None]
        b.append((u*dv-du*v-np.cross(v, dv))/denom)
    cof = np.stack([np.cross(b[(j+1) % 3], b[(j+2) % 3])
                    for j in range(3)], axis=-2)
    det = np.sum(b[0]*cof[..., 0, :], axis=-1)
    degree = 4*np.pi*np.mean(det)
    assert abs(degree-1) < 1e-7
    assert np.max(abs(cof.mean(axis=AX))) < 1e-7
    print(f"Nonconstant front, degree integral {degree:.10f}, "
          f"mean cofactor bound {np.max(abs(cof.mean(axis=AX))):.2e}")


def folds(rng):
    """Check the frozen SVD construction before tapering and convolution."""
    M = rng.normal(size=(3, 3))
    M *= 0.4/np.linalg.norm(M, ord=2)
    a, s, bt = np.linalg.svd(M)
    r = 0.48
    positive = (r+s)/(2*r)
    slope_p, slope_m = r-s, -r-s
    assert np.max(abs(positive*slope_p + (1-positive)*slope_m)) < 1e-15
    orientation = set()
    for choice in np.ndindex((2, 2, 2)):
        slope = np.where(choice, slope_p, slope_m)
        J = M + (a*slope) @ bt
        assert np.max(abs(J.T@J-r*r*np.eye(3))) < 1e-14
        orientation.add(int(np.sign(np.linalg.det(J))))
        for chi in np.linspace(0, 1, 25):
            assert np.linalg.norm(M + chi*(J-M), ord=2) <= r+2e-15
    assert orientation == {-1, 1}
    print("All eight frozen folds reach the target singular values with both signs")


def cantor(t, depth=52):
    """Finite approximation of C on [0,1], error <= 2^-depth in exact arithmetic."""
    y = np.asarray(t).copy()
    result = np.zeros_like(y)
    for m in range(1, depth+1):
        ratio = 0.5*((1+np.log(m))/(1+np.log(m+1)))**2
        left, right = y <= ratio, y >= 1-ratio
        result += (~left)*(2.**(-m))
        # In the middle gap the value has been fixed. Future terms are zero.
        y = np.where(left, y/ratio, np.where(right, (y-1+ratio)/ratio, 0.))
    return result


def staircase(t, j):
    scale = 2.**j
    q = t*scale
    return (np.floor(q)+cantor(q-np.floor(q)))/scale


def product(q, continuous):
    """Partial products with a last dyadic scale 2^-38 or finer."""
    u = I
    if continuous:
        prev = staircase(q, 0)
        for n in range(1, 10):
            j = int(1.5**n)
            curr = staircase(q, j)
            assert np.max(abs(curr-q)) <= 2.**(-j)+1e-16
            u = u @ rotation(TAU*(curr-prev))
            prev = curr
    else:
        for j in range(1, 43):
            digit = (np.floor(q*2.**j) % 2)/2.**j
            u = u @ rotation(TAU*digit)
    return u


def products(rng):
    # Dyadic inputs keep the binary expansion arithmetic controlled.
    q = rng.integers(1 << 28, (1 << 39)-(1 << 28), size=(512, 3))/2.**39
    q = np.clip(0.01+0.98*q, 0.01, 0.99)
    q = np.round(q*2.**39)/2.**39
    v = np.array([1., -0.5, 0.25])
    grid = np.linspace(0, 1, 16385)
    F = cantor(grid)
    assert np.min(np.diff(F)) >= -1e-13
    assert np.max(abs(F+F[::-1]-1)) < 1e-12
    for continuous in (False, True):
        u = product(q, continuous)
        assert np.max(hs(dagger(u)@u-I)) < 2e-14
        assert np.max(abs(np.linalg.det(u)-1)) < 3e-14
        if continuous:
            assert np.max(hs(u-product(q+1, True))) < 1e-12
        label = "continuous" if continuous else "binary"
        print(f"{label} product, median relative error of the linear echo")
        errors = []
        for m in (10, 14, 18, 22):
            delta = v*2.**(-m)
            w = dagger(u) @ product(q+delta, continuous)
            err = hs(w-I+1j*sigma(TAU*delta))/np.linalg.norm(TAU*delta)
            errors.append(np.median(err))
            print(f"  offset 2^-{m:2d}, median {errors[-1]:.4g}, "
                  f"fraction below 0.01 {np.mean(err < 0.01):.3f}")
        if not continuous:
            assert errors[-1] < 0.005
            assert errors[-1] < errors[0]/8
    # The continuous staircase has a very slow generic approach at these scales.
    # Test two certified carriers as well. Their repeated fractional parts are
    # always 1/3 or 2/3, separated from the first-stage Cantor intervals.
    q0 = np.array([[1/3, 2/3, 1/3], [2/3, 1/3, 2/3]])
    u0 = product(q0, True)
    for m, last_shared in ((22, 17), (28, 25)):
        delta = v*2.**(-m)
        for j in (0, 1, 2, 3, 5, 7, 11, 17, 25):
            if j <= last_shared:
                assert np.array_equal(staircase(q0, j), staircase(q0+delta, j))
        w = dagger(u0) @ product(q0+delta, True)
        err = hs(w-I+1j*sigma(TAU*delta))/np.linalg.norm(TAU*delta)
        print(f"Continuous, certified carriers at 2^-{m}: max relative error {max(err):.3g}")
        assert max(err) < 1e-4
    print("Finite checks only. The analytic limits give no uniform rate over carriers.")


if __name__ == "__main__":
    generator = np.random.default_rng(142593)
    smooth_transfer()
    degree_check()
    folds(generator)
    products(generator)
