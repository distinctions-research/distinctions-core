"""Finite coherent readout checks, using the negative quaternion convention."""
from itertools import product
from math import comb, pi, sqrt
import numpy as np
from scipy.linalg import expm
from scipy.special import gammaln


def check(condition, name):
    if not condition:
        raise AssertionError(name)


def c(d, length):
    return np.exp(gammaln(d/2) + gammaln((length+1)/2)
                  - gammaln(0.5) - gammaln((length+d)/2))


def binary(u, v, m):
    """Columns are the grouped real amplitudes for each possible yes count."""
    return np.column_stack([sqrt(comb(m, j)) * u**j * v**(m-j) for j in range(m+1)])


def circle():
    # Uniform projective quadrature integrates the finite integrands exactly.
    # A basis and its 45-degree rotation determine a real two-dimensional ray.
    for m in (4, 8, 16, 32, 64):
        length = 4*m
        count = length//2 + 3
        t = pi*np.arange(count)/count
        k = np.arange(m+1)
        u = binary(np.cos(t), np.sin(t), m)
        v = binary(np.cos(t-pi/4), np.sin(t-pi/4), m)
        amp = (u[:, :, None]*v[:, None, :]).reshape(count, -1)
        residual = np.cos(t[:, None]-t[None, :])**(length-2*m)
        residual /= c(2, length)*count**2
        theta = np.arctan2(2*k[None, :]-m, 2*k[:, None]-m).ravel()/2
        f = np.exp(-2j*theta)
        w = amp * np.exp(2j*t)[:, None]
        prob0 = np.sum(amp*(residual@amp), axis=0)
        applied = residual@w
        cross = np.sum(amp*applied, axis=0)
        prob2 = np.sum(w.conj()*applied, axis=0).real
        check(abs(prob0.sum()-1)<2e-11, "constant norm")
        check(abs(prob2.sum()-length/(length+2))<2e-11, "degree-two norm")
        check(abs(cross.sum())<2e-11, "orthogonal modes")
        a = 0.65
        law = prob0 + 2*a*cross.real + a**2*prob2
        check(np.all(law > -1e-12), "positive output law")
        law /= law.sum()
        err1 = abs(f@cross-1)
        err2 = abs(law@f.real-a/(1+a*a))
        rho = m**(-0.25)
        target = 2*rho/pi + 2*a*np.sin(2*rho)/(pi*(1+a*a))
        err3 = abs(law[np.abs(theta)<=rho].sum()/target - 1)
        print("Circular m=%d cross %.6f cosine %.6f relative cap %.6f" %
              (m, err1, err2, err3))
    check(err1<0.02 and err2<0.01 and err3<0.08, "coherent circular convergence")


def occupations(length, d):
    if d == 1:
        yield (length,)
        return
    for i in range(length+1):
        for tail in occupations(length-i, d-1):
            yield (i,)+tail


def moment(alpha):
    """Uniform spherical monomial moments."""
    alpha = np.atleast_2d(alpha)
    d = alpha.shape[1]
    valid = np.all(alpha%2==0, axis=1)
    out = np.zeros(len(alpha))
    v = alpha[valid]
    out[valid] = np.exp(gammaln(d/2)-gammaln((d+v.sum(axis=1))/2)
                        +(gammaln((v+1)/2)-gammaln(0.5)).sum(axis=1))
    return out


def sym4():
    # Integrate coefficients of constant and normalized harmonic sqrt(24) x0 x1.
    for length in (4, 8, 16, 32, 48):
        basis = np.array(list(occupations(length, 4)))
        lookup = {tuple(v): i for i,v in enumerate(basis)}
        lower = np.array(list(occupations(length-1, 4)))
        e = np.eye(4, dtype=int)
        scale = np.exp((gammaln(length+1)-gammaln(basis+1).sum(axis=1))/2)
        scale /= sqrt(c(4, length))
        constant = scale*moment(basis)
        harmonic = sqrt(24)*scale*moment(basis+e[0]+e[1])
        check(abs(constant@constant-1)<2e-10, "RP3 constant norm")
        check(abs(harmonic@harmonic-length/(length+4))<2e-10, "RP3 harmonic norm")

        def plus(psi):
            out = np.zeros(len(lower))
            for i in (0,1):
                rows = [lookup[tuple(v)] for v in lower+e[i]]
                out += psi[rows]*np.sqrt((lower[:,i]+1)/(2*length))
            return out

        target = 1/sqrt(24)
        measured = plus(constant)@plus(harmonic)
        check(abs(measured-target)<2e-10, "RP3 cross element")
        measured /= np.linalg.norm(harmonic)
        print("RP3 L=%d one-slot cross error %.6f" % (length, abs(measured-target)))
    check(abs(measured-target)<0.01, "RP3 convergence")


def bell():
    rng = np.random.default_rng(3653)
    pauli = np.array([[[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]]])
    basis = np.concatenate([np.eye(2)[None,:,:], -1j*pauli])
    for _ in range(20):
        r,s = rng.normal(size=(2,4))
        r /= np.linalg.norm(r)
        s /= np.linalg.norm(s)
        u,v = [np.einsum("a,aij->ij", x, basis) for x in (r,s)]

        def rotation(w):
            ket = w.ravel()/sqrt(2)
            data = np.array([[ket.conj()@np.kron(a,b.T)@ket
                              for b in pauli] for a in pauli])
            check(np.linalg.norm(data.imag)<1e-12, "real probes")
            check(np.linalg.norm(data.T@data-np.eye(3))<1e-12, "rotation")
            check(abs(np.linalg.det(data)-1)<1e-12, "proper rotation")
            return data.real

        check(abs(np.linalg.norm(rotation(u)-rotation(v))**2
                  -8*(1-(r@s)**2))<1e-11, "Pauli comparison")
        joint = np.kron(u.ravel(),v.ravel()).reshape(2,2,2,2)/2
        check(abs(np.vdot(joint,joint.transpose(2,3,0,1))-(r@s)**2)<1e-12, "two swaps")

    # Integrate U^tensor4 against two central profiles by exact Haar moments.
    c0 = np.zeros((16,16),complex)
    c2 = np.zeros_like(c0)
    for indices in product(range(4),repeat=4):
        powers = np.bincount(indices,minlength=4)
        term = np.array([[1.]])
        for k in indices:
            term = np.kron(term,basis[k])
        c0 += moment(powers)[0]*term
        c2 += (4*moment(powers+[2,0,0,0])[0]-moment(powers)[0])*term
    check(np.linalg.norm(c0@c0-c0)<2e-12, "Haar projection")
    check(np.linalg.norm(c2)>0.01 and np.linalg.norm(c0@c2)<2e-12, "whole-wing failure")
    base = c0+0.4j*c2
    g = np.kron(np.kron(u,u),np.kron(u,u))
    translated = g@base
    check(np.linalg.norm(translated-base@g)<1e-12, "central packet")
    a = rng.normal(size=(32,32))+1j*rng.normal(size=(32,32))
    evolution = expm(0.3j*(a+a.conj().T))

    def marginals(coefficient):
        wave = np.kron(np.array([[1.0],[0.0]]),coefficient)
        wave = evolution@(wave/np.linalg.norm(wave))
        return wave @ wave.conj().T, wave.T @ wave.conj()

    err = max(np.linalg.norm(x-y) for x,y in zip(marginals(base),marginals(translated)))
    check(err<2e-12, "exact hiding after arbitrary one-wing unitary")
    print("Whole-wing hiding residual", err)


def rank():
    diag = [-2,-1,3]
    e = np.eye(3,dtype=int)
    derivatives = []
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        derivatives.append([(4*(diag[k]-diag[j])*diag[h], 2*e[h]+e[j]+e[k])
                            for h in range(3)])
    gram = np.array([[sum(a*b*moment(u+v)[0] for a,u in left for b,v in right)
                      for right in derivatives] for left in derivatives])
    eigs = np.linalg.eigvalsh(gram)
    check(eigs[0]>1e-5, "full snapshots on dimension two")
    print("Rank counterexample Gram eigenvalues", eigs)


if __name__ == "__main__":
    circle()
    sym4()
    bell()
    rank()
    print("All finite readout checks passed.")
