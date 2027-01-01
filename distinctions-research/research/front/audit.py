"""Numerical checks for audit. All finite matrix tests use direct linear algebra."""

from itertools import combinations, product
from math import cos, pi, sin, sqrt

import numpy as np
from scipy.linalg import expm
from scipy.stats import binom


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def comm(a, b):
    return a @ b - b @ a


def norm(a):
    return np.linalg.norm(a, 2)


def kron(*mats):
    out = np.eye(1)
    for mat in mats:
        out = np.kron(out, mat)
    return out


def targets(length):
    p = np.diag([1., 0.])
    return [kron(np.eye(2**i), p, np.eye(2**(length-i-1))) for i in range(length)]


def scores(v, ps):
    single = [comm(p, v) for p in ps]
    pair = [comm(ps[j], single[i]) for i,j in combinations(range(len(ps)), 2)]

    def amp(operators):
        effect = sum(z.conj().T @ z for z in operators) / len(operators)
        return sqrt(max(0., np.linalg.eigvalsh(effect)[-1]))

    return amp(single), amp(pair)


def matrix_checks():
    rng = np.random.default_rng(735)
    count = 0
    for length in (2, 3, 4, 5):
        ps = targets(length)
        eye = np.eye(2**length)
        y = sum(ps)/length
        for _ in range(12):
            a = rng.normal(size=y.shape) + 1j*rng.normal(size=y.shape)
            h = a.conj().T @ a
            h /= norm(h)
            v = expm(-1j * h)
            d, d2 = scores(v, ps)
            check(norm(comm(y,v)) <= d + 1e-10, "first moment")
            check(norm(comm(y,comm(y,v))) <= d2 + d/length + 1e-10, "second moment")
            diff = v.conj().T @ y @ v - y
            check(norm(comm(y,diff)) <= d2 + d/length + d*d + 1e-10, "velocity")
            # The two independently controlled orders have one doubly dark amplitude.
            z, w = 2*ps[0]-eye, 2*ps[1]-eye
            both = (z@w@v - z@v@w - w@v@z + v@w@z)/4
            check(norm(both-comm(ps[0],comm(ps[1],v)))<1e-10, "double order")
            hd, hd2 = scores(h,ps)
            curvature = length*hd + length*(length-1)*hd2
            current = 1j*length*comm(h,y)
            check(norm(comm(length*y,comm(length*y,h))) <= curvature+1e-10,
                  "curvature")
            for _ in range(8):
                psi = rng.normal(size=len(y)) + 1j*rng.normal(size=len(y))
                psi /= np.linalg.norm(psi)
                x = np.vdot(psi,y@psi).real
                p = np.mean([np.linalg.norm(comm(q,v)@psi)**2 for q in ps])
                change = abs(np.vdot(psi, diff@psi))
                check(change <= 2*sqrt(max(0., x*(1-x))*p) + p + 1e-10, "current")
                energy = np.vdot(psi,h@psi).real
                check(abs(np.vdot(psi,current@psi))**2 <= 2*curvature*energy+1e-10,
                      "positive price")
                count += 1
    return count


def swap_test():
    # Compare literal order experiments on two independent fresh references.
    rng = np.random.default_rng(1319)
    for _ in range(10):
        a = rng.normal(size=(4,4)) + 1j*rng.normal(size=(4,4))
        v, _ = np.linalg.qr(a)
        ext = kron(v,np.eye(4))
        ps = targets(2)
        logical = []
        for i in range(2):
            swap = np.eye(16).reshape(2,2,2,2,16).swapaxes(i,2+i).reshape(16,16)
            logical.append(swap)
        inject = kron(np.eye(4), np.eye(4)[:,0:1])
        d = inject.T @ comm(logical[0],ext) @ inject / 2
        dd = inject.T @ comm(logical[1],comm(logical[0],ext)) @ inject / 4
        check(norm(d - comm(ps[0],v)/2)<1e-12, "one reference")
        check(norm(dd - comm(ps[1],comm(ps[0],v))/4)<1e-12, "two references")


def sharpness():
    x = np.array([[0.,1.],[1.,0.]])
    for length in (2,3,4,5,6):
        ps = targets(length)
        beta = 1/length
        little = expm(-1j*beta*x)
        global_x = kron(*([x]*length))
        uniform = kron(*([little]*length))
        jump = cos(beta)*np.eye(len(global_x)) - 1j*sin(beta)*global_x
        for v,expected in ((uniform, sin(beta)**2),(jump,sin(beta))):
            d, d2 = scores(v,ps)
            check(abs(d-sin(beta))<1e-10 and abs(d2-expected)<1e-10, "sharp audits")
        check(abs(abs(np.linalg.matrix_power(jump,length)[-1,0])**2-sin(1)**2)<1e-10,
              "coherent long jump")
        rare = np.eye(2**length)
        rare[[0,-1]] = rare[[-1,0]]
        check(np.allclose(scores(rare,ps), (1,1)), "rare-sector supremum")
        check(abs(np.linalg.norm(comm(ps[0],rare),"fro")**2-2)<1e-10, "mean spoof")


def live_checks():
    length, n, angle = 4, 4, 1.13
    beta = angle/n
    x = np.array([[0.,1.],[1.,0.]])
    z = np.diag([1.,-1.])
    u = expm(-1j*beta*x)
    undo = (u + z@u@z)/2
    check(norm(undo - cos(beta)*np.eye(2))<1e-12, "bright conditional map")
    for k in (1,2):
        seen = []
        schedules = list(combinations(range(length),k))
        for schedule in product(schedules, repeat=n):
            visits = np.bincount(np.array(schedule).ravel(), minlength=length)
            fidelity = np.prod(np.cos(visits*beta)**2)
            seen.append(1-fidelity)
        check(np.mean(seen) <= angle**2*(k/n+k*k/length)+1e-10,
              "live audit infidelity")
    for n in (32,128,512,2048):
        length = n**2
        angle = pi/2
        k = 2
        bright = cos(angle/n)**(2*k*n)
        error_bound = angle**2*(k/n+k*k/length)
        print("Live n=%d L=%d all bright %.7f conditional error <= %.7f" %
              (n,length,bright,error_bound))


def energy_family():
    # The clipped linear function suffices on the occupied band for this
    # numerical energy and propagation check. Use a C^2 continuation to
    # check mixed finite differences as well.
    def smooth(x):
        # f'=1 through |x|=1, then cubic smoothstep down to zero at |x|=2.
        z = np.clip(np.abs(x)-1,0,1)
        return 1.5 + np.sign(x)*(np.minimum(np.abs(x),1) + z-z**3+0.5*z**4)

    for length in (64,256,1024,4096):
        width = length**0.75
        k = np.arange(length+1)
        s = 2*k-length
        weights = binom.pmf(k,length,0.5)
        levels = width/length*smooth(s/width)
        check(np.min(levels)>=-1e-12, "positive spectrum")
        check(np.max(abs(np.diff(levels)))/2<=1/length+1e-12, "one finite difference")
        check(np.max(abs(np.diff(levels,2)))/4<=1.5/(length*width)+1e-12,
              "two finite differences")
        t = 0.91
        actual = np.exp(-1j*length*t*levels)
        ideal = np.exp(-1j*t*(s+1.5*width))
        error = sqrt(weights @ abs(actual-ideal)**2)
        check(error<=2*sqrt(2)*np.exp(-width**2/(4*length))+1e-11, "rotation")
        print("Clipped L=%d microscopic energy %.7f vector error %.3g" %
              (length,weights@levels,error))


if __name__ == "__main__":
    print("Random current and energy checks", matrix_checks())
    swap_test()
    sharpness()
    live_checks()
    energy_family()
    print("All finite witness audit checks passed.")
