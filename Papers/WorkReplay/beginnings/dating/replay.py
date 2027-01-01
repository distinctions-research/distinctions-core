"""Reproduction checks for the collision calculation. No postselected runs."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from itertools import product
import math
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import j0,jv
from scipy.stats import binom


def check(actual,expected,tol=1e-9):
    err = np.max(abs(np.asarray(actual)-expected))
    if not np.isfinite(err) or err>tol:
        raise ArithmeticError((actual,expected,tol))
    return float(err)


def repeated_offer_result(err):
    # Test the unrounded float. Last digits of a roundoff-sized
    # residual vary with the LAPACK and BLAS implementation.
    if not math.isfinite(err) or not 0.0 <= err <= 1e-12:
        raise ArithmeticError(f"Repeated-offer residual {err!r} outside [0, 1e-12]")
    return "Signed exchange, anticommutation, return and repeated offers checked. Error <= 1e-12."


def ring():
    n = 4
    dim = 2**(2*n)
    labels = np.arange(dim)
    bits = ((labels[:,None]>>np.arange(2*n)) & 1)
    h = np.zeros((dim,dim))
    for lane in (0,n):
        for j in range(n):
            live = bits[:,lane+(j-1)%n]!=bits[:,lane+(j+1)%n]
            h[labels[live]^(1<<(j+lane)),labels[live]] = .5
    eig,vec = np.linalg.eigh(h)
    U = lambda t: (vec*np.exp(-1j*t*eig))@vec.T
    gates = {}
    for d in (1,-1):
        image = np.zeros_like(bits)
        for j in range(n):
            image[:,j] = bits[:,n+(j+d)%n]
            image[:,n+(j+d)%n] = bits[:,j]
            # The resulting work toggle at j is the XOR of vertical disagreements.
            old_occ = bits[:,j]^bits[:,(j-1)%n]
            new_occ = bits[:,n+(j+d)%n]^bits[:,n+(j+d-1)%n]
            for b in [0,1]:
                old = b^old_occ
                new = b^new_occ
                check(new^old,(bits[:,j]^bits[:,n+(j+d)%n])^
                              (bits[:,(j-1)%n]^bits[:,n+(j+d-1)%n]))
        targets = image @ (1<<np.arange(2*n))
        K = np.zeros_like(h)
        K[targets,labels] = (-1.)**bits.sum(axis=1)
        check(K@K,np.eye(dim))
        check(K,K.T)
        check(K@h@K,-h)
        check(U(.7)@K@U(.7),K)
        gates[d] = K
    gaps = [1.7,.8,1.2,.49,1.7]
    offsets = [1,-1,-1,1]
    M = np.eye(dim)
    product_gates = M
    signed_time = 0.
    for dt,d in zip(gaps,offsets):
        M = gates[d]@U(dt)@M
        product_gates = gates[d]@product_gates
        signed_time = -(signed_time+dt)
    err = check(U(gaps[-1])@M,U(signed_time+gaps[-1])@product_gates)
    print(f'Four-site paired rings. All {dim} shared patterns, both offsets and both old bit values.')
    print(repeated_offer_result(err))


def propagation():
    # Exact Fourier propagation on large periodic lines. Signed ages only in prediction.
    n = 1024
    L = 7
    k = 2*np.pi*np.arange(n)/n
    pair = np.zeros((2,n),complex)
    pair[0,0] = pair[1,L] = 1.
    x = 0
    signed = 0.
    errs = []
    print('Prescribed trace with two independently propagating modes. L=7.')
    print('   gap   offset   x_before    signed age   output contrast')
    for t,d in zip([2.3,2.4,1.2,.91,1.1,1.25,1.6,1.55,1.3],[1,-1,1,-1,1,-1,-1,1,-1]):
        pair = np.fft.ifft(np.fft.fft(pair,axis=1)*np.exp(1j*t*np.cos(k)),axis=1)
        signed += t
        j = (L-d)//2
        direct = abs(pair[0,j]*pair[1,j+d])**2
        predicted = jv(j-x,signed)**4
        errs.append(check(direct,predicted))
        print(f'{t:6.2f} {d:8d}    {x:6d}      {signed:8.3f}       {direct:.9f}')
        pair = np.stack((np.roll(pair[1],-d),np.roll(pair[0],d)))*(-1.)**np.arange(n)
        signed = -signed
        x = L-x-d
    print(f'Largest difference from Bessel formula {max(errs):.3g}.')


def m4(p,eps):
    # Propagate moments of sum and sum times current sign, moments zero to four.
    mom = np.zeros((2,5))
    mom[:,0] = .5
    for val in p:
        nxt = np.zeros_like(mom)
        pre = (1-eps)*mom+eps*mom[::-1]
        for j in range(5):
            for i in range(j+1):
                nxt[:,j] += math.comb(j,i)*pre[:,i]*(np.array([-val,val]))**(j-i)
        mom = nxt
    return mom[:,4].sum()


def pfield(t):
    radius = math.ceil(t+22*t**(1/3)+24)
    p = jv(np.arange(-radius,radius+1),t)**2
    check(p.sum(),1.)
    return p


def defects():
    p = np.array([.03,.21,.34,.11,.05,.26])
    eps = .23
    direct = 0.
    for e in product([0,1],repeat=len(p)-1):
        eta = np.r_[1,np.cumprod(1-2*np.array(e))]
        direct += eps**sum(e)*(1-eps)**(len(e)-sum(e))*(eta@p)**4
    check(m4(p,eps),direct)
    print('One return. Exact fourth moments vs phase errors epsilon.')
    print('     age       eps=0       eps=1/T     eps=.1       eps=.5')
    for t in (10,40,160,640,2560):
        p = pfield(t)
        fair = 3*(p@p)**2-2*(p**4).sum()
        check(m4(p,.5),fair)
        check(m4(p,0),1.)
        check(m4(p,1),j0(2*t)**4)
        print(f'{t:8d}    {1.:8.6f}    {m4(p,1/t):10.8f}   {m4(p,.1):9.7f}    {fair:.9f}')
    print('Fourth moments cross-checked against exhaustive short fields, fair and unsigned laws.')


def high():
    # alpha=1/2 forces k=0 by sum_k J_k^2=1 and symmetry. For |s|>=2
    # the decreasing J_0^2+J_1^2 bound excludes another component.
    delta = brentq(lambda t:j0(t)**4-.5,0,2)
    L = 7
    print('High-contrast probability. L=7, lambda=1, threshold 1/2.')
    print('      n       n * probability')
    for n in [16,64,256,1024,4096,16384]:
        r = n-1
        shift = L if r%2 else 0
        pk = sum(.5*binom.pmf((r+(L-d)//2-shift)/2,r,.5) for d in [-1,1])
        real_exponent = (n+1)//2
        def integrand(v):
            freq = v/np.sqrt(n)
            return np.sinc(delta*freq/np.pi)*np.exp(-real_exponent*np.log1p(freq**2))
        ps = 2*delta/(np.pi*np.sqrt(n))*quad(integrand,0,np.inf,epsabs=1e-11)[0]
        print(f'{n:7d}         {n*pk*ps:.10f}')
    print(f'  Limit         {delta/np.pi:.10f}')
    check(n*pk*ps,delta/np.pi,.0003)
    print('Bessel overlap law, coefficient of log(s)/s inferred by adjacent dyadic differences.')
    prev = 0.
    for t in [128,256,512,1024,2048,4096,8192]:
        avg = 0.
        for u in [t,t+np.pi/4]:
            p = pfield(u)
            avg += .5*u*(p@p)
        if prev:
            slope = (avg-prev)/np.log(2)
            print(f'{t:7d}         {slope:.9f}')
        prev = avg
    print(f'  Limit         {1/np.pi**2:.9f}')
    check(slope,1/np.pi**2,.0002)


if __name__=='__main__':
    ring()
    propagation()
    defects()
    high()
