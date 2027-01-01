"""Hermitian contact and internal capture. Core/Native_contact.md."""
import numpy as np
from scipy.linalg import solve_sylvester
from math import comb, factorial
import sympy as sp
rng=np.random.default_rng(311)
def response(G,C,k):
    d=len(G)
    I=np.eye(d)
    S=solve_sylvester(k*I-1j*(G+C),1j*(G-C),k*I)
    R=.5*I-(S+S.conj().T)/4
    H=np.block([[G,C],[C,G]])
    w,U=np.linalg.eigh(H)
    Q=U[d:,:].conj().T@U[d:,:]
    B=U[:d,:]
    exact=B@(Q*k/(k-1j*(w[:,None]-w[None,:])))@B.conj().T
    np.testing.assert_allclose(R,exact,atol=3.e-12)
    return R
for d in range(2,8):
    def rand():
        a=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        return (a+a.conj().T)/2
    G,C=rand(),rand()
    for k in [.02,1.,10.]:
        response(G,C,k)
        actual=response(C,C,k)
        np.testing.assert_allclose(actual,2*C@C@np.linalg.inv(k*k*np.eye(d)+4*C@C),atol=3.e-11)
    C=np.diag([1.]+[0.]*(d-1))
    G=np.diag([1.]*(d-2)+[0.],1)
    G+=G.T.copy()
    assert np.linalg.matrix_rank(response(G,C,.93),tol=1e-11)==d-1
for m in range(4):
    d=m+1
    G=sp.zeros(d);C=sp.zeros(d);C[m,m]=1
    for j in range(d-1):G[j,j+1]=G[j+1,j]=1
    psi=sp.eye(d)[:,0]
    t=sp.Symbol('t',real=True)
    v=sp.zeros(d,1)
    for j in range(m+2):
        v+=((-sp.I*t)**j)*((G+C)**j-(G-C)**j)*psi/(2*factorial(j))
    poly=sp.expand((v.adjoint()*v)[0])
    assert poly==t**(2*m+2)/factorial(m+1)**2
    assert poly.coeff(t,2*m+2)*factorial(2*m+2)==comb(2*m+2,m+1)
print('Native contact passed. Full spectral and Sylvester responses, invariant kernels, rate coefficients 2, 6, 20, 70.')

