"""Check quench residual, shear bound and curvature-price extremum in finite examples."""
import numpy as np
from limit import spin,pauli
rng=np.random.default_rng(29017)
for d in (2,3,7,16):
    U=np.exp(2j*np.pi*np.outer(np.arange(d),np.arange(d))/d)/np.sqrt(d)
    P=np.eye(d)[:,:,None]*np.eye(d)[:,None,:]
    Q=np.einsum('aj,bj->jab',U,U.conj())
    H=np.diag(np.arange(d))
    K=2*d*np.eye(d)+U@H@U.conj().T
    assert np.linalg.eigvalsh(K-H)[0]>0
    M=Q[0]
    stack=np.vstack([M@q@p for p in P for q in Q])
    np.testing.assert_allclose(stack.conj().T@stack,np.eye(d)/d,atol=1e-12)
    np.testing.assert_allclose(np.linalg.norm(M,2),1,atol=1e-12)
print("Pinched residual saturates for 2, 3, 7 and 16 initial levels.")
for n in (1,2,3,7,16,31,63):
    S=spin(n)
    for _ in range(12):
        m=rng.normal(size=(3,3));s=np.linalg.norm(m,2)
        A=sum(m[i,j]*np.kron(a,b) for i,a in enumerate(pauli) for j,b in enumerate(S))
        v=np.linalg.eigvalsh(A)
        assert v[-1]>=s*n-1e-10 and max(abs(v))<=(n+2)*s+1e-10
print("84 anisotropic spin blocks satisfy the two operator price bounds.")
for _ in range(400):
    k=rng.choice([0.,.1,1.,2.,10.]);a=rng.uniform(.02,1.1);h=rng.uniform(.01,.99)
    t=np.linspace(-h,h,1001)
    if k*h<=a:y=a*h-k*h*h/2+k*t*t/2
    else:y=np.where(abs(t)<=a/k,a*a/(2*k)+k*t*t/2,a*abs(t))
    assert np.min(y-a*abs(t))>-1e-12
    assert np.max(np.diff(y,n=2)-k*(t[1]-t[0])**2)<1e-12
    b=min(h,a/k) if k>0 else h
    assert abs(y[500]-a*b+k*b*b/2)<1e-11
print("400 sharp finite curvature-price checks passed.")
