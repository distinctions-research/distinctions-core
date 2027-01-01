"""Direct propagation on the finite walk and the endpoint formula, D=2."""
import numpy as np
from scipy.linalg import expm, cosm
from autonomous import X,Z,I
def walk(q):
    rng=np.random.default_rng(6093)
    G=.81*Z; C=.35*Z+q*X; U=expm(-.78j*G); n=9; m=18
    coins=rng.uniform([-.85,-.95],[.85,.95],(m,n+1,2))
    operators=np.array([[a*I+b*C for a,b in path] for path in coins])
    co=np.array([[expm(-1j*np.kron(X,y)) for y in path] for path in operators])
    state=np.zeros((m,n+1,2,2,2),complex)
    state[:,0,0]=I/np.sqrt(m)
    for t in range(1,n+1):
        w=(co@(U@state).reshape(m,n+1,4,2)).reshape(state.shape)
        state[:,1:,0]=w[:,:-1,0]
        state[:,:-1,1]=w[:,1:,1]
        state[:,0,0]=w[:,0,1]
        state[:,n,1]=w[:,n,0]
        V=state.reshape(-1,2)
        assert np.linalg.norm(V.conj().T@V-I)<1.e-11
        if t<n:assert np.linalg.norm(state[:,n])==0
    K=state[:,n,0]
    M=np.array([I]*m)/np.sqrt(m)
    for j in range(n):M=np.array([cosm(y) for y in operators[:,j]])@U@M
    assert np.linalg.norm(M-K)<1.e-11
    p=np.linalg.norm(K.reshape(-1,2),2)**2
    L=state[:,:n].reshape(-1,2)
    assert abs(np.linalg.norm(I-L.conj().T@L,2)-p)<1.e-12
    undo=np.sqrt(1-p)*np.linalg.pinv(L)
    assert np.linalg.norm(undo,2)<1+1.e-11
    assert np.linalg.norm(undo@L-I*np.sqrt(1-p))<1.e-11
    eta=np.linalg.svd(K.reshape(m,4),compute_uv=False)[-1]**2
    assert p>=2*eta-1.e-12
    assert (eta>1.e-10)==bool(q)
    print('q=%g  p %.8f  endpoint Choi minimum %.9g  accessible contrast [%.9f,%.9f]'%(q,p,eta,1-p,1-2*eta))
if __name__=='__main__':
    for q in [0,.08,.4,1]:walk(q)
    print('Exact zero mass at the first eight steps, first-arrival formula and inverse filter checked')

