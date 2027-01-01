"""Statistical comparison. A fixed 3-mode family, no supplied true parameters to the fit."""
import numpy as np
from scipy.optimize import least_squares
from passive import spectral,shift,example
def model(x):
    a,b,c,r,s,u,v=x
    return np.array([[a,r,s],[r,b,u+1j*v],[s,u-1j*v,c]])
def fix(B):
    phase=np.exp(-1j*np.angle(B[:,0]));phase[0]=1
    return phase[:,None]*B*phase.conj()[None,:]
def prediction(B):
    C=np.stack([spectral(shift(B,t),3,40) for t in [0.,.25,-.25]])
    P=np.stack([C[:,0:1]+C,C[:,0:1]-C],axis=1)/8
    return P.transpose(0,4,1,2,3).reshape(9,-1).clip(0,1)
def infer_fit(Y):
    target=np.sqrt(Y)
    def loss(x):
        P=prediction(model(x))
        return (np.sqrt(P)-target).ravel()
    def jac(x):
        dx=np.eye(7)*1.e-6
        return np.column_stack([(loss(x+h)-loss(x-h))/(2.e-6) for h in dx])
    fits=[]
    for sign in [1,-1]:
        ans=least_squares(loss,np.array([0,0,0,.2,.2,0,.2*sign]),jac=jac,
              bounds=([-0.3]*3+[.001,.001,-.4,-.4],[.3]*3+[.4]*4),max_nfev=50)
        est=model(ans.x)
        if max(np.linalg.norm(shift(est,t),2) for t in [0,.25,-.25])<.95:
            fits.append((ans.cost,est))
    if not fits:return None
    return min(fits,key=lambda p:p[0])[1]
def trials(R=30):
    rng=np.random.default_rng(142)
    B=example();P=prediction(B)
    assert np.max(abs(P.sum(axis=1)-1))<1e-10
    for n in (10000,1000000,100000000):
        errs=[]
        for r in range(R):
            Y=np.stack([rng.multinomial(n,p/p.sum())/n for p in P])
            A=infer_fit(Y)
            errs.append(np.inf if A is None else np.max(abs(A-fix(B))))
        print('Two-start fit, shots',n,'trials',R,'median and p90',np.round(np.percentile(errs,[50,90]),7),'invalid',np.sum(np.isinf(errs)))
        assert np.median(errs)<.2
if __name__=='__main__':trials()
