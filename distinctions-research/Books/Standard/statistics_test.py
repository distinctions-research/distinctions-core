"""Costs of calibration. Randomized launch settings independent of the history."""
from passive import *
def run():
    rng=np.random.default_rng(451)
    B=example()
    n=3; m=4
    X=[spectral(shift(B,b),n) for b in [0,.25,-.25]]
    # m four equally likely banks, lags 0 through 3. Lag 0 is a direct output.
    def sample(C,N):
        p=np.stack([C[0]+C,C[0]-C])/(2*m)
        Y=np.zeros_like(p)
        for j in range(n):
            q=np.maximum(p[:,:,:,j].flatten(),0)
            Y[:,:,:,j]=rng.multinomial(N,q/q.sum()).reshape(2,m,n)
        return m*(Y[0]-Y[1])/N
    for N in [10000,1000000,100000000]:
        errs=[]
        for trial in range(200):
            with np.errstate(invalid='ignore',divide='ignore'):
                try:
                    F=inverse([sample(S,N) for S in X])
                    e=np.max(abs(F-gauge(B)))
                except np.linalg.LinAlgError:
                    e=np.inf
            errs.append(e if np.isfinite(e) else np.inf)
        print('shots per setting/source',N,'median/max entry error and 90th percentile',np.round(np.sort(errs)[[99,179]],6),'invalid',np.sum(np.isinf(errs)))
if __name__=='__main__':run()
