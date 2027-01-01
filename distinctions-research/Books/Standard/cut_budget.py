"""Prefix-dependent optimal binary tests on random noncommuting cut states."""
import numpy as np
from scipy.special import xlogy
from scipy.stats import binom
def entropy(x):
    lam=np.linalg.eigvalsh(x).clip(0)
    return -xlogy(lam,lam).sum(axis=-1)
def test():
    rng=np.random.default_rng(83)
    for n in [4,8,10]:
        for d in [2,4,7]:
            r=rng.normal(size=(2**n,d,2))+1j*rng.normal(size=(2**n,d,2))
            states=r@r.conj().transpose(0,2,1)
            states/=states.trace(axis1=1,axis2=2).real[:,None,None]
            weights=rng.exponential(size=len(states));weights/=weights.sum()
            bottom=weights@entropy(states);cost=0
            for j in range(n):
                contrast=abs(np.linalg.eigvalsh(states[::2]-states[1::2])).sum(axis=1)/2
                nextw=weights[::2]+weights[1::2]
                cost+=np.dot(2*weights[::2]*weights[1::2]/nextw,contrast**2)
                avg=states*weights[:,None,None]
                states=(avg[::2]+avg[1::2])/nextw[:,None,None];weights=nextw
            chi=entropy(states[0])-bottom
            assert cost<=chi+1e-12 and chi<=np.log(d)+1e-12
            print('Cuts N=%d d=%d cost=%.5g information=%.5g'%(n,d,cost,chi))
    for n in [101,1001,10001]:
        c=binom.pmf((n-1)//2,n-1,.5)
        assert abs(n*c*c-2/np.pi)<.005
        print('Majority N=%d, N times squared contrast %.5f'%(n,n*c*c))
if __name__=='__main__':test()
