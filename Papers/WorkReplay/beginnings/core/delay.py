"""Limiting two-boundary contact experiment.
Draw the embedded returns using their explicit tail. The estimator
is for the mean number of excursions. Time itself has infinite mean."""
from random import Random
from math import pi,sqrt
def main():
    rng=Random(2017)
    trials=200000
    bins=[0,1,3,7,15,31,63]
    tot=tot2=0
    surv=[0]*len(bins)
    for _ in range(trials):
        x=n=0;gates={}
        while True:
            if x not in gates:gates[x]=rng.getrandbits(1)
            if gates[x] and rng.randrange(3)==0:break
            u=1-rng.random()
            jump=int(1/(pi*u)+.5)
            x+=jump if rng.getrandbits(1) else -jump
            n+=1
        tot+=n;tot2+=n*n
        for i,k in enumerate(bins):surv[i]+=n>k
    print('Independent trials',trials,'excursions',tot,'sum of squares',tot2)
    m=tot/trials
    print('Mean excursions %.6f standard error %.6f tail coefficient estimate %.6f'%(m,sqrt((tot2/trials-m*m)/(trials-1)),m/sqrt(2*pi)))
    print('Thresholds',*bins)
    print('Counts strictly above threshold',*surv)
    import numpy as np
    x=np.pi*(np.arange(100000)+.5)/100000
    for k in range(51):
        p=np.mean(np.cos(k*x)*(1-np.sin(x/2)))
        q=1-2/pi if k==0 else 2/pi/(4*k*k-1)
        assert abs(p-q)<1e-10
    print('51 transform checks passed')
if __name__=='__main__':main()
