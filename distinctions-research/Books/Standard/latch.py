"""Coherently copy each record at a different time, including back reaction."""
import numpy as np
from scipy.sparse.linalg import expm_multiply
from passive import example,physical
from ellipse import observations
def test():
    B=example(); n=len(B);c=.375
    target=observations(B,c)[1,:,1]
    for t0 in [6,12,24,48]:
        L=5*t0+12
        H,zone=physical(B,1,None,L,4,L-4,np.sqrt(1-c),True)
        # The first 3 blank registers have three levels per site, including blank.
        y=np.zeros((H.shape[0],1),complex);y[1,0]=1
        def advance(x,dt):return expm_multiply((-1j*dt)*H,x)
        x=y.copy()
        def write(i,state):
            ns=len(state[0]); result=np.zeros((len(state),3*ns),complex)
            result[:,:ns]=state
            for j,r in enumerate(zone[i][:2]):
                result[r,:ns]=0;result[r,(j+1)*ns:(j+2)*ns]=state[r]
            return result
        t=0
        for i,a in enumerate([1.,1.45,2.]):
            x=write(i,advance(x,a*t0-t));t=a*t0
        y=advance(y,2*t0)
        signs=np.array([[np.linalg.norm(y[r])**2 for r in z[:2]] for z in zone])
        measured=signs[:,0]-signs[:,1]; blank=1-signs.sum()
        assert abs(measured.sum()-B[1,1]/2)<blank+1e-10
        for i in range(n):y=write(i,y)
        assert abs(np.linalg.norm(y)-1)<1e-10 and abs(np.linalg.norm(x)-1)<1e-10
        diff=np.linalg.norm(x-y)
        print('Window %d..%d, joint vector error %.7g, outward lag error %.7g, blank %.6g'%(t0,2*t0,diff,np.max(abs(measured-target)),blank))
    assert diff<.05 and np.max(abs(measured-target))<.001
if __name__=='__main__':np.random.seed(42);test()
