"""Independent high-precision test of the spectral prediction on a triangle.
Requires mpmath. Run with python3 triangle_check.py. No external data.
"""
from mpmath import mp
mp.dps = 230

def triangle(tau, eps):
    # Parameter s is the total squared half-distance on the two path edges.
    # Solve for log(s), which can be hundreds of units below zero.
    def derivative_sign(t):
        return mp.log(2*tau) + (1+2*eps)*mp.log1p(-mp.exp(t)) - eps*(t-mp.log(2))
    low, high = mp.mpf(-1), mp.mpf(0)
    while derivative_sign(low) < 0: low *= 2
    for _ in range(420):
        mid=(low+high)/2
        if derivative_sign(mid)>0: low=mid
        else: high=mid
    s = mp.exp((low+high)/2)
    # Evaluate the original scalar objective, avoiding cancellation.
    gain = -tau*mp.expm1((2+2*eps)*mp.log1p(-s))-2*(s/2)**(1+eps)
    assert gain > 0
    return s,gain

if __name__=='__main__':
    for tau in [mp.mpf(1)/3, mp.mpf(1)/2, mp.mpf(1)]:
        print('closing weight',mp.nstr(tau,10))
        print('p-2 | s | gain | leading term | gain / leading')
        for e in [1,2,3,4,5,7,10,15,20]:
            eps=mp.mpf(10)**(-e)
            s,g=triangle(tau,eps)
            lam=2*tau
            if lam<1:
                target=2*eps*lam**(1+1/eps)
            elif lam==1:
                target=mp.mpf(1)/2*eps**2*mp.log(1/eps)**2
            else:
                target=tau*(1-1/(2*tau))**2
            print(' | '.join(mp.nstr(x,9) for x in [2*eps,s,g,target,g/target]))
        if lam==1: assert mp.mpf('.80')< g/target <1
        else: assert abs(g/target-1)<mp.mpf('1e-15')
