"""A passive three-state counter and a replenished comparison.

Use the exact rational invariant law for the reset experiment. The
transient Fourier evaluation is checked by the independent Poisson
jump expansion. The process jumps clockwise at rate 3 and back at 1.
"""
from fractions import Fraction as F
from math import exp, sqrt, sin


def total_variation(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))/2


def transient(t, plus):
    prob=exp(-4*t)
    acc=[0.0]*3
    dist=[1.0,0.0,0.0]
    for k in range(256):
        acc=[x+prob*y for x,y in zip(acc,dist)]
        dist=[plus*dist[i-1]+(1-plus)*dist[(i+1)%3] for i in range(3)]
        prob*=4*t/(k+1)
    assert abs(sum(acc)-1)<1e-13
    return acc


def reset_law(rate, cw, ccw):
    r=rate+cw+ccw
    z=[r*r-cw*ccw,r*cw+ccw*ccw,r*ccw+cw*cw]
    p=[F(k,sum(z)) for k in z]
    assert sum(p)==1
    for i in range(3):
        assert r*p[i]==cw*p[i-1]+ccw*p[(i+1)%3]+rate*(i==0)
    return p


def verify():
    if not __debug__:
        raise ValueError('Assertions required')
    for t in [0,.05,.1,.2,.5,1,2,5,10]:
        obs=total_variation(transient(t,.75),transient(t,.25))
        assert abs(obs-2/sqrt(3)*exp(-6*t)*abs(sin(sqrt(3)*t)))<2e-14
    for r in [0,1,2,5,7,10,20,100]:
        d=total_variation(reset_law(r,3,1),reset_law(r,1,3))
        assert d==F(2*r,r*r+12*r+39)
    assert total_variation(reset_law(1,3,1),reset_law(1,1,3))==F(1,26)
    return "Passive counter verified at 9 ages. Reset TV at rate one = 1/26 exactly."


if __name__=="__main__":
    print(verify())
