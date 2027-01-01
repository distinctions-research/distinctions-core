"""Layer counts, equilibrium fluxes, and the smallest bilateral operation."""
from itertools import product
from math import comb,log2
from fractions import Fraction as R
from cells import metrics
def C(n,k):
    return comb(n,k) if n>=k>=0 else 0
def shape(N,k):return 4*C(N,4*k)*2**k
def up(N,k):
    p=R(1,2) if k==1 else R(1,4)
    return p*k*R(C(N-6,4*k-2),C(N-1,4*k-1))
def down(N,k):
    if k==1:return R(0)
    p=R(1,4) if k==2 else R(1,8)
    return p*k*R(C(N-6,4*k-6),C(N-1,4*k-1))
def pivot(N,k):return k*R(C(N-4,4*k-4),C(N-1,4*k-1))
def count(N):
    K=range(1,N//4+1)
    A=[shape(N,k) for k in K];T=sum(A)
    for k in K:
        if k!=N//4:
            assert up(N,k)*A[k-1]==down(N,k+1)*A[k]
        if 1<k<N//4:assert A[k-1]**2>A[k-2]*A[k]
    mean=lambda f:float(sum(f(N,k)*A[k-1] for k in K)/T/N)
    if N in (10,14,18,34,66,130,258,514,1026):
        print(N,*['%.9f'%x for x in (mean(lambda n,k:k),mean(up),mean(down),mean(pivot),log2(T)/N)])
def gap_ok(w):
    # Any number of complete groups bracketed by neutral positions.
    if w[0] or w[-1]:return False
    z=[v for i,v in enumerate(w) if not i or w[i-1]!=v]
    return len(z)%4==1 and all(tuple(z[i:i+4]) in ((0,1,2,1),(0,-1,-2,-1)) for i in range(0,len(z)-1,4))
def admissible(y,u,v):
    if 0 not in y:return False
    left=y.index(0);right=y[::-1].index(0)
    return (all(x==u for x in y[:left]) and all(x==v for x in y[len(y)-right:]) and gap_ok(y[left:len(y)-right]))
def search():
    for r in range(3):
        for u,v in product((-1,1),repeat=2):
            target=r*(u+v)
            possibilities=[]
            for y in product(range(-2,3),repeat=2*r+1):
                if y[r] and 0 in y[:r] and 0 in y[r+1:] and sum(y)==target and admissible(y,u,v):possibilities.append(y)
            assert possibilities==([(0,u,2*u,u,0)] if r==2 and u==v else [])
            if r==2:print('contact signs',u,v,'allowed',possibilities)
    print('All radii 0 to 2, 13020 proposed interiors checked.')
if __name__=='__main__':
    search()
    print('N mean_groups/N births/N dissolutions/N pivots/N log2(words)/N')
    for n in list(range(10,260,4))+[514,1026]:count(n)
    a=2**.25;p=a/(1+a)
    print('limiting rates',*['%.9f'%x for x in (p/4,p*p*(1-p)**4/16,p**6/32,p**4/4,log2(1+a))])
