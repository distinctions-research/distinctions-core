"""Collision audit. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb,exp,log
from collections import defaultdict

def gate(x,q,pi):
    r=len(pi)//2
    u=x.bit_count()
    if u==r:
        y=sum((1<<pi[i]) for i in range(len(pi)) if not x&(1<<i))
    elif u==r+1:
        y=sum((1<<i) for i in range(len(pi)) if not x&(1<<pi[i]))
    else:
        y=x
    return y,q^x^y,y.bit_count()-u

def check_gate(k):
    n=active=0
    for pi in permutations(range(k)):
        for x in range(1<<k):
            q=x^(x>>1)
            y,v,s=gate(x,q,pi)
            assert gate(y,v,pi)==(x,q,-s) and v^y==q^x
            if s:
                assert v!=q
                active+=1
            n+=1
    print('Arity',k,'involution checks',n,'active',active)

def arms(k):
    r=k//2
    return [F(r+1,k)]*r+[F(r,k)]*(r+1)

def two(ps):
    p0,p1=1,0
    for x in ps:
        p0,p1=p0*(1-x),p1*(1-x)+p0*x
    return 1-p0-p1

def recur(k,z):
    return two([p*z for p in arms(k)])

def small():
    for k in [3,5]:
        coef=[]
        for j in range(1,k+1):
            q=sum(two(p) for p in combinations(arms(k),j))/comb(k,j)
            coef.append(F(k,j)*q)
        print('Bernstein coefficients k=%d'%k, *(str(c) for c in coef))
        assert max(coef)<1
    L=F(1,2)
    assert recur(7,L)>L and two([F(2,9)]*9)>L
    print('k=7 half test',recur(7,L),'k>=9 lower test',two([F(2,9)]*9))
    print('Arity / active fraction / random-arm preservation / two-sided depth-limit fraction among active')
    for k in (3,5,7,9,11,15,21,51,101):
        z=1.
        for _ in range(130):
            z=max(0.,recur(k,z))
        if k==7:
            lo=F(int(z*10**8),10**8)
            hi=lo+F(1,10**8)
            assert recur(k,lo)>lo and recur(k,hi)<hi and lo>F(4,5)
            print('7-arm fixed point bracket',float(lo),float(hi))
        print('%3d  %.9f  %.9f  %.9f' % (k,2*comb(k,k//2)/2**k,sum(arms(k))/k,z*z))

def hyper(N,x,k):
    return [(i,comb(x,i)*comb(N-x,k-i)/comb(N,k))
        for i in range(max(0,k-N+x),min(x,k)+1)]

def transitions(m,k):
    r=k//2
    for a in range(k+1):
        for b in range(m-k+1):
            d=defaultdict(float)
            for j,p in hyper(m,k,k):
                for i,x in hyper(k,a,j):
                    for l,y in hyper(m-k,b,k-j):
                        if i+l in (r,r+1):
                            u=k-i-l
                            for g,v in hyper(k,u,j):
                                d[a-i+g,b-l+u-g]+=p*x*y*v
                        else:
                            d[a,b]+=p*x*y
            assert abs(sum(d.values())-1)<1e-10
            yield (a,b),list(d.items())

def contrast(m,k,t):
    # All labeled snapshots are exchangeable within the marked set and outside.
    # The signs at time zero leave opposite central shells on the marked set.
    r=k//2
    now={}
    for b in range(m-k+1):
        w=comb(m-k,b)/2**(m-k)
        now[r,b]=-w
        now[r+1,b]=w
    steps=dict(transitions(m,k))
    tau=t*m/k
    w=exp(-tau)
    state=defaultdict(float)
    for n in range(int(tau+16*(tau+1)**.5+40)):
        after=defaultdict(float)
        for s,p in now.items():
            state[s]+=w*p
            for z,q in steps[s]:
                after[z]+=p*q
        now=after
        w*=tau/(n+1)
    tv=sum(map(abs,state.values()))/2
    mean=sum((a+b-m/2)*p for (a,b),p in state.items())/2
    current=sum(p*sum((k-2*i)*q for i,q in hyper(m,a+b,k) if i in (r,r+1))
        for (a,b),p in state.items())*m/(2*k)
    assert 0<=mean<=.5000001 and current<=0
    return tv,mean-.5,current

def asymptote(k,t):
    r=k//2
    z=exp(-(2*comb(k,r)/2**k)*(1+1/k**2)*t)
    p=(1+z)/2
    return z*sum((comb(r,j)*p**j*(1-p)**(r-j))**2 for j in range(r+1))

if __name__=='__main__':
    for k in (3,5,7):
        check_gate(k)
    small()
    print('7-arm full population TV, integrated signed current, instantaneous signed current, limiting TV')
    for m in (14,35,70):
        for t in (1.,3.,6.):
            print('m=%d t=%g  %.8f %.8f %.8f %.8f' % (m,t,*contrast(m,7,t),asymptote(7,t)))
