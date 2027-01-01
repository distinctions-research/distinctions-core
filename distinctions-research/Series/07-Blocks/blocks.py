"""Checks for separate and pooled reads. All vectors are little-endian bit masks."""
from itertools import combinations, product, permutations
from collections import Counter
from math import prod, comb
from fractions import Fraction
from random import Random

def op(A,x):
    return sum(((a&x).bit_count()%2)<<i for i,a in enumerate(A))
def rank(A):
    t={}
    for x in A:
        while x and x.bit_length() in t:x^=t[x.bit_length()]
        if x:t[x.bit_length()]=x
    return len(t)
def cut(A,I,U):
    return rank(x&U for j,x in enumerate(A) if I>>j&1)
def conjugate(d,r):
    a=[(2<<(i//2*2)) if not i%2 else (3<<(i//2*2)) for i in range(d)]
    for _ in range(d*5):
        i,j=r.sample(range(d),2)
        a[i]^=a[j]
        a=[x^((x>>i&1)<<j) for x in a]
    return a
def small():
    J=[15,7,13,11]
    assert cut(J,12,3)==2
    hist=Counter(rank(x^(j&1<<i) for i,x in enumerate(J)) for j in range(16))
    assert hist=={4:9,3:7}
    best=0
    for slope,bias in product(range(16),repeat=2):
        T=[(op(J,x)^(x&slope)^bias).bit_count() for x in range(16)]
        best=max(best,T.count(0))
    assert best==2
    assert all(cut(J,s,15^s)==2 for s in range(16) if s.bit_count()==2)
    hist2=Counter()
    for x,y in product(range(16),repeat=2):
        M=op(J,x)^y
        assert M^y==op(J,x)
        assert op(J,M)^M^x^y==op(J,y)
        hist2[(op(J,x)^y).bit_count()+(op(J,y)^x^y).bit_count()]+=1
    assert hist2=={0:16,3:48,4:112,5:64,7:16}
    assert [sum(v*comb(8-i,k) for i,v in hist2.items()) for k in range(9)]==[256,1024,1792,1888,1472,944,448,128,16]
    print("Pair prediction error histogram",dict(sorted(hist2.items())))
    print("4 rows, diagonal rank histogram",dict(hist),"max exact agreements",best,"/16. All 256 paired inputs decoded.")
    for t in (Fraction(i,20) for i in range(21)):
        # Exhaustive optimization of weighted distortion.
        val=max(sum(t**(op(J,x)^(x&a)^b).bit_count() for x in range(16))
                for a,b in product(range(16),repeat=2))
        assert val==2+2*t+6*t**2+6*t**3
    print("Separate-read generating polynomial verified at 21 rational points.")
    return J
def cut_check(J):
    # Unbalanced ownership in each task. Test the ordered elimination
    # decoder by reconstructing pivot bits from their requested outputs.
    d=len(J)
    def plan(wiring,order):
        R=0
        for i in order:
            U=sum(1<<j for j,x in enumerate(wiring) if not R>>x&1)
            if R.bit_count()+1>U.bit_count()-wiring.count(i):break
            R|=1<<i
        U=sum(1<<j for j,x in enumerate(wiring) if not R>>x&1)
        T=0
        for j in range(d):
            if U>>j&1 and cut(J,R,T|1<<j)>T.bit_count():T|=1<<j
        assert cut(J,R,T)==cut(J,R,U)
        return R,T
    n=0
    for W in product(range(d),repeat=d):
        for O in permutations(range(d)):
            S,T=plan(W,O)
            R,V=plan(W,O[::-1])
            assert S.bit_count()+R.bit_count()>=d-1
            info={(x&~T,op(J,x)&S) for x in range(1<<d)}
            assert len(info)==1<<d
            n+=1
    print(n,"ownership/order pairs, reversal and cut reconstruction passed.")
def frames():
    # Enumerate all order-three matrices in dimension 4 and compare
    # the conditional count of independent pairs to the formula.
    d=4
    good=[]
    for J in product(range(16),repeat=4):
        if all(op(J,op(J,1<<i))==op(J,1<<i)^(1<<i) for i in range(d)):good.append(J)
    assert len(good)==112
    for k in [1,2]:
        X=[1<<i for i in range(k)]
        hist=Counter(tuple(op(J,x) for x in X) for J in good)
        independent={Y for Y in product(range(16),repeat=k) if rank(X+list(Y))==2*k}
        assert all(hist[Y]*prod(16-2**(2*i+1) for i in range(k))==len(good) for Y in independent)
        print("J matrices",len(good),"k",k,"independent completions",len(independent))
    rng=Random(817)
    for d in range(2,34,2):
        J=conjugate(d,rng)
        for i in range(d):
            x=1<<i
            assert op(J,op(J,x))==op(J,x)^x
        for _ in range(512):
            x=rng.getrandbits(d);y=rng.getrandbits(d)
            M=op(J,x)^y
            assert op(J,M)^M^x^y==op(J,y)
    print("8192 further checks of the two-copy formula through dimension 32.")
if __name__=="__main__":
    J=small()
    cut_check(J)
    frames()
