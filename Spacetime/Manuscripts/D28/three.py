"""D28. Repeated-turn sums from Bell tensor contractions, rational arithmetic."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def word(m, choices):
    # u=0, x=1, v=2. The other m-1 intermediates start at 3.
    slots = list(range(m+2))
    for j in choices:
        for p,q in ((0,1), (1,2), (2,j), (j,0)):
            slots[p],slots[q]=slots[q],slots[p]
    assert slots[0] == 0
    return tuple(i-1 for i in slots[1:])  # zero-based final→initial


def joint(a,b,score):
    # Trace all slots, with optional Bell projector for input v=1 → output x=0.
    n=len(a)
    label=list(range(2*n))
    def eq(i,j):
        l,r=label[i],label[j]
        label[:]=[l if t==r else t for t in label]
    for i in range(n):
        if not score or i != 1: eq(i,i+n)
        if not score or i != 0: eq(a[i],b[i]+n)
    if score:
        eq(1,a[0])
        eq(1+n,b[0]+n)
    return Q(4)**(len(set(label))-n-int(score))


def tally(m,k):
    labels=[1]+list(range(3,m+2))
    perms=Counter(word(m,choices) for choices in product(labels,repeat=k))
    def mass(score):
        return sum(joint(a,b,score)*na*nb for a,na in perms.items() for b,nb in perms.items())
    return mass(False),mass(True)


def common(k):
    c=(2**k+[ -1,1,2,1,-1,-2 ][k%6])//3
    assert c == sum(comb(k,i) for i in range(1,k+1,3))
    return Q(6*4**k+10,16),Q(4**k+15*c*c,16)

def check():
    raw={}
    for k in range(1,4):
        print('n m mass Bell margin F')
        for m in range(1,5):
            d,b=raw[k,m]=tally(m,k)
            print(k,m,d,b,2*b-d,b/d)
            if m==2: assert (d,b)==common(k)
        for label,m,s in [('cubic',2,4),('glued',3,2)]:
            d,b=raw[k,m]
            f=(s*b+Q(5-s,16))/(s*d+(5-s))
            print(label,k,f)
            assert f == {'cubic':(Q(77,152),Q(61,88),Q(797,1592)),
                         'glued':(Q(27,52),Q(101,160),Q(1993,5248))}[label][k-1]
    assert [64*(2*raw[3,m][1]-raw[3,m][0]) for m in range(1,5)]==[-56,16,-1809,-7616]
    for k in range(1,10):
        d,b=tally(2,k)
        assert (d,b)==common(k)
        assert (2*b>d)==(k<=3)
    assert Q(5,3)*Q(17,16)**2<2
    net=Q(7,9)-Q(48,1825)
    assert net>Q(3,4)
    print('clean degree fraction lower',net,'above 3/4 by',net-Q(3,4))
    count=0
    for l in range(1,64):
        for t in range(l+1):
            for h in range(l-t+1):
                for s in range(l-h-t+1):
                    r=l-t-h-s
                    if 16*s<=56*r+1809*t+7616*h:
                        continue
                    count+=1
                    assert 9*s>7*l and 1825*(t+h)<16*l
                    assert l>5 or t+h==0
    print('profiles passed, L≤63',count)
    print('PASS')

if __name__=='__main__':
    check()
