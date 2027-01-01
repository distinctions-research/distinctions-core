"""Complete cuts in many legal orders. Count actual endings and whole-state recurrence."""
from random import Random
from service import contact,contacts,new
from order import bad
from collections import Counter
def period(z,rng):
    w,s,a,c=z
    n=len(w);m=n//2
    def ends(letter):
        b=[x for x,l in zip(a,w) if l==letter]
        return sum(x!=b[i-1] for i,x in enumerate(b))
    p=ends("1");q=ends("0")
    assert not bad(w) and w.count('1')==m
    count=0;rep=0;flips=0;start=z
    for _ in range(2):
        left=[m]*n
        for t in range(m*n):
            i=rng.choice([i for i in contacts(z[0]) if left[i]])
            left[i]-=1
            out,f=contact(z,i)
            if all(f):count+=1
            if z[3]!=out[3]:flips+=1
            z=out
        assert z[:3]==start[:3]
        rep+=1
        assert count==rep*2*p*q
    assert z==start
    return count,flips
if __name__=='__main__':
    rng=Random(89)
    for n in [8,12,16,24,32]:
        results=[]
        for trial in range(40):
            w=''.join(rng.choice(['01','10']) for i in range(n//2))
            z=new(w,rng)
            for i in range(n):z,_=contact(z,rng.choice(contacts(z[0])))
            results.append(period(z,rng))
        print(n,40*n*n,'services; closures and effective swaps',*map(sum,zip(*results)))

