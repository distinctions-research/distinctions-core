"""Extract old permission, target and winding from actual packet movements."""
from itertools import product
from random import Random
from collections import Counter
import cells
from packet import slot,move,decoded
from meeting import verdict
from lift import table,center,inner,checksum,adjust
def raw(st,i):
    k=slot(st,i,5);a=5*i+k
    m=(st[1]>>a)&1
    return m,st[3][a]
def state(st,i):
    m,h=raw(st,i)
    return 1-2*m,(1-2*m)*h%3
def bank(st,i):
    k=slot(st,i,5);m,_=raw(st,i)
    return (m+k)%2
def memory(st,i):
    return sum((st[4]>>(5*i+j))&1 for j in range(bank(st,i),5,2))%2
def value(st,i):
    e,c=state(st,i)
    low=int(e<0)+2*memory(st,i)
    return low+4*((c-low)%3)
def obs(a,p):
    e,c=a
    return e*(c-p)%3
def after(a,p):
    e,c=a
    return -e,(-c-p)%3
def adv(t,p):
    e,c=(-1)**t,t%3
    q=obs((e,c),p)
    return (t+e*(0,1,-1)[q] if q else t-3*e)%12
def signature(a):
    return next(t for t in range(6) if ((-1)**t,t%3)==a)
def test():
    A=list(product([1,-1],range(3)))
    signs={x:tuple(obs(x,p) for p in range(3)) for x in A}
    assert len(set(signs.values()))==6
    assert len({tuple(map(bool,v)) for v in signs.values()})==3
    for a in A:
        neighbors=[signature(after(a,p)) for p in range(3) if obs(a,p)]
        assert {((x-signature(a))%6) for x in neighbors}=={1,5}
        for p in range(3):
            assert after(after(a,p),p)==a
            assert obs(a,p)==obs(after(a,p),p)
            assert bool(obs(a,p))==(a[1]!=after(a,p)[1])
            for b in A:
                assert (signature(after(a,p))-signature(after(b,p)))%6==(signature(b)-signature(a))%6
    print("Permission classes 3, target classes 6, active neighbors +/-1, silent neighbor 3")
    rng=Random(456);C=Counter();design={};seen=set()
    for k in range(5):
        for m in range(2):
            x=cells.lifts((k-2,0,0,0,0),rng)
            while raw(x,0)[0]!=m:x=cells.lifts((k-2,0,0,0,0),rng)
            for t in product(range(3),repeat=5):
                for bits in (0,1,2,3):
                    a=(*x[:3],t+x[3][5:],(x[4]&~31)|bits)
                    for j in (k-1,k+1):
                        if not 0<=j<5:continue
                        p=t[j];q=verdict(a,min(k,j));r=move(a,0,k,j,5)
                        assert state(r,0)==after(state(a,0),p)
                        assert q==obs(state(a,0),p)
                        assert bank(a,0)==bank(r,0)
                        assert memory(a,0)^memory(r,0)==int(q==2)
                        assert value(r,0)==adv(value(a,0),p)
                        assert move(r,0,j,k,5)==a and decoded(a)==decoded(r)
                        flip=a[4]^r[4]
                        assert flip.bit_count()==int(q!=0)
                        if q:design[bank(a,0),flip.bit_length()-1]=int(q==2)
                        C[q]+=1;seen.add((value(a,0),p))
    assert len(seen)==36
    for parity in (0,1):
        assert [design[parity,j] for j in range(5)]==[int(j%2==parity) for j in range(5)]
        solutions=[f for f in product((0,1),repeat=5) if all(f[j]==design[parity,j] for j in range(5))]
        assert len(solutions)==1
    print("Old packet transitions",sum(C.values()),"by verdict",sorted(C.items()),"all 36 lifted actions")
    print("Unique bank masks for parity of negative targets",[''.join(str(design[i,k]) for k in range(5)) for i in range(2)])
    null=0
    for t in range(12):
        x=t
        for k in range(6):
            p=next(p for p in range(3) if adv(x,p)==(x+1)%12)
            x=adv(x,p)
        assert (x-t)%12==6
        null+=1
    print(null,"abstract six-step loops reverse the parity bit")
if __name__=='__main__':test()
