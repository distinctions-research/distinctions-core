"""Use the original packets. The auxiliary truth table is offered on a local motif."""
from native import *
from closure import *
# Look for four independent, reversible front trades in a bounded window.
def sites(st,a,reserve=False):
    n=len(st[2])//5
    z=[]
    for d in range(2,21,2):
        i=(a+d)%n
        l,r=slot(st,(i-1)%n,5)-2,slot(st,(i+1)%n,5)-2
        if (not reserve or i%5!=4) and l*r>0 and l!=r and slot(st,i,5)-2 in (l,r):
            z.append(i)
            if len(z)==4:return tuple(z)
    return ()
def pick(st,a):
    return tuple(value(st,i) for i in sites(st,a))
def eligible(st,a):
    v=pick(st,a)
    return bool(v) and sum(v)%2==0
def install(st,a,desired,reserve=False):
    n=len(st[2])//5;t=sites(st,a,reserve)
    # Every change of a selected success position is an allowed old front.
    for i,x in zip(t,desired):
        k=slot(st,i,5);j=k if value(st,i)%2==x%2 else slot(st,i-1 if i else n-1,5)+slot(st,(i+1)%n,5)-k
        if j!=k:
            assert cells.offer(cells.winners(st),i,'T')[1]<0
            st=move(st,i,k,j,5)
        e,c=state(st,i)
        assert e==(-1)**x
        # adjust() is in the centered trit convention. e corrects the raw sign.
        delta=(x-c)*e*(-1)**j
        st=adjust(st,i,delta)
    # Restore each five-packet reference syndrome via the least unselected packet.
    D={}
    for i,x in zip(t,desired):
        if x//2%2==memory(st,i):continue
        j=1 if bank(st,i) else 2
        D[i]=1<<(j-1)
    for b in {i//5 for i in t}:
        s=0
        for i in t:
            if i//5==b:s^=D.get(i,0)
        D[5*b+4 if reserve else next(i for i in range(5*b,5*b+5) if i not in t)]=s
    mask=sum(z<<(5*i+1) for i,z in D.items())
    return (*st[:4],st[4]^mask)
def gate(st,a,sign=1):
    if not eligible(st,a):return st
    x=pick(st,a);y=fullturn(x)
    if sign<0:y=swap(y)
    return install(st,a,y)
def done(st):
    return decoded(st),tuple(table(st,i) for i in range(len(st[2])//5)),tuple(checksum(st,j) for j in range(len(st[2])//25)),cells.project(st)[1]
def initial(rng):
    st=cells.lifts((0,1,1,2,1,1,0,1,1,2,1,1)+(0,)*18,rng)
    for b in range(6):
        st=(*st[:4],st[4]^(checksum(st,b)<<(25*b+21)))
    assert cells.legal(cells.winners(st))
    return st
def trial():
    rng=Random(74);counts=Counter()
    for _ in range(192):
        st=initial(rng);i=rng.randrange(5);m=done(st)
        z=tuple(rng.randrange(12) for _ in range(4))
        if sum(z)%2:z=add(z,(0,0,0,1));z=tuple(k%12 for k in z)
        st=install(st,0,z);base=st
        for k in range(4):
            assert pick(st,0)==z and eligible(st,0) and cells.legal(cells.winners(st))
            assert m==done(st)
            y=gate(st,0)
            counts['used']+=1
            counts['moved']+=cells.winners(y)!=cells.winners(st)
            assert gate(y,0,-1)==st
            z=fullturn(z)
            st=y
        assert st==base
    print('Physical checks at fixed original answers, verdicts, witnesses and syndromes',sorted(counts.items()))
if __name__=='__main__':trial()
