"""An independent finite witness for the two-observer timing extension.

A gap after visit t hides both flags through the answer at t+1.
At the next good contact both flags from each sender are available,
the old one as well as the current one. No correctness reports exist.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import ceil

UNKNOWN=-1
def toggle(estimate,flag):
    return estimate if estimate==UNKNOWN else estimate^flag

@lru_cache(None)
def job(real,belief,quiet=False):
    """Return (new private estimate before external toggle, emitted flag, loss)."""
    assert belief in (UNKNOWN,0,1)
    opposite=quiet or belief==UNKNOWN
    possibilities=set()
    for letter,hit in product((0,1),(-1,0,1)):
        first=real if hit==0 else letter
        second=real if hit==1 else letter^opposite
        # Choose the return rule entirely on the received pair and local state.
        if opposite:
            answer=first
            after=first if first==second else belief
            flag=0
        else:
            answer=first if first==second else 1-belief
            after=belief
            flag=int((first,second)==(1,0))
        possibilities.add((after,flag,int(answer!=letter)))
    return tuple(sorted(possibilities))

@lru_cache(None)
def block(state,policy):
    """Expand one normal visit or an entire two-visit gap. Both old and new
    flags arrive strictly after the second answer in a gap.
    """
    a,b,x,y=state
    assert x in (a,UNKNOWN) and y in (b,UNKNOWN)
    out=set()
    for (u,q,i),(v,r,j) in product(job(a,x,policy=='left'),job(b,y,policy=='right')):
        a1,b1=a^r,b^q
        if policy in ('normal','launch'):
            if policy=='launch':
                assert q==r==0 and x==y==UNKNOWN
                q=r=0
            out.add(((a1,b1,toggle(u,r),toggle(v,q)),i,j,0))
            continue
        if policy=='compare':
            gr=q
            gq=1^r
            assert (gr==r)+(gq==q)==1
        elif policy=='left':
            assert q==0
            gr=gq=0
        else:
            assert policy=='right' and r==0
            gr=gq=0
        # The next law is hidden even if it differs from the guess.
        for (u2,s,i2),(v2,t,j2) in product(job(a1,toggle(u,gr)),job(b1,toggle(v,gq))):
            # A discovery on visit two is already current. A carried estimate
            # is rebuilt from its saved pre-guess value and the late bit.
            ax=toggle(u2 if u==UNKNOWN else u^r,t)
            by=toggle(v2 if v==UNKNOWN else v^q,s)
            assert ax in (a1^t,UNKNOWN) and by in (b1^s,UNKNOWN)
            out.add(((a1^t,b1^s,ax,by),i+i2,j+j2,int(policy=='compare' and gr!=r)))
    return out

def step(states,what,phase=0):
    reached=set()
    for state,left,right,charged in states:
        if what=='outage':
            choice=('left' if charged==0 else 'right') if phase==2 and charged!=1 else 'compare'
        else:choice=what
        for nxt,i,j,due in block(state,choice):
            debt=charged
            if what=='outage':
                debt=0 if phase==2 else charged+due
            reached.add((nxt,left+i,right+j,debt))
    return frozenset(reached)

def initial(hidden):
    if hidden:return frozenset(((a,b,UNKNOWN,UNKNOWN),0,0,0) for a,b in product((0,1),repeat=2))
    return frozenset([((0,0,0,0),0,0,0)])

def worst(states):
    return max(max(i,j) for _,i,j,_ in states)

def value(n,holes,hidden=True):
    holes=set(holes)
    assert all(0<i<n and i+1 not in holes for i in holes)
    states=initial(hidden)
    pos=1
    count=0
    while pos<=n:
        if hidden and pos==1 and pos in holes:
            states=step(states,'launch')
            pos+=1
        elif pos in holes:
            states=step(states,'outage',count%3)
            count+=1
            pos+=2
        else:
            states=step(states,'normal')
            pos+=1
    return worst(states)

def schedules(n,first=1):
    yield ()
    for i in range(first,n):
        for suffix in schedules(n,i+2):yield (i,)+suffix

@lru_cache(None)
def abstract_budget(a,b):
    """Max blocks one could possibly meet in the relaxed charging game."""
    if min(a,b)<0:return -10**6
    return max(0,1+max(abstract_budget(a-1,b-1),abstract_budget(a-2,b),
                        abstract_budget(a,b-2),min(abstract_budget(a-1,b),abstract_budget(a,b-1))))

def selftest():
    for a,b in product(range(81),repeat=2):
        assert abstract_budget(a,b)==(a+b+min(a,b))//2
    hist=Counter()
    for n in range(1,14):
        for gaps in schedules(n):
            for unknown in (False,True):
                count=len(gaps)-int(unknown and 1 in gaps)
                got=value(n,gaps,unknown)
                ideal=int(unknown)+ceil(2*count/3)
                assert got==ideal,(n,gaps,unknown,got,ideal)
                hist[n,unknown]+=1
    print('Relaxed budget states',81**2,'calendars including both launches',sum(hist.values()))
    for n in [3,5,8,13]:
        values=[value(n,[j]) for j in range(1,n)]
        assert values==[1]+[2]*(n-2)
        print(f'{n} visits, single missed edge in date order',values)
    # Known launch. A final trio can be settled without a future packet.
    states=initial(False)
    seq=[]
    for i in range(18):
        states=step(states,'outage',i%3)
        seq.append(worst(states))
        assert seq[-1]==ceil(2*(i+1)/3)
    print('Successive disjoint missed contacts from known supplies',seq)
if __name__=='__main__':selftest()
