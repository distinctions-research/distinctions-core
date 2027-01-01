"""Projected chain and its physical lift. Positions are only used for offers
and verification. Rates of each live operator are one. Every test is local."""
from ring_packet import init,decoded,move,slot,alphabet
from ring_meeting import step
from random import Random
from itertools import product
book=alphabet(1,1)
def sign(a):return (a>0)-(a<0)
def winners(st):
    return tuple(slot(st,i,5)-2 for i in range(len(st[2])//5))
def rep(st,i):
    a=slot(st,i,5)
    v=move(st,i,a,2,5)[4]
    return ((v>>(5*i))^(v>>(5*i+4)))&1
def project(st):return winners(st),tuple(rep(st,i) for i in range(len(st[2])//5))
def view(w,i,r):
    return tuple(w[(i+j)%len(w)] for j in range(-r,r+1))
def metrics(w):
    M=sum(map(sign,w))
    Q=sum(w)
    D=sum(sign(x) for i,x in enumerate(w) if x and w[i-1]==0)
    K=sum(bool(x and w[i-1]==0) for i,x in enumerate(w))
    return M,Q,D,K
def offer(w,i,kind):
    # Returns requested slot changes, witness position (or -1), and signed P,F.
    n=len(w)
    l,c,r=view(w,i,1)
    if kind=='T':
        if l==r or c not in (l,r):return
        dest=l+r-c
        flag=(abs(w[i-2])==2)^(abs(w[(i+2)%n])==2)
        return {i:dest},i if flag and not l*r else -1,0,0
    if kind=='P':
        if abs(c)!=2 or c!=2*l or l!=r or w[i-2] or w[(i+2)%n]:return
        return {(i+d)%n:-w[(i+d)%n] for d in (-1,0,1)},-1,-l,0
    a,b,u,o,v,e,g=view(w,i,3)
    if abs(a)!=1 or a!=g or u!=v or u!=a:return
    if o==0 and b==e==a:
        return {(i-2)%n:0,i:2*a,(i+2)%n:0},-1,0,-a
    if b==e==0 and o==2*a:
        return {(i-2)%n:a,i:0,(i+2)%n:a},-1,0,a
def apply(state,i,kind,physical=False):
    w,z=project(state) if physical else state
    i%=len(w)
    if kind=='F' and z[i-1]!=z[(i+1)%len(w)]:return state,0,0
    trial=offer(w,i,kind)
    if not trial:return state,0,0
    edits,h,P,F=trial
    if physical:
        for j,x in edits.items():state=move(state,j,w[j]+2,x+2,5)
        if h>=0:
            edge=4 if w[h]+edits[h]>0 else 0
            state=(*state[:4],state[4]^(1<<(5*h+edge)))
        return state,P,F
    q=list(w);y=list(z)
    for j,x in edits.items():q[j]=x
    if h>=0:y[h]^=1
    return (tuple(q),tuple(y)),P,F
def legal(w):
    n=len(w)
    if 0 not in w or not any(w):return False
    i=w.index(0)
    q=w[i:]+w[:i]
    small=[x for j,x in enumerate(q) if j==0 or x!=q[j-1]]
    if small[-1]==0:small.pop()
    return len(small)%4==0 and all(tuple(small[j:j+4]) in ((0,1,2,1),(0,-1,-2,-1)) for j in range(0,len(small),4))
def lifts(w,rng,desired=None):
    st=init([i+2 for i in w],5,rng)
    if desired is not None:
        for i,v in enumerate(desired):
            if v!=rep(st,i):st=(*st[:4],st[4]^(1<<(5*i)))
    return st
def path(st,ops,record=False):
    orig=decoded(st)
    total=[0,0]
    for i,k in ops:
        x=project(st)
        nxt,p,f=apply(st,i,k,True)
        assert nxt!=st,(i,k,x)
        y=project(nxt)
        assert (y,p,f)==apply(x,i,k)
        assert legal(y[0]) and decoded(nxt)==orig
        assert apply(nxt,i,k,True)==(st,-p,-f)
        M,Q,D,K=metrics(x[0]);m,q,d,j=metrics(y[0])
        assert d-D==2*p-f
        if f:assert f==m-M and q==Q and abs(j-K)==1
        if p:assert m-M==6*p and q-Q==8*p and j==K
        total[0]+=p;total[1]+=f
        if record:print(k,i,p,f,d,j)
        st=nxt
    return st,tuple(total)
def test():
    rng=Random(420)
    w=(0,1,2,1,1,1,0,1,1,1,2,1,0,0)
    cycle=[(6,'F'),(2,'P'),(6,'P'),(10,'P'),(6,'F'),(5,'T'),(4,'T'),(7,'T'),(8,'T'),(2,'P'),(10,'P'),(4,'T'),(5,'T'),(8,'T'),(7,'T')]
    for a in (-1,1):
        for j in range(32):
            st=lifts(tuple(a*i for i in w),rng,[j%2]*len(w))
            v,counts=path(st,cycle)
            assert counts==(-a,-2*a) and project(st)==project(v)
            u,counts2=path(v,cycle)
            assert st==u and counts2==counts
            assert path(st,cycle[::-1])[1]==(a,2*a)
    print('64 physical loops with both signs. 15 calls return the projection, 30 restore every bit.')
    # Same material, different order of two offers.
    u=(0,1,2,2,1,0,0,1,1,1,2,1,0,0)
    for _ in range(32):
        st=lifts(u,rng,[0]*len(u))
        a,_=path(st,[(5,'T'),(3,'T')])
        b,_=path(st,[(3,'T'),(5,'T')])
        assert a[:4]==b[:4] and a[4]^b[4]==1<<(5*5+4)
        assert project(a)[1][5]!=project(b)[1][5]
        assert apply(a,6,'F',True)[2]==0
        assert path(b,[(6,'F')])[1]==(0,-1)
    print('32 order comparisons. Only one work bit differs. Exactly one history creates a group.')
    st=lifts(w,rng)
    calls=[];types=[0,0,0];orig=st
    for _ in range(2300):
        w,z=project(st)
        possible=[(i,k) for i in range(len(w)) for k in 'TPF' if offer(w,i,k) and (k!='F' or z[i-1]==z[(i+1)%len(w)])]
        op=rng.choice(possible);calls.append(op)
        types['TPF'.index(op[1])]+=1
        st,_=path(st,[op])
    assert path(st,calls[::-1])[0]==orig
    print('2300 additional live calls and full reversal. Front, pivot, collision',*types)
if __name__=='__main__':test()
