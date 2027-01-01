"""Self-contained recurring service audit. Python 3 and NumPy.
The old packet functions below are carried from When the Encounter Is
Enough and How an Observer Travels, with module names disambiguated.
"""
from random import Random
from collections import Counter,defaultdict
from math import sqrt
import numpy as np
# legacy.py
def xbit(x,i):return (x>>i)&1
def active(x,v,n):return (x^v)^((1<<n)-1)
def word(a,b,c):return 4*a+2*b+c
def turn(z,x,back=False):
    u,w,d=z>>2,(z>>1)&1,z&1
    if back:
        a,b=d,w^d
        return word(b,a,u^d) if x else word(a,b,u^d)
    if x:u,w=w,u
    return word(u^d,w^u,u)
def G(y,mask,edges,n):
    # Controlled additions use the memory bit and affect the second bit only.
    for i in edges:
        j=(i+1)%n
        if xbit(mask,i) and xbit(mask,j):
            y[i]^=(y[j]&1)*2
            y[j]^=(y[i]&1)*2
def legacy_frame(x,v,Y,back=False):
    n=len(Y);mask=active(x,v,n)
    y=list(Y)
    if back:G(y,mask,range(n),n)
    for i in range(n):
        if xbit(mask,i):y[i]=turn(y[i],xbit(x,i),back)
    if not back:G(y,mask,range(n),n)
    return tuple(y)
def act(x,v,Y,e):
    """Public estimates, old evaluations, and at most four occupied work sites."""
    n=len(Y);f=(e+1)%n;c=active(x,v,n)
    if xbit(c,e)==xbit(c,f):return v,Y
    d=c^((1<<e)|(1<<f));y=list(Y)
    edges=((e-1)%n,e,f)
    G(y,c,edges,n)
    for i in e,f:y[i]=turn(y[i],xbit(x,i),bool(xbit(c,i)))
    G(y,d,edges,n)
    return v^c^d,tuple(y)
def rotate(s,n):return ((s<<1)&((1<<n)-1))|(s>>(n-1))
def read(r,s,n):
    p=rotate(s,n)
    return r^(p&s),r^(p|s)
def legacy_move(r,s,y,j):
    n=len(y);l=(j-1)%n;k=(j+1)%n
    a,b=xbit(s,l),xbit(s,k)
    if a==b:return r,s,y
    x,v=read(r,s,n)
    r1=r^(a<<j)^(b<<k)
    s1=s^(1<<j)
    v1,y1=act(x,v,y,j)
    assert (x,v1)==read(r1,s1,n)
    return r1,s1,y1
# meeting.py
def mix(S,p,h):
    e=1-2*S
    return (h+e*p)%3,(h-e*p)%3
def edge_step(state,j):
    r,s,y,t,b=state
    n=len(y);i=(j+1)%n
    L,S,R=(xbit(s,k) for k in ((j-1)%n,j,i))
    if L==R:return state
    P,H=(j,i) if L!=S else (i,j)
    h1,q=mix(S,t[P],t[H])
    t1=list(t);t1[H],t1[P]=t[P],h1
    k=j if L else i
    if q:b=b^(1<<(k if q==1 else i+j-k))
    return (*legacy_move(r,s,y,j),tuple(t1),b)
def verdict(state,j):
    # For inspection only. Exactly the expression in edge_step.
    _,s,y,t,_=state
    i=j+1;L,S,R=(xbit(s,k) for k in ((j-1)%len(y),j,i))
    if L==R:return None
    P,H=(j,i) if L!=S else (i,j)
    return mix(S,t[P],t[H])[1]
# packet.py
def slot(state,i,k):
    s=state[1];n=len(state[2])
    (u,)=tuple(j for j in range(k) if xbit(s,(k*i+j-1)%n)==xbit(s,(k*i+j)%n))
    return u
def move(state,i,start,end,k):
    sign=1 if start<end else -1
    for j in range(start,end,sign):state=edge_step(state,k*i+min(j,j+sign))
    return state
def init(positions,k,rng):
    n=k*len(positions);x=rng.getrandbits(n-1);x|=(x.bit_count()%2)<<(n-1)
    last=rng.getrandbits(1);s=0
    for j in range(n):
        last^=int(positions[j//k]!=j%k)
        s|=last<<j
    return x^(s&rotate(s,n)),s,tuple(rng.randrange(8) for _ in range(n)),tuple(rng.randrange(3) for _ in range(n)),rng.getrandbits(n)
def decoded(st):
    n=len(st[2]);x,v=read(*st[:2],n)
    return x,legacy_frame(x,v,st[2],True)
# lift.py
def table(st,i):
    st=move(st,i,slot(st,i,5),0,5)
    out=[]
    for j in range(4):
        out.append(verdict(st,5*i+j));st=move(st,i,j,j+1,5)
    return tuple(out)
def inner(st,i):
    return (move(st,i,slot(st,i,5),2,5)[4]>>(5*i+1))&7
def checksum(st,j):
    z=0
    for i in range(5):z^=inner(st,5*j+i)
    return z
# cells.py
def winners(st):
    return tuple(slot(st,i,5)-2 for i in range(len(st[2])//5))
def rep(st,i):
    a=slot(st,i,5)
    v=move(st,i,a,2,5)[4]
    return ((v>>(5*i))^(v>>(5*i+4)))&1
def project(st):return winners(st),tuple(rep(st,i) for i in range(len(st[2])//5))
def view(w,i,r):
    return tuple(w[(i+j)%len(w)] for j in range(-r,r+1))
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
# native.py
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
# carried.py
def skip(i):return i%5==4
def frame(st,i):
    assert not skip(i)
    w=inner(st,i)
    a,b=(w>>bank(st,i))&1,(w>>2)&1
    return (a,b,a^b)
def correct(x,m):
    return (x+6*m[(x+(-1)**x)%3])%12
def push(m,p):
    return tuple(m[(-u-p)%3]^(p!=u) for u in range(3))
def write(st,i,m):
    v=frame(st,i);b=bank(st,i)
    d=((m[0]^v[0])<<b)|((m[1]^v[1])<<2)
    if b:d|=(m[1]^v[1])
    mask=(d<<(5*i+1))^(d<<(25*(i//5)+21))
    return (*st[:4],st[4]^mask)
def cross(st,i,k,j):
    if skip(i):return move(st,i,k,j,5)
    direction=1 if k<j else -1
    for a in range(k,j,direction):
        p=st[3][5*i+a+direction]
        f=frame(st,i);x=correct(value(st,i),f)
        g=push(f,p)
        st=move(st,i,a,a+direction,5)
        y=value(st,i);st=write(st,i,g)
        assert value(st,i)==y and frame(st,i)==g
        constant=next(v for v in range(12) if v%4==1 and (v+p)%3==0)
        assert correct(y,g)==(constant+6-x)%12
    return st
def ordinary(st,i,kind):
    w,z=project(st);n=len(w)
    check,p,f=apply((w,z),i,kind)
    if check==(w,z):return st
    changes,h,_,_=offer(w,i,kind)
    for j,x in changes.items():st=cross(st,j,w[j]+2,x+2)
    if h>=0:
        edge=4 if w[h]+changes[h]>0 else 0
        st=(*st[:4],st[4]^(1<<(5*h+edge)))
    assert project(st)==check
    return st
# unified.py
def n(st,i):
    return move(st,i,slot(st,i,5),2,5)[4]>>(5*i)&1
def D(st,i):
    return (*st[:4],st[4]^(17<<(5*i)))


# New stationary contact. An object (a,i) labels the i-th old syndrome
# block of track a for the verifier. No ordinal is read by the gate.
def rows(s,lengths,rng):
    out=[]
    for m in lengths:
        sign=rng.choice((-1,1)) if s==0 else s
        out += [0]*5
        for j in range(m):
            if m==1:r=[1,1,rng.choice([1,2]),2,1]
            elif j==0:r=[1,1,rng.choice([1,2]),2,2]
            elif j==m-1:r=[2,2,rng.choice([1,2]),1,1]
            else:r=[2]*5
            out += [sign*x for x in r]
    assert legal(tuple(out))
    return lifts(tuple(out),rng)

def offset(st,i):return slot(st,i,5)-2
def head(st,i):return offset(st,5*i+2)
def block_active(st,i):return all(offset(st,5*i+j) for j in range(5))
def delta(st,i):
    l,c,r=(offset(st,5*i+j) for j in (1,2,3))
    return l+r-2*c if l*r>0 and l!=r and c in (l,r) else 0

def shift(st,i):
    # Local specialization of carried.ordinary on a positive product front.
    # The old extra outer edit is absent since neither neighbor is neutral.
    k=5*i+2
    x=slot(st,k,5)
    d=delta(st,i)
    assert abs(d)==1
    return cross(st,k,x,x+d)

def stable(st):
    N=len(st[2])//5
    return (decoded(st),tuple(table(st,i) for i in range(N)),
            tuple(checksum(st,i) for i in range(N//5)),
            tuple(rep(st,i) for i in range(N)))

class Contact:
    def __init__(self,train):
        self.train=train
        self.N=len(train[0][2])//25
        assert all(len(s[2])==25*self.N for s in train)
        self.order=[(a,i) for i in range(self.N) for a in range(2)]
    def get(self,u,k=0):
        a,i=u
        return n(self.train[a],5*i+k)
    def flip(self,u,k=0):
        a,i=u
        self.train[a]=D(self.train[a],5*i+k)
    def ask(self,u,f):
        a,i=u
        return f(self.train[a],i)
    def gate(self,r,l):
        # r approaches from the left. The list supplies local neighbors.
        z=self.order
        j=z.index(r)
        at=lambda k:z[(j+k)%len(z)]
        assert at(1)==l
        A,C,E=self.get(at(-1)),self.get(r),self.get(l)
        new=A^C^E
        def live(k,side):
            u=next(at(t) for t in k if at(t)[0]==side)
            return self.ask(u,block_active)
        opening=closing=False
        if self.ask(r,block_active) and self.ask(l,block_active):
            opening=not live([2,3],r[0]) and not live([-1,-2],l[0])
            closing=not live([-1,-2],r[0]) and not live([2,3],l[0])
        switch=(opening and C)^(closing and new)
        changed=switch and self.get(r,1)!=self.get(l,1)
        if changed:self.flip(r,1);self.flip(l,1)
        # The outgoing right mover owns the old right gap, the outgoing
        # left mover the new center. The common left gap remains in place.
        if C!=E:self.flip(r)
        if E!=new:self.flip(l)
        d=self.ask(r,delta)
        repair=d!=0 and d==self.ask(l,delta)
        active=0
        if repair:
            for a,i in (r,l):
                st=self.train[a];p=5*i+2
                k=slot(st,p,5)
                active+=bool(verdict(st,5*p+min(k,k+d)))
                self.train[a]=shift(st,i)
        z[j],z[(j+1)%len(z)]=l,r
        return C,new,opening,closing,switch,changed,repair,active

def gaps(model):
    z=model.order
    return {a:model.get(a)^model.get(z[j-1]) for j,a in enumerate(z)}

def beads(model):
    # The extra order used in the proof is computed only by the verifier.
    return [(u,int(model.ask(u,delta)<0)^u[0]) for u in model.order
            if model.ask(u,delta)]

def positions(model,tau):
    # Four times the position; tau is twice the relative displacement.
    return {(a,i):(100*i+4*model.ask((a,i),head)+50*a+(1-2*a)*tau)
            %(100*model.N) for a,i in model.order}

def audit_order(model,tau):
    p=positions(model,tau)
    z=model.order
    assert sum((p[u]-p[z[j-1]])%(100*model.N) for j,u in enumerate(z))==100*model.N
    for a in range(2):
        h=[model.ask((a,i),head) for i in range(model.N)]
        assert all(21<=25+x-h[j-1]<=29 for j,x in enumerate(h))

def groups(model,a):
    h=[model.ask((a,i),block_active) for i in range(model.N)]
    start=h.index(False)
    label={}
    for k in range(1,model.N+1):
        i=(start+k)%model.N
        if not h[i]:continue
        if not h[i-1]:tag=i
        label[(a,i)]=tag
    return label


def audit(seed,R,L,turns=6,ties=1):
    rng=Random(seed)
    model=Contact([rows(0,R,rng),rows(0,L,rng)])
    initial=model.train[:],model.order[:]
    fixed=list(map(stable,model.train))
    N=model.N
    labels=groups(model,0)|groups(model,1)
    d=gaps(model)
    eta=sum(d[u] for u in d if u[0]==0)%2
    parity=Counter()
    for u,h in labels.items():parity[u[0],h]^=d[u]
    seq=beads(model)
    bits=[b for u,b in seq]
    rank={u:i for i,(u,b) in enumerate(seq)}
    start_rank=rank.copy()
    K=len(bits)
    A=sum(u[0]==0 for u,b in seq)
    B=K-A
    diff=sum(bits[j-1]!=b for j,b in enumerate(bits))
    J=[0]*K
    c=Counter()
    events=[]
    pending={}
    times={}
    delays=[]
    history={}
    for k in range(N*turns):
        # Exactly one imminent opponent for each head in this slab.
        # Compute physical equality from current positions. No future tests.
        slots=[]
        for i in range(N):
            r,l=(0,i),(1,(i+k)%N)
            tau=50*k+25+2*(model.ask(l,head)-model.ask(r,head))
            slots.append((tau,ties*i,r,l))
        c['simultaneous excess']+=N-len({s[0] for s in slots})
        for tau,_,r,l in sorted(slots):
            p=positions(model,tau)
            assert p[r]==p[l]
            for u in (r,l):
                if u in times:delays.append(tau-times[u])
                times[u]=tau
            C,out,op,cl,sw,edit,repair,active=model.gate(r,l)
            events.append((tau,r,l))
            assert gaps(model)==d
            p=positions(model,tau)
            assert p[r]==p[l]
            audit_order(model,tau)
            if (r,l) in history:assert C^history[r,l]==eta
            history[r,l]=C
            if op or cl:
                key=labels[r],labels[l]
                if op:
                    assert key not in pending
                    pending[key]=C
                if cl and key in pending:
                    assert out==pending.pop(key)^parity[0,key[0]]^parity[1,key[1]]
                    c['certified jobs']+=1
            if r in rank and l in rank:
                i,j=rank[r],rank[l]
                assert (i+1)%K==j and repair==(bits[i]!=bits[j])
                J[i]+=1
                rank[r],rank[l]=j,i
            else:assert not repair
            c['opening']+=op;c['closing']+=cl;c['cargo changes']+=edit
            c['joint repairs']+=repair;c['active verdicts']+=active
        assert all(bits[rank[u]]==b for u,b in beads(model))
        if (k+1)%N==0:
            assert all((rank[u]-r-((k+1)//N)*B)%K==0 for u,r in start_rank.items())
        assert list(map(stable,model.train))==fixed
        assert labels==groups(model,0)|groups(model,1)
        assert all(legal(winners(st)) for st in model.train)
    assert c['opening']==c['closing']==len(R)*len(L)*turns
    assert sum(J)==A*B*turns and max(J)-min(J)<=min(A,B)
    assert sum(J[i] for i in range(K) if bits[i]!=bits[(i+1)%K])==c['joint repairs']
    assert min(delays)>=42 and max(delays)<=58
    final=(model.train[:],model.order[:])
    for tau,r,l in reversed(events):
        p=positions(model,tau)
        assert p[r]==p[l]
        model.gate(l,r)
    assert (model.train,model.order)==initial
    if ties==1:
        print('seed',seed,'contacts',len(events),'parity',eta,'delay range',
              (min(delays)//2,max(delays)//2),'eligible A,B,D',A,B,diff)
        print(sorted(c.items()))
    return final

def dependence():
    # Linear forms represented by support masks of the 2N arbitrary input displays.
    for q in range(1,65):
        N=2*q
        R=[1<<(2*j) for j in range(N)]
        L=[1<<(2*j+1) for j in range(N)]
        for k in range(2*q-1):
            # Simultaneous disjoint swaps in one slab. The left gap at the
            # pair R_i,L_{i+k} was owned by L_{i+k-1}.
            R,L=([L[(i+k)%N] for i in range(N)],
                 [L[j-1]^R[(j-k)%N]^L[j] for j in range(N)])
        assert L[2*q-2].bit_count()==4*q-1
    print('All support tests of size 1 through 64 returned exactly 4q-1 displays.')

def theory():
    q=2**.25;lam=1+q
    p=q/lam**2
    l=q**(-np.arange(1.,4.))
    block=np.eye(3)+np.eye(3,k=1)
    def run(k):return l@np.linalg.matrix_power(block,k-1)@l[::-1]/(2*lam**(k-1))
    print('Uniform limits: eligible %.8f, joint repair %.8f, group density %.8f'
          %(p,p*p/2,run(5)-run(10)))
    M=np.eye(7)
    for i,j in [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0)]:M[i,j]=1
    size=200;power=lambda n:np.linalg.matrix_power(M,n)
    Z=np.trace(power(size))-7
    r=power(size-2)
    ok=2*sum(r[j,i] for i,j in [(1,2),(2,3),(4,5),(5,6)])/Z
    assert abs(ok-p)<1e-10
    active=np.diag([0]+[1]*6)
    for k in (5,10):
        h=active@np.linalg.matrix_power(M@active,k-1)
        assert abs(np.trace(h@power(size-k+1))/Z-run(k))<1e-10

if __name__=='__main__':
    for seed in (47,48,49,50):
        args=(seed,[2,3,2],[1,4,2])
        assert audit(*args)==audit(*args,ties=-1)
    dependence()
    theory()
    print('Both tie orders agree. All full-register reverse checks passed.')

