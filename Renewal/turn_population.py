"""Moving readout on the old packets. Python 3.11+.
The ring_* modules come from the supplied clock with imports renamed.
Center, adjust, table and inner are adapted from repairs.py.
All history, previous marks and counts belong only to the verifier.
"""
from random import Random
from collections import Counter
import ring_cells as cells
from ring_packet import decoded, slot, move
from ring_legacy import read
import ring_turn as old

if not __debug__:
    raise SystemExit("Enable Python assertions")
M = 8192
L = 2*M
B = 13
N = 6*B

def center(st,i):
    return move(st,i,slot(st,i,5),2,5)[3][5*i+2]
def adjust(st,i,delta):
    # The same four edge verdicts and a different center pivot trit.
    k=slot(st,i,5);t=list(st[3]);q=5*i+k
    d=delta*(-1 if k%2 else 1)
    t[q]=(t[q]+d)%3
    for direction in (-1,1):
        a=d
        j=q+direction
        while j//5==i:
            e=1-2*((st[1]>>min(j,j-direction))&1)
            t[j]=(t[j]+e*a)%3
            a=-a
            j+=direction
    return (*st[:3],tuple(t),st[4])
def table(st,i):
    st=move(st,i,slot(st,i,5),0,5)
    out=[]
    from ring_meeting import verdict
    for j in range(4):
        out.append(verdict(st,5*i+j));st=move(st,i,j,j+1,5)
    return tuple(out)
def inner(st,i):
    return (move(st,i,slot(st,i,5),2,5)[4]>>(5*i+1))&7

def word(st, j):
    return sum(inner(st,B*j+i) << (3*i) for i in range(B-1))


def syndrome(st, j):
    value = 0
    for i in range(B):
        value ^= inner(st,B*j+i)
    return value


def put(st, j, value):
    assert 0 <= value < 2**36
    delta = word(st,j)^value
    mask = parity = 0
    for i in range(B-1):
        change = (delta >> (3*i)) & 7
        parity ^= change
        mask |= change << (5*(B*j+i)+1)
    mask |= parity << (5*(B*j+B-1)+1)
    return (*st[:4], st[4]^mask)


def split(x):
    return ((x%L+M*(x//L))%L) + L*(1-x//L)


def roll(x, delta):
    return (x%L+delta)%L + L*(x//L)


def conj(x):
    return roll(x,M*(x//L))


def common(x, client, second):
    axis = M//2 if client == 0 else 0
    return (axis+(M-1)*second-x)%L + L*(x//L)


def payload(m, op):
    return (m//16)*16 + old.E.index(op(old.E[m%16]))


def unpack(w):
    return w & 63, (w>>6) & 32767, w>>21


def pack(m,u,v):
    return m+(u<<6)+(v<<21)


def mirror(w):
    m,u,v=unpack(w)
    return pack(payload(m,old.K),conj(u),conj(v))


def scores(w):
    _,u,v=unpack(w)
    g=1 if (v-u)%L < M else -1
    if u//L == v//L:
        return g,0
    return 0,g*(1-2*(u//L))


def act(w, side, client, step):
    m,u,v=unpack(w)
    if step:
        if side == 1:
            u=roll(u,step)
        else:
            v=roll(v,step)
        return pack(m,u,v),0
    if side == 1:
        u=split(u)
    else:
        v=split(v)
    m=payload(m,(old.X,old.Z)[client])
    z=pack(m,common(u,client,0),common(v,client,1))
    g,h=scores(w)
    assert scores(z)==(side*h,-side*g)
    return z,old.sign(side*h-g)


def event(st,i,k,variant):
    nxt,p,f=cells.apply(st,i,k,True)
    j=i//B
    if p and variant:
        a=(j+variant)%(N//B)
        return put(put(nxt,j,word(st,a)),a,word(st,j))
    if f:
        side=cells.sign(cells.winners(st)[i] or cells.winners(nxt)[i])
        client=read(*st[:2],5*N)[0]>>(5*i+2) & 1
        w,b=act(word(st,j),side,client,variant*f)
        nxt=put(nxt,j,w)
        if b:
            nxt=adjust(nxt,(i+side)%N,b)
    return nxt


def reflect(st):
    for j in range(N//B):
        st=put(st,j,mirror(word(st,j)))
    return st


def check(st,original,parity):
    assert decoded(st)==original
    for j in range(N//B):
        assert syndrome(st,j)==parity[j]

def run(offers=120000):
    rng=Random(2601)
    init=(0,1,2,1,0,1,2,1,0,1,2,1,0)*6
    st=cells.lifts(init,rng,[0]*N)
    first=st
    original=decoded(st)
    parity=[syndrome(st,j) for j in range(N//B)]
    tags=[None]*(N//B)
    counts=Counter()
    log=[]
    proj=cells.project(st)
    for _ in range(offers):
        i=rng.randrange(N)
        k=rng.choice('TPF')
        y,p,f=cells.apply(proj,i,k)
        if y==proj:
            continue
        j=i//B
        if p:
            r=rng.choice((-1,0,1))
        elif f:
            r=rng.choice((0,)*4+(-1,)*3+(1,)*3)
        else:
            r=0
        a=event(st,i,k,r)
        log.append((i,k,r))
        counts[k]+=1
        if p and r:
            h=(j+r)%(N//B)
            tags[j],tags[h]=tags[h],tags[j]
        if f:
            s=cells.sign(proj[0][i] or y[0][i])
            u=(i+s)%N
            assert table(st,u)==table(a,u)
            g,h=scores(word(st,j))
            change=(center(a,u)-center(st,u)+1)%3-1
            if r:
                assert change==0 and scores(word(a,j))[0]**2==g**2
                counts['revision']+=1
            elif g:
                assert tags[j] is None and s*change==scores(word(a,j))[1]
                tags[j]=(s*change,j)
                counts['start']+=1
            elif tags[j]:
                sign,block=tags[j]
                assert s*change==h
                counts['wrong']+=sign!=h
                counts['closed']+=1
                counts['elsewhere']+=block!=j
                tags[j]=None
            else:
                counts['initial']+=1
        st,proj=a,y
        if p or f:
            assert cells.project(st)==proj
        if f or len(log)%1000==0:
            check(st,original,parity)
    counts['open']=sum(t is not None for t in tags)
    assert counts['start']==counts['closed']+counts['open']
    check(st,original,parity)
    st=reflect(st)
    for i,k,r in reversed(log):
        st=event(st,i,k,r)
    assert reflect(st)==first
    print(offers,'offers,',len(log),'accepted,',dict(sorted(counts.items())))
    print('Projection, syndrome, old answers, dial verdicts and full reversal PASS')


if __name__=='__main__':
    run()
