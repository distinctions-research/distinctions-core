"""Exact old packet lift on a populated file using one outside pair in each ten-packet block."""
from carried import *
from math import pi,sqrt
from scipy.linalg import expm
def ports(st):return tuple(range(3,len(st[2])//5,10))
def n(st,i):
    return move(st,i,slot(st,i,5),2,5)[4]>>(5*i)&1
def word(st):return sum(n(st,i)<<j for j,i in enumerate(ports(st)))
def D(st,i):
    return (*st[:4],st[4]^(17<<(5*i)))
def W(st,i):
    w=cells.winners(st)
    if (w[i-1],w[i+1])!=(1,2) or w[i] not in (1,2):return st
    return ordinary(st,i,'T')
def dress(st):
    for i in ports(st):
        if n(st,i):st=W(st,i)
    return st
def put(st,x):
    for j,i in enumerate(ports(st)):
        if n(st,i)!=(x>>j&1):st=D(st,i)
    return st
def split(st):
    return word(st),put(dress(st),0)
def join(x,u):return dress(put(u,x))
def hop(st,j):
    i,k=ports(st)[j:j+2]
    if n(st,i)==n(st,k):return st
    return D(D(W(W(st,i),k),i),k)
def V(st,i,key):
    if key in 'UV':return share(st,i,1 if key=='U' else -1)
    return ordinary(st,i,key)
def compensate(st,i,key):return put(V(st,i,key),word(st))
def conjugate(st,i,key):return dress(compensate(dress(st),i,key))
def demands(st):
    r=len(st[2])//5
    return done(st),tuple((value(st,i),inner(st,i),center(st,i),None if skip(i) else frame(st,i)) for i in range(r))
def rights(st):
    return [int(bool(cells.offer(cells.winners(st),i-1,'T'))) for i in ports(st)]
def motif(rng,m):
    w=tuple(v for i in range(m) for v in (0,1,1,rng.choice([1,2]),2,1,0,0,0,0))
    z=cells.lifts(w,rng)
    assert cells.legal(w)
    return z
def full(m=6):
    rng=Random(641)
    z=motif(rng,m)
    u=put(z,0)
    source=rights(u)
    states=[join(j,u) for j in range(2**m)]
    ix={s:j for j,s in enumerate(states)}
    assert len(ix)==len(states)
    g=np.sqrt(np.arange(1,m)*np.arange(m-1,0,-1))
    H=np.zeros((2**m,)*2)
    c=Counter()
    for x,s in enumerate(states):
        assert split(s)==(x,u) and cells.legal(cells.winners(s))
        assert rights(s)==[b^(x>>j&1) for j,b in enumerate(source)]
        assert done(s)==done(z)
        for j in range(m-1):
            y=hop(s,j)
            assert hop(y,j)==s
            if s==y:continue
            k=ix[y]
            assert k==x^(3<<j)
            H[k,x]=g[j]
            c['oriented hops']+=1
            before,after=cells.winners(s),cells.winners(y)
            assert sum(a!=b for a,b in zip(before,after))==2
            c['old fronts']+=2
            assert done(y)==done(s)
    U=expm(-1j*H*pi/2)
    for x,s in enumerate(states):
        k=int(format(x,'0%db'%m)[::-1],2)
        assert abs(abs(U[k,x])-1)<1e-12
        assert rights(states[k])==[b^(x>>(m-1-j)&1) for j,b in enumerate(source)]
        assert split(states[k])[1]==u
    print(m*10,'packets,',len(states),'full physical states in one orbit family,',sorted(c.items()),'all mirror results and inherited approvals passed')
    return z
def concurrent():
    rng=Random(515553);c=Counter()
    for z in [motif(rng,6),cells.lifts((0,1,1,2,1,1)*10,rng)]:
        st=z
        for i in ports(st):
            assert demands(D(st,i))==demands(st)
        history=[]
        for _ in range(650):
            i=rng.randrange(60);key=rng.choice('TPFUV')
            j=rng.randrange(5)
            for a in ports(st):
                assert V(D(st,a),i,key)==D(V(st,i,key),a)
            y=conjugate(st,i,key)
            assert hop(y,j)==conjugate(hop(st,j),i,key)
            if y!=st:
                c[key]+=1
                assert word(st)==word(y)
                assert demands(dress(y))==demands(V(dress(st),i,key))
            history.append((i,key,j))
            st=hop(y,j)
            assert cells.legal(cells.winners(st))
        for i,key,j in reversed(history):
            st=conjugate(hop(st,j),i,{'U':'V','V':'U'}.get(key,key))
        assert st==z
    print('1300 interleaved offers and hops reversed, effective offers',sorted(c.items()))
if __name__=='__main__':full();concurrent()
