"""A second physical rule. Protect a transported relation with two work bits per carrier."""
from physical import *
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
    w,z=cells.project(st);n=len(w)
    check,p,f=cells.apply((w,z),i,kind)
    if check==(w,z):return st
    changes,h,_,_=cells.offer(w,i,kind)
    for j,x in changes.items():st=cross(st,j,w[j]+2,x+2)
    if h>=0:
        edge=4 if w[h]+changes[h]>0 else 0
        st=(*st[:4],st[4]^(1<<(5*h+edge)))
    assert cells.project(st)==check
    return st
def take(st,t):return tuple(correct(value(st,i),frame(st,i)) for i in t)
def share(st,a,s=1):
    t=sites(st,a,True)
    if not t:return st
    x=take(st,t)
    if sum(x)%2:return st
    y=fullturn(x)
    if s<0:y=swap(y)
    out=install(st,a,tuple(correct(v,frame(st,i)) for i,v in zip(t,y)),True)
    assert take(out,t)==y
    return out
def run(N=50000):
    rng=Random(928)
    # Start with varied, occupied frame bits and a legal many-group ring.
    st=cells.lifts(tuple([0,1,1,2,1,1]*5),rng)
    for b in range(6):st=(*st[:4],st[4]^(checksum(st,b)<<(25*b+21)))
    src=st;book=[];u=done(st)[:3];c=Counter()
    def lab(s):return tuple(frame(s,i) for i in range(30) if not skip(i))
    seen={m for m in lab(st)}
    for _ in range(N):
        i=rng.randrange(30);k=rng.choice('TPFUV')
        y=share(st,i,1 if k=='U' else -1) if k in 'UV' else ordinary(st,i,k)
        if st==y:continue
        book.append((i,k));c[k]+=1
        if k in 'UV':
            assert lab(st)==lab(y)
            assert done(y)[:3]==u and cells.project(st)[1]==cells.project(y)[1]
            t=sites(st,i,True)
            if code(pickraw(y,t))!=(step if k=='U' else lambda w: exchange(step(w)))(code(pickraw(st,t))):c['different from uncorrected turn']+=1
        else:
            c['frame changes']+=sum(a!=b for a,b in zip(lab(st),lab(y)))
            seen.update(lab(y))
        st=y
    assert done(st)[:3]==u and c['U']*c['V']>0
    print(N,'offers',sorted(c.items()),len(seen),'distinct frame values')
    for i,k in reversed(book):
        st=share(st,i,-1 if k=='U' else 1) if k in 'UV' else ordinary(st,i,k)
    assert st==src
    print(len(book),'occupancy-changing offers reversed exactly')
def pickraw(st,t):return tuple(value(st,i) for i in t)
if __name__=='__main__':run()
