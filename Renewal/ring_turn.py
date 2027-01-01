"""The whole finite alphabet. No complex numbers or bit of stage is used."""
from itertools import product
def add(x,y):return tuple(u+v for u,v in zip(x,y))
def neg(x):return tuple(-u for u in x)
def sub(x,y):return add(x,neg(y))
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def J(x):
    a,b,c,d=x
    return -b,a,-d,c
def K(x):
    a,b,c,d=x
    return a,-b,c,-d
def X(x):return x[2:]+x[:2]
def Z(x):return x[:2]+neg(x[2:])
def sign(a):return (a>0)-(a<0)
def orbit(a):
    return sorted({f(g(h(k(a)))) for f in (tuple,neg) for g in (tuple,J) for h in (tuple,X) for k in (tuple,Z)})
D=orbit((1,0,0,0));E=orbit((1,0,2,0))
assert (len(D),len(E))==(8,16)
def unpack(word):
    m=E[word&15];u=D[(word>>4)&7];v=E[(word>>7)&15]
    return (m,v,u) if word>>11 else (m,u,v)
def pack(q):
    m,u,v=q
    r=int(u in E)
    if r:u,v=v,u
    return E.index(m)+16*D.index(u)+128*E.index(v)+2048*r
def reports(q):
    m,u,v=q
    return add(m,u),sub(m,u),add(m,v),sub(m,v)
def mirror(q):return tuple(map(K,q))
def operate(q,s,G):
    m,u,v=q
    g=dot(u,v)
    if s==1:u=J(u)
    else:v=J(v)
    return (G(m),G(u),G(v)),sign(dot(u,v)-g)
def coord(q):
    m,u,v=q
    return dot(u,v),dot(J(u),v)
def check():
    pairs=stages=exits=0
    for a in range(4096):
        q=unpack(a)
        assert pack(q)==a
        g,h=coord(q)
        assert (g==0)!=(h==0)
        if g:stages+=1
        r=reports(q)
        for j in range(4):
            if j<2:k=sub(add(r[2],r[3]),r[1-j])
            else:k=sub(add(r[0],r[1]),r[5-j])
            assert k==r[j]
        for s,G in product((1,-1),(X,Z)):
            n,t=operate(q,s,G)
            assert coord(n)==(s*h,-s*g)
            assert abs(t)==1 and t*s==sign(h+coord(n)[1])
            assert operate(mirror(n),s,G)==(mirror(q),-t)
            assert unpack(pack(n))==n
            if g:
                follow=set()
                for a,H in product((1,-1),(X,Z)):
                    w,b=operate(n,a,H)
                    assert a*b==s*t and coord(w)[1]==0
                    exits+=1
                    follow.add(coord(w)[0])
                assert len(follow)==2
            pairs+=1
    print('4096 words, ready',stages,'pending',4096-stages)
    print('16384 vector erasures,',pairs,'gates and their reversals.',exits,'two-use completions.')
    for k in [1,2,3,4,8,16]:
        alphabet=sum((orbit((1,0,j,0)) for j in range(2,k+2)),[])
        t=0
        for u in alphabet:
            L=X(Z(K(u)))
            forced={L,J(L),neg(L),neg(J(L))}
            bad={v for v in alphabet if abs(dot(u,v))==abs(dot(J(u),v))}
            assert bad==forced
            t+=len(bad)
        print('identical set',len(alphabet),'exceptional pairs',t,'of',len(alphabet)**2,'fraction',t/len(alphabet)**2)
if __name__=='__main__':check()

