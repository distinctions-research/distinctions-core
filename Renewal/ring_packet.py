"""The physical moves. State is r,s,customer triples,trits,work bits.
Exactly one successful report per packet. No origin or clock input."""
from ring_meeting import step,xbit
from ring_legacy import read,rotate,frame
from random import Random
from itertools import product
def alphabet(a,b):
    # Order from left to right. Reflection changes sign.
    return [-2]*b+[-1]*b+[0]*a+[1]*b+[2]*b
def slot(state,i,k):
    s=state[1];n=len(state[2])
    (u,)=tuple(j for j in range(k) if xbit(s,(k*i+j-1)%n)==xbit(s,(k*i+j)%n))
    return u
def move(state,i,start,end,k):
    sign=1 if start<end else -1
    for j in range(start,end,sign):state=step(state,k*i+min(j,j+sign))
    return state
def front(state,i,first,second,book):
    k=len(book);N=len(state[2])//k;u=slot(state,i,k)
    if u not in (first,second):return state
    v=first+second-u
    L,R=(book[slot(state,j%N,k)] for j in (i-1,i+1))
    if L==R or {book[u],book[v]}!={L,R}:return state
    return move(state,i,u,v,k)
def pivot(state,i,d,book):
    k=len(book);N=len(state[2])//k
    if any(book[slot(state,j%N,k)]!=0 for j in (i-1,i+d)):return state
    idx=[(i+j)%N for j in range(d)]
    pos=[slot(state,j,k) for j in idx]
    word=[book[u] for u in pos]
    if not all(w>0 for w in word) and not all(w<0 for w in word):return state
    if any(u==v for u,v in zip(word,word[1:])):return state
    for j,u in zip(idx,pos):state=move(state,j,u,k-1-u,k)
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
    return x,frame(x,v,st[2],True)
def test():
    rng=Random(1901)
    for a,b in ((1,1),(1,2),(2,1)):
        book=alphabet(a,b);k=len(book)
        num=0
        for L,u,R in product(range(k),repeat=3):
            st=init([L,u,R,0],k,rng)
            c=0
            for v in range(k):
                if v==u:continue
                p=front(st,1,u,v,book)
                if p!=st:
                    assert slot(p,1,k)==v and front(p,1,u,v,book)==st and decoded(p)==decoded(st)
                    c+=1;num+=1
            l,r=book[L],book[R]
            expected=0 if l==r or book[u] not in (l,r) else book.count(r if book[u]==l else l)
            assert c==expected
        print((a,b),"directed front checks",num)
        N=24;d=3
        st=init([book.index(0)]*10+[book.index(-c) for c in [1,2,1]]+[book.index(0)]*11,k,rng)
        orig=st;data=decoded(st)
        def signs(state):return [book[slot(state,i,k)] for i in range(N)]
        def flux(s):return sum((x>0)-(x<0) for x in s)
        path=[];net=0
        for t in range(1200):
            sig=signs(st);opts=[]
            for i,x in enumerate(sig):
                y,z=sig[i-1],sig[(i+1)%N]
                if y!=z and x in (y,z):
                    for v,key in enumerate(book):
                        if key==(y if x==z else z):opts.append((front,(i,slot(st,i,k),v,book)))
                if not y and x and not sig[(i+3)%N] and all(sig[(i+j)%N]==(x if j%2==0 else 2*x//abs(x) if abs(x)==1 else x//abs(x)) for j in (1,2)):
                    opts.append((pivot,(i,3,book)))
            op,args=(pivot,(10,d,book)) if t==0 else rng.choice(opts)
            nxt=op(st,*args)
            assert nxt!=st and op(nxt,*args)==st and decoded(nxt)==data
            diff=flux(signs(nxt))-flux(sig)
            if op==pivot:assert abs(diff)==6
            else:assert abs(diff)<=1
            assert sum(u!=v for u,v in zip(signs(nxt),signs(nxt)[1:]+signs(nxt)[:1]))==4
            path.append((op,args));net+=diff;st=nxt
        assert net==flux(signs(st))+3
        for op,args in reversed(path):st=op(st,*args)
        assert st==orig
        print("1200 physical events, customer decoding and reversal verified")
if __name__=="__main__":test()
