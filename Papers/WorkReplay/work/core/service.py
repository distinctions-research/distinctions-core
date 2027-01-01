"""The local customer rule, and independent labelled trajectory audits. No IDs in contact()."""
import random
from functools import reduce
from operator import xor
from order import guard,swap,bad,heights
from itertools import product
def contacts(w):
    return [i for i in range(len(w)) if guard(w,i)]
def contact(z,i):
    # z = word, displays, group attributes on moving answers, customer pairs.
    w,s,a,c=z
    assert guard(w,i)
    n=len(w); left=i-1;right=(i+1)%n
    r=(i-2 if w[i-2]=='1' else i-3)
    l=(i+1 if w[right]=='0' else i+2)%n
    end=(a[left]!=a[r],a[i]!=a[l])
    d=list(s);d[i]^=s[left]^s[right]
    b=list(a);b[left],b[i]=a[i],a[left]
    p=list(c)
    if all(end) and d[i]:p[i]=p[i][::-1]
    return (swap(w,i),d,b,p),end
def inverse(z,i):
    w,s,a,c=z
    n=len(w)
    t=list(s);t[i]^=s[i-1]^s[(i+1)%n]
    b=list(a);b[i-1],b[i]=a[i],a[i-1]
    _,e=contact((swap(w,i),t,b,c),i)
    p=list(c)
    if all(e) and s[i]:p[i]=p[i][::-1]
    return swap(w,i),t,b,p
def bits(s):return [v^s[(i+1)%len(s)] for i,v in enumerate(s)]
def new(w,rng):
    return (w,[rng.randrange(2) for x in w],[rng.randrange(2) for x in w],
            [tuple(rng.randrange(2) for _ in range(2)) for x in w])
def audit(n,seed,steps):
    rng=random.Random(seed)
    w=list("10"*(n//2));rng.shuffle(w);w=''.join(w)
    start=z=new(w,rng)
    d0=bits(z[1]);labels=list(range(n));m=n//2
    HH=heights(w)[:-1];count=[0]*n;history=[]
    encounters={};logs={};finished=pairs=diamonds=0
    sources=[[[(i+j*delta)%n for j in range(off,n+off)
               if w[(i+j*delta)%n]==kind] for delta,off,kind in [(-1,1,'1'),(1,0,'0')]] for i in range(n)]
    for step in range(steps):
        jobs=contacts(z[0])
        i=rng.choice(jobs);a,b=labels[i-1],labels[i]
        post,end=contact(z,i)
        assert inverse(post,i)==z
        visits=count[i]
        r,l=sources[i]; assert (a,b)==(r[visits%m],l[visits%m])
        assert end==(start[2][a]!=start[2][r[(visits+1)%m]],start[2][b]!=start[2][l[(visits+1)%m]])
        if len(jobs)>1:
            j=rng.choice([p for p in jobs if p!=i]);alt,f=contact(z,j)
            assert contact(alt,i)==(contact(post,j)[0],end) and f==contact(post,j)[1];diamonds+=1
        t=HH[i]+2*visits+1
        if (a,b) in encounters:
            j,u=encounters[a,b]
            assert i==(j+m)%n and t==u+m;pairs+=1
        encounters[a,b]=i,t
        logs[i,t]=z[1][i]
        labels[i-1],labels[i]=labels[i],labels[i-1]
        assert bits(post[1])==[d0[k] for k in labels]
        assert post[2]==[start[2][k] for k in labels]
        count[i]+=1
        if count[i]%m==0:assert post[1][i]==start[1][i]
        if all(end):
            def block(s):
                out=[]
                for off in range(m):
                    j=s[(visits-off)%m]
                    if start[2][j]!=start[2][s[visits%m]]:break
                    out.append(j)
                return out
            X,Y=block(r),block(l);p,q=len(X),len(Y)
            origin=((i+p-q)%n,t-p-q+2)
            if origin in logs:
                assert post[1][i]==reduce(xor,[d0[x] for x in X+Y],logs[origin])
                finished+=1
        history.append(i);z=post
    for i in reversed(history):z=inverse(z,i)
    assert z==start
    return pairs,diamonds,finished
def full(q):
    n=4*q
    w="10"*(2*q);j=1
    attr=[(i//2>=q) if i%2 else ((-i//2)%(2*q)>=q) for i in range(n)]
    s=[1<<i for i in range(n)]
    for layer in range(2*q-1):
        for i in range((j+layer)%2,n,2):
            # Symbolic XOR. All customer pairs in this support test are identical.
            (w,s,attr,_),end=contact((w,s,attr,[(1,1)]*n),i)
            if i==j:assert all(end)==(layer==2*q-2)
    assert s[j]==(1<<n)-1-(1<<(j+2*q))
    return s[j].bit_count()
def nonlinear():
    f=lambda e:e if e.bit_count()%2 or e in (12,10,9) else 0
    for a,b,m in product(range(16),repeat=3):
        x=m^a;y=m^b;t=m^f(x^y)
        assert (t^x).bit_count()%2==b.bit_count()%2 and (t^y).bit_count()%2==a.bit_count()%2
        assert t^f(x^y)==m
    print('4096 four-bit inputs checked. Parity transport and inverse pass.')
if __name__=='__main__':
    a=[audit(n,501+j,18*n*n) for n in (8,12,16,24,32) for j in range(4)]
    print('repeat pairs, concurrent squares, whole rectangles',*map(sum,zip(*a)))
    for q in (2,5,16,73,256): print('N',4*q,'closure depends on',full(q),'original displays')
    nonlinear()

