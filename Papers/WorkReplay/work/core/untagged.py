"""No task-bit register. Each customer wants its own old contrast-change signal."""
from itertools import product
from order import guard,swap,bad
from service import bits
def one(w,s,i):
    n=len(w);a=bits(s)
    assert guard(w,i)
    p=i-2 if w[i-2]=='1' else i-3;q=(i+1 if w[(i+1)%n]=='0' else i+2)%n
    x=a[i-1]^a[p];y=a[i]^a[q]
    out=list(s);out[i]^=s[i-1]^s[(i+1)%n]
    a[i-1],a[i]=a[i],a[i-1]
    assert bits(out)==a
    return swap(w,i),out,(x,y,out[i])
def test(n):
    total=squares=failures=0
    for v in product('10',repeat=n):
        w=''.join(v)
        if w.count('1')!=n//2 or w[-1]+w[0]!='10':continue
        for direction in (1,-1):
            # The permitted side and the opposite incident answer.
            target=next(((u if direction==1 else -1-u)%n) for u in range(1,n) if w[(u if direction==1 else -1-u)%n]==('0' if direction==1 else '1'))
            seen={j%n for j in ([-1,0,1,2] if direction==1 else [0,-1,-2,-3])}
            if target not in seen:
                other=next(iter(set(range(n))-seen-{target}))
                d=[int(i in (target,other)) for i in range(n)]
                s=[0]
                for x in d[:-1]:s.append(s[-1]^x)
                if s[0]:s=[x^1 for x in s]
                assert all(s[j]==s[(j+1)%n]==0 for j in seen) and bits(s)[target]
                failures+=1
        if not guard(w,0):continue
        others=[i for i in range(1,n) if guard(w,i)]
        for s in product(range(2),repeat=n):
            a,b,c=one(w,s,0);total+=1
            for i in others:
                x,y,t=one(w,s,i)
                l,r,z=one(a,b,i);u,v,f=one(x,y,0)
                assert c==f and z==t and l==u and r==v
                squares+=1
    print(n,'centered moves',total,'ordered squares',squares,'hidden-follower witnesses',failures)
if __name__=='__main__':
    for n in (6,8,10):test(n)

