"""Independent exact checks of the slow relative angle. Python 3.11+."""
from fractions import Fraction as F
from itertools import combinations
from math import sin, pi
from turn_population import M,L,pack,mirror,act,scores,old

if not __debug__:
    raise SystemExit("Enable assertions")

def closed(m):
    t=3**m
    a=F(3*(t-1),4*m*(t+1))
    b=F(39*(t-1)*(t+1)-24*m*t,32*m*(t+1)**2)
    return a,b


def solve(m, rhs):
    """Solve directly, with both neighbors identified at the endpoints."""
    q,r=[],[]
    for i,value in enumerate(rhs):
        left=0 if i==0 else -6 if i==m else -3
        right=0 if i==m else -6 if i==0 else -3
        den=10-left*(q[-1] if i else F(0))
        q.append(right/den)
        r.append((4*value-left*(r[-1] if i else 0))/den)
    for i in reversed(range(m)):
        r[i]-=q[i]*r[i+1]
    return r


def check_large(m):
    # Cross-check the proposed initial values by propagating Hf=4g
    # outwards. A common scale avoids large rational gcds at every site.
    t=3**m
    scale=32*(t+1)**2
    a,b=(int(x*scale*m) for x in closed(m))
    u,v=divmod(10*a,6)
    p,q=divmod(10*b-4*a,6)
    assert v==q==0
    for i in range(1,m):
        x,r=divmod(10*u-3*a-4*i*scale,3)
        y,s=divmod(10*p-3*b-4*u,3)
        assert r==s==0
        a,u,b,p=u,x,p,y
    assert 10*u-6*a==4*m*scale and 10*p-6*b==4*u


def recurrence():
    for m in [*range(1,32),256]:
        a=solve(m,range(m+1))
        b=solve(m,a)
        assert (a[0]/m,b[0]/m)==closed(m)
    for m in [4096,4855,4856,7889,7890,8192]:
        check_large(m)
        a,b=closed(m)
        print(f'M={m:4d}  per million starts {float(a*10**6):.8f}, '
              f'inspections {float(b*10**6):.8f}')
    target=F(154472,10**9)
    for m in range(1,7891):
        t=3**m
        assert (3*(t-1)*target.denominator < target.numerator*4*m*(t+1))==(m>=4856)
        assert ((39*(t-1)*(t+1)-24*m*t)*target.denominator <
                target.numerator*32*m*(t+1)**2)==(m>=7890)
    assert closed(M)[1] < F(154471,10**9)


def arrangements():
    # Every balanced binary word through length 14. The lifted one-wait
    # kernel on the integers has weights 3^(-|k|)/2. Sum periodic images.
    count=0
    for m in range(1,8):
        n=2*m
        q=[3**(n-i)+3**i for i in range(n)]
        z=2*(3**n-1)
        assert sum(q)==z
        r=[sum(x*q[(i-j)%n] for j,x in enumerate(q)) for i in range(n)]
        assert sum(r)==z*z
        best=closed(m)
        for subset in combinations(range(n),m):
            s=set(subset)
            cross=[sum((i+k)%n not in s for i in s) for k in range(n)]
            if subset==tuple(range(m)):
                assert all(cross[k]==min(k,n-k) for k in range(n))
            for f,den,b in [(q,z,best[0]),(r,z*z,best[1])]:
                loss=F(sum(a*c for a,c in zip(f,cross)),m*den)
                assert loss>=b and (loss==b)==(cross[1]==1)
            count+=1
    print(count,'balanced readouts, equality exactly on consecutive arcs')


def gates():
    for j in range(L):
        for a in [0,1]:
            for b in [0,1]:
                w=pack(j%64,L*a,j+L*b)
                g,h=scores(w)
                assert scores(mirror(w))==(g,-h)
                for s in [-1,1]:
                    for client in (0,1):
                        z,raw=act(w,s,client,0)
                        y,r=act(mirror(z),s,client,0)
                        assert (y,r)==(mirror(w),-raw)
                        for step in (-1,1):
                            z,d=act(w,s,client,step)
                            assert d==0 and act(mirror(z),s,client,-step)==(mirror(w),0)
    for k in [0,1,2,7,M-1,M,M+1,L-1]:
        assert sum((j<M)!=((j+k)%L<M) for j in range(L))==2*min(k,L-k)
    for w in old.E:
        assert old.X(old.Z(old.X(old.Z(w))))==old.neg(w)
        assert old.Z(old.X(old.Z(old.X(w))))==old.neg(w)
    print(L,'relative angles, four plane choices and both actors. Reversals PASS.')
    print('Odd gap / exit rate',3*sin(pi/(2*M))**2,'minimum unit margin',sin(pi/(2*M)))


if __name__=="__main__":
    gates()
    arrangements()
    recurrence()
    print('PASS')
