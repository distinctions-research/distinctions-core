"""Exact finite checks. Run python3 -B bank_check.py. No external modules."""
from itertools import combinations_with_replacement, product
from fractions import Fraction as F
from collections import defaultdict


def touch(l,r,s,b):
    return (l^b,s^l) if l==r else (s^b,b)


def act(t):
    # Physical state numbers encode report * 2 + spent.
    i,j,k,x,y,z,w = t
    s,b = touch(i//2,j//2,k//2,k%2)
    return (2*(i//2)+(x^y),2*(j//2)+(z^w),2*s+b,x,x^(i%2),z,z^(j%2))


def gates():
    for t in product(range(4),range(4),range(4),range(2),range(2),range(2),range(2)):
        u=act(t)
        assert act(u)==t
        burn=(u[2]%2)-(t[2]%2)
        net=lambda q:(q[3]^q[4])+(q[5]^q[6])
        store=lambda q:sum(v%2 for v in q[:3])
        assert burn==net(u)-net(t)+store(u)-store(t)
        assert burn == ((t[2]//2!=t[0]//2)-(u[2]//2!=t[0]//2)
                        if t[0]//2==t[1]//2 else 0)
    for n in range(3,201):
        for x in range(n+1):
            y=n-x
            R=(n-1)*(n-2)
            D=10*n*R
            up=y*(R+8*x*(x-1))
            down=x*(R+8*y*(y-1))
            J=(n-2)*(12*x*y-n*(n-1))
            S=(x-y)*(10*x*y-R)
            assert 0<=up+down<=D
            assert 8*S-10*(up-down)==2*(x-y)*R
            if n>=48:
                assert n*D<=40*n*J-80*((x-y)*(up-down)+up+down)


def row(count,a,b):
    # Sum over all ordered choices of distinct members, then both reader parities.
    n=sum(count)
    transition=defaultdict(int)
    current=spent=0
    for i,j,k in product(range(4),repeat=3):
        m=count[i]*(count[j]-(j==i))*(count[k]-(k==j)-(k==i))
        if m==0:
            continue
        assert m>0
        for u,v in product(range(2),repeat=2):
            block=act((i,j,k,0,u,0,v))
            weight=m*(b if u else a)*(b if v else a)
            t=list(count)
            for src,dst in zip((i,j,k),block[:3]):
                t[src]-=1
                t[dst]+=1
            transition[tuple(t)]+=weight
            current+=weight*((block[2]%2)-(k%2))
            spent+=weight*((i%2)+(j%2)-u-v)
    assert sum(transition.values())==n*(n-1)*(n-2)*(a+b)**2
    return transition,current,spent


def solve(A):
    # Fraction-free elimination, followed by rational back substitution.
    n=len(A)
    previous=1
    for i in range(n-1):
        if A[i][i]==0:
            k=next(k for k in range(i+1,n) if A[k][i])
            A[i],A[k]=A[k],A[i]
        pivot=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n+1):
                q,r=divmod(A[j][k]*pivot-A[j][i]*A[i][k],previous)
                assert not r
                A[j][k]=q
            A[j][i]=0
        previous=pivot
    x=[F(0)]*n
    for i in range(n-1,-1,-1):
        x[i]=(F(A[i][-1])-sum(A[i][j]*x[j] for j in range(i+1,n)))/A[i][i]
    return x


def stationary(n,a,b):
    states=[tuple(s.count(i) for i in range(4)) for s in combinations_with_replacement(range(4),n)]
    rows=[row(s,a,b) for s in states]
    Z=n*(n-1)*(n-2)*(a+b)**2
    matrix=[[r[0].get(t,0)-Z*(t==s) for s,r in zip(states,rows)] for t in states]
    pi=solve([r+[0] for r in matrix[:-1]]+[[1]*(len(states)+1)])
    assert sum(pi)==1 and min(pi)>=0
    assert all(sum(p*x for p,x in zip(pi,r))==0 for r in matrix)
    totals=[sum(p*r[i] for p,r in zip(pi,rows))/Z for i in (1,2)]
    J=totals[0]
    assert totals[1]==J
    assert (J==0 if a==b or n==3 else J>0)
    assert 2*(sum(p*F(s[1]+s[3],n) for p,s in zip(pi,states))-F(b,a+b))==J
    groups=defaultdict(lambda:[F(0),F(0)])
    for s,pr in zip(states,pi):
        for sign in (0,1):
            loc=groups[sign,s[2]+s[3]]
            loc[0]+=pr*F(s[2*sign]+s[2*sign+1],n)
            loc[1]+=pr*F(s[2*sign+1],n)
    eta=sum(abs(used-F(b,a+b)*mass) for mass,used in groups.values())
    if (a,b)==(9,1):
        assert 20*eta**2<=11*J
        if n>=4:
            assert 320760*J>=1
    return len(states),J,eta


def marginal_paths(schedule):
    # Sum over resident cells and all arriving parities. The first bit of
    # each incoming pair has been integrated out, exactly.
    seen=defaultdict(int)
    for init in product(range(4),repeat=4):
        for bits in product(range(2),repeat=2*len(schedule)):
            pop=list(init)
            film=[]
            for t,(i,j,k) in enumerate(schedule):
                a,b,c=pop[i],pop[j],pop[k]
                pop[i],pop[j],pop[k]=act((a,b,c,0,bits[2*t],0,bits[2*t+1]))[:3]
                film.append((a//2,b//2,c//2,pop[k]//2))
            seen[tuple(film)]+=9**(4+len(bits)-sum(x%2 for x in init)-sum(bits))
    assert sum(seen.values())==16*10**(4+2*len(schedule))
    return seen


def visible_odds():
    schedule=((0,1,2),(0,3,2),(2,0,1))
    f=marginal_paths(schedule)
    g=marginal_paths(schedule[::-1])
    assert len(f)==len(g)
    for path,m in f.items():
        rev=tuple((a,b,d,c) for a,b,c,d in path[::-1])
        k=sum((a!=c)-(a!=d) for a,b,c,d in path if a==b)
        assert m*9**max(0,-k)==g[rev]*9**max(0,k)
    return f'{len(f)} observed films, exact reversal odds after summing out the cells'


def csv_check():
    from pathlib import Path
    from csv import DictReader
    with Path(__file__).with_name('POPULATION.csv').open() as stream:
        rows=list(DictReader(stream))
    seen=set()
    levels={}
    for row in rows:
        k=(row['p'],int(row['seed']))
        w=int(row['window'])
        assert (k,w) not in seen and w in (1,2)
        seen.add((k,w))
        assert int(row['n'])==1024 and int(row['offers'])==122880
        old=1024 if w==1 else levels[k]
        levels[k]=int(row['final_stock'])
        assert levels[k]-old==int(row['net_repairs'])-int(row['net_input'])
        assert 0<=int(row['with_repaired_reader'])<=int(row['repairs'])<=int(row['changed'])
    assert seen=={((p,s),w) for p in ('1/10','1/8','3/20','1/2') for s in range(1,9) for w in (1,2)}
    return 'All 64 windows satisfy the stock identity'


def coupled_example():
    # One positive P followed by two positive F steps. D takes 0,2,1.
    values=[]
    for v in (0,-1,-2):
        bias=[2,v,v]
        rates=[(F(3)**k/(1+F(3)**k),1/(1+F(3)**k)) for k in bias]
        # Every edge is proposed equally often. Clear denominators.
        array=[[0]*3 for _ in range(3)]
        for i,(a,b) in enumerate(rates):
            j=(i+1)%3
            for l,r,z in [(i,j,a),(j,i,b)]:
                mass=60*z
                assert mass.denominator==1
                array[r][l]+=int(mass)
                array[l][l]-=int(mass)
        pi=solve([r+[0] for r in array[:2]]+[[1,1,1,1]])
        J=[(pi[i]*a-pi[(i+1)%3]*b)/3 for i,(a,b) in enumerate(rates)]
        assert min(pi)>0 and sum(pi)==1 and len(set(J))==1
        values.append(J[0])
    assert values[0]>0==values[1]>values[2]
    return 'Three-edge model, pivot rates at u=2 and v=0,-1,-2: '+', '.join(map(str,values))


def verify():
    if not __debug__:
        raise ValueError('Assertions are required')
    gates()
    out=[visible_odds(),csv_check(),coupled_example()]
    for n in (3,4,5,6):
        for a in (1,9):
            size,J,eta=stationary(n,a,1)
            out.append(f'N={n}, {size} histograms, fresh:spent={a}:1, J={float(J):.9f}, eta={float(eta):.9f}')
    return '\n'.join(out)


if __name__=='__main__':
    print(verify())
