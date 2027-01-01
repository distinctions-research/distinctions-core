"""Exact arithmetic and enumeration. Standard library only. Python 3.10+."""
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache
from math import comb,prod,log2,sqrt

def tail(t,p,k):
    if t<k:return F(0)
    return 1-sum(comb(t,i)*p**i*(1-p)**(t-i) for i in range(k))
def det(mat):
    a=[list(map(F,row)) for row in mat]
    sign=1
    for i in range(len(a)):
        pivot=next((j for j in range(i,len(a)) if a[j][i]),None)
        if pivot is None:return 0
        if pivot!=i:a[i],a[pivot]=a[pivot],a[i];sign*=-1
        for j in range(i+1,len(a)):
            rat=a[j][i]/a[i][i]
            a[j]=[x-rat*y for x,y in zip(a[j],a[i])]
    return sign*prod(row[i] for i,row in enumerate(a))

def horizon():
    count=0
    for r,h,p in product(range(1,7),[1,2,3,7],[F(1,2),F(1,5),F(1,31)]):
        q=1-p
        T=[[tail(h*j,p,k) for k in range(1,r+1)] for j in range(1,r+1)]
        R=r*(r-1)//2
        assert det(T)==q**((h-1)*R)*(h*p)**R*(1-q**h)**r
        count+=1
    print('Exact rare-chain determinant checks',count)
    for r in range(1,11):
        z=[1]+[0]*r
        for H in range(51):
            assert sum(z[:r])==comb(H+r-1,r-1)
            assert z[r]==comb(H+r-1,r)
            z=[sum(z[:j+1]) for j in range(r+1)]
    p=F(1,100)
    assert p*tail(2,p,2)==F(1,10**6)
    print('Two-tick gap with independent vs informed continuation',p**3,p**2)
    for H in (3,4,100,200,400,800):print('Silent stages',H,float(tail(H,p,4)))

def quantum():
    # Exact Gaussian rationals encoded as (real,imaginary).
    def z(a,b=0):return F(a),F(b)
    def conj(a):return (a[0],-a[1])
    def mul(a,b):return z(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def add(a,b):return z(a[0]+b[0],a[1]+b[1])
    def mm(A,B):
        return [[add(mul(A[i][0],B[0][j]),mul(A[i][1],B[1][j])) for j in range(2)] for i in range(2)]
    def adj(A):return [[conj(A[j][i]) for j in range(2)] for i in range(2)]
    def sm(s,A):return [[mul(z(s),a) for a in row] for row in A]
    def tr(A):return add(A[0][0],A[1][1])
    L=sm(F(1,4),[[z(1),z(1,1)],[z(0),z(0,2)]])
    X=sm(F(1,32),[[z(4),z(-5,15)],[z(-5,-15),z(-4)]])
    assert tr(mm(L,adj(L)))==z(F(7,16)) and tr(mm(X,X))==z(F(532,1024))
    a=[];Z=X
    for _ in range(9):
        x,y=tr(Z);assert not y;a.append(x)
        Z=mm(mm(L,Z),adj(L))
    assert a[:4]==[0,0,0,F(-21,8192)]
    print('Qubit trace moments',a[:4])
    for p in [F(1,2),F(1,100),F(1,10**6)]:
        Z=X;s=[tr(X)[0]]
        for t in range(1,9):
            W=mm(mm(L,Z),adj(L))
            Z=[[add(mul(z(1-p),u),mul(z(p),v)) for u,v in zip(row,other)] for row,other in zip(Z,W)]
            x,y=tr(Z);assert not y
            s.append(x)
            assert x==sum(comb(t,j)*p**j*(1-p)**(t-j)*a[j] for j in range(t+1))
        gap=lambda t:(abs(s[t])+sum(abs(s[i]-s[i-1]) for i in range(1,t+1)))/2
        assert gap(2)==0 and gap(3)==p**3*abs(a[3])
        if p==F(1,10**6):assert abs(gap(8)/gap(3)-comb(8,3))<F(1,1000)
        print('Qubit p, D8/D3',p,float(gap(8)/gap(3)))

def feedback():
    for b in [2,3]:
        for H in range(1,6):
            B=b**(H-1)
            # The first action is immaterial. Every response vector is tried.
            seq=list(product(range(b),repeat=H-1))
            fixed=max(sum(cue==plan for cue in seq) for plan in seq)
            responsive=sum(tuple(o for o in cue)==cue for cue in seq)
            assert fixed==1 and responsive==B
    print('Cue example fixed/feedback counts checked')

def discovery_formula(B,R):
    if not B:return 1
    Fbest=prod(B)
    if R>1:
        for i in range(1,len(B)):
            Fbest=min(Fbest,prod(B[:i])-1+discovery_formula(B[i:],R-1))
    return Fbest

def exhaustive(B):
    """All first batches, partition surviving positives, recurse on possible subbatches.
    The task is to query the actual leaf. Broken worlds imply the same requirement.
    """
    leaves=list(product(*(range(k) for k in B)))
    N=len(leaves)
    nodes={sum(1<<j for j,x in enumerate(leaves) if x[:k]==leaf[:k])
           for leaf in leaves for k in range(1,len(B)+1)}
    @lru_cache(None)
    def solve(pool,R):
        best=pool.bit_count()
        if R==1 or best<=2:return best
        # Nontrivial prefix tests and full-word probes. A prefix singleton
        # is dominated by the full-word probe returning the same answer.
        options=sorted({p & pool for p in nodes}-{0,pool})
        for n in range(1,best):
            if n+1>=best:break
            for queries in combinations(options,n):
                parts=[pool]
                for probe in queries:
                    if probe.bit_count()==1:parts=[m & ~probe for m in parts if m & ~probe]
                    else:parts=[w for m in parts for w in (m&probe,m&~probe) if w]
                if not parts:cost=n
                else:cost=n+max(solve(w,R-1) for w in parts)
                best=min(best,cost)
                if best==n+1:break
        return best
    for R in range(1,len(B)+1):
        actual=solve(2**N-1,R);theory=discovery_formula(B,R)
        assert actual==theory,(B,R,actual,theory)
    return len(B)
def discovery():
    cases=[(2,2),(2,3),(3,2),(2,2,2),(2,5),(4,2),(2,2,3),(3,2,2),(2,3,2)]
    print('Exact discovery optima by batch search',sum(exhaustive(B) for B in cases))
    for R,literal in [(1,16777216),(2,8191),(3,766),(4,253),(6,91),(8,57),(12,37),(24,25)]:
        assert 1+R*(2**(24//R)-1)==literal

def t_of_d(N,d):return N*d/(1+sqrt(1+N*(N-2)*d**2))
def cost(N,c,d):
    p=[(1+(N-1)*c+v*N*d)/(2*N) for v in (1,-1)]+[(1-c)/(2*N)]*(2*N-2)
    assert min(p)>-1e-13 and abs(sum(p)-1)<1e-10
    return sum(a*log2(2*N*a) for a in p if a>0)
def recursive(N,ds):
    c=h=1.
    for d in ds:
        c=max(d*t_of_d(N,d),c*(N*d/h-1)/(N-1))
        h=d
    return c,cost(N,c,h)
def nesting():
    def dist(N,t):return 2*t/(N+(2-N)*t*t)
    count=0
    for N in range(2,11):
        for lo,hi in combinations([F(i,20) for i in range(1,20)],2):
            dl,dh=dist(N,lo),dist(N,hi)
            c,d=(lo*dl)/(hi*dh),dl/dh
            entry=(1+(N-1)*c-N*d)/(2*N)
            assert (entry>=0)==(lo/hi<=1/(N-1-(N-2)*hi**2))
            if N==4 and lo==F(2,5) and hi==F(1,2):assert entry==F(-5,184)
            count+=1
    print('Exact nesting thresholds',count)
    for N,h,d in [(4,2/7,5/23),(16,.44,.21)]:
        direct=recursive(N,[d])[1];staged=recursive(N,[h,d])[1]
        assert staged>direct
        target=d**(N/(N-1))
        c,val=recursive(N,[d**(j/20000) for j in range(1,20001)])
        assert abs(c-target)<1e-5
        print('Drawers',N,'direct, two-level, dense cost',direct,staged,cost(N,target,d))

def main():
    horizon();quantum();feedback();discovery();nesting()
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
