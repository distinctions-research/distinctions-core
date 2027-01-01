"""Finite checks for The success probability of a sparse broadcast. Standard Python 3.10+."""
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(next(p for p in (root/'sparse', root.parent/'paper6'/'sparse',root.parent/'sparse') if (p/'algebra5.py').exists())))
from algebra5 import program,dependencies,task,verify
from last_bit import mat, mul, add, rank, inverse, cyclic

def constants():
    eps=Q(1,100)
    d=2*eps+12*eps**2
    assert d==Q('0.0212') and 2*d/(1-2*d)**2<3*d
    assert 9*d<1
    def root_bound(k,upper,guess,error):
        # Concavity excludes the entire interval [guess, upper].
        for t in (guess,upper):
            assert t-Q(k-1,k)*t*t>error
        return Q(k-1,2*k)*guess*guess
    p=Q('0.022')
    assert d+root_bound(4,15*d,Q('0.023'),d)<p
    u=5*p
    assert 6*u<1
    assert 4*p+root_bound(3,9*u,Q('0.121'),u)<Q('0.093')
    eta=p+3*Q('0.093')
    assert eta==Q('0.301') and 3*eta<1
    print('All exact rational loss bounds hold. Final retained gate density at least',1-3*eta/2)
def small():
    maps=list(product(range(4),repeat=4))
    permutations=linear=0
    for f in maps:
        affine=all(f[x]^f[y]^f[0]==f[x^y] for x in range(4) for y in range(4))
        linear+=affine
        if len(set(f))==4:
            permutations+=1
            assert affine
        for t in (1,2,3):
            diff=[f[x]^f[x^t] for x in range(4)]
            assert len(set(diff))==1 or max(diff.count(a) for a in set(diff))==2
    assert (permutations,linear)==(24,64)
    print('Four symbols: 256 functions, 768 derivatives, 64 affine maps, all 24 permutations affine.')
    # Pairing with a non-injective p in section 6.
    for p in maps:
        for d in (1,2,3):
            for t in (1,2,3):
                for v in range(4):
                    def move(a):
                        m,y,z=a
                        return (m^d,y,z) if p[m]==p[m^d] else (m^d,y^v,z^t)
                    for a in product(range(4),repeat=3):
                        b=move(a)
                        assert b!=a and move(b)==a
                        assert (p[b[0]]==p[a[0]])==(b[1:]==a[1:])
    print('9216 gate pairings, every triple tested for a fixed-point-free involution.')
def witness():
    f,g,z=program()
    assert (len(f),len(g),len(z))==(12,25,8)
    s,eq,r=dependencies(f,g,z)
    assert (len(s),len(eq),len(r),sum(len(t) for _,t in eq))==(254,906,3,1829)
    m,n=task()
    assert (len(m),n)==(9111,5467)
    col=[0]*len(m)
    for i,w in enumerate(m):
        assert w>>i==1 and w.bit_count()<=3
        while w:
            j=w.bit_length()-1
            w^=1<<j
            col[j]+=1
    assert max(col)==3
    for k in range(1,11):
        assert verify(k)[0]==906
    A,B=mat(14,9,4,6),mat(3,4,6,11)
    T=mul(cyclic(B,3),inverse(cyclic(A,4)))
    assert add(mul(A,A),mul(B,mul(B,B)))==(10,10,0,0)
    assert rank(add(mul(A,B),mul(B,A)))==4
    assert rank(add(mul(T,A),mul(B,T)))<=1
    print('9111 rows, N=5467, weights at most 3. Verified all 906 dependencies on half the roots through n=10.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    constants()
    small()
    witness()
