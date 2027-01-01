"""Closed unprimed Hamiltonian. No reset in the integration.
In the sector labeled by old flag word, amplitudes have basis
|k,x,old XOR incidence(k,x)>. Every hopping entry includes the
correct flag edit by the telescoping identity checked below.
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply
from itertools import product

def chart(n,k):
    s,r=divmod(k,n-1)
    return [(i+s+(i+r>=n))%n for i in range(1,n)],(s-r)%n

def bonds(n,k):
    return [(i,n+(i+d)%n) for i in range(n) for d in (0,1)]+[(i,n+j) for i,j in enumerate(chart(n,k)[0],1)]
def resident(n,k,x):
    return sum(1<<l for l,(a,b) in enumerate(bonds(n,k)) if a==x or b==x)
def local_checks():
    counts=edges=0
    for n in range(3,51):
        L=n*(n-1)
        f,v=list(range(1,n)),0
        seen=set()
        for k in range(L):
            assert (f,v)==chart(n,k)
            seen.add(tuple(f))
            ret=f[0] not in (0,1) and f[-1] not in (0,n-1)
            assert ret==(n<=k<=L-n)
            assert (ret and v==0)==(k!=0 and k%n==0)
            if k%n==0:assert f==[1+((i+k//n)%(n-1)) for i in range(n-1)]
            i=f.index((v-1)%n)
            f[i],v=v,f[i]
            counts+=1
        assert len(seen)==L
    for n in range(4,13,2):
        for k in range(n*(n-1)):
            e=bonds(n,k);el=bonds(n,k+1)
            for x in range(2*n):
                r=resident(n,k,x)
                ps=[((r>>(2*i))&3).bit_count()%2 for i in range(n)]
                assert sum(ps[::2])==sum(ps[1::2])==(x>=n)
                r2=resident(n,k+1,x)
                touched=sum(1<<l for l,((i,j),(a,b)) in enumerate(zip(e,el)) if j!=b and x in (j,b))
                assert r^r2==touched
                if x>=n:
                    j=x-n
                    assert {i for i,b in enumerate(ps) if b}=={j,(j-1)%n}
            for a,b in e:
                r=resident(n,k,a)^resident(n,k,b)
                d=sum(1<<l for l,(i,j) in enumerate(e) if (a==i)^(b==j))
                assert d==r
                edges+=1
    print('Neighbour certificates',counts,'matter edges with old flags',edges)

def exact(n,kap=0.4,m=3,initial=0):
    L=n*(n-1);D=2*n*L;w=n-1
    amps=(-1.)**np.arange(1,n)/np.sqrt(w)
    row=[];col=[];val=[]
    def term(i,j,c):
        row.extend((i,j));col.extend((j,i));val.extend((c,-np.conj(c)))
    a=np.zeros((L,2*n),complex)
    b=np.zeros_like(a)
    for k in range(L):
        o=k*2*n
        for i,j in bonds(n,k):term(o+i,o+j,1.)
        for j in range(2*n):term(o+j,(o+2*n+j)%D,-1j*kap)
        a[k,1:n]=amps
        b[k,n+np.array(chart(n,k)[0])]=amps
    G=coo_matrix((val,(row,col)),shape=(D,D)).tocsr()
    assert not (G+G.conj().T).nnz
    seed=np.zeros(L,complex);seed[initial]=1
    init=(seed[:,None]*a).ravel()
    def free(t):
        return np.fft.ifft(np.fft.fft(seed)*np.exp(-2j*kap*t*np.cos(2*np.pi*np.arange(L)/L)))
    run=expm_multiply(G,init,start=0,stop=m*np.pi,num=2*m+1,traceA=0.)
    worst=defect=0.;seq=[]
    branch=init
    for j,y in enumerate(run):
        t=np.pi*j/2
        goal=free(t)[:,None]*(np.cos(t)*a-np.sin(t)*b)
        err=np.linalg.norm(y-goal.ravel())
        bound=(np.sqrt(6)+2*np.sqrt(2)*kap)*t/np.sqrt(w)
        assert err<=bound+3e-10
        worst=max(worst,err)
        Y=y.reshape(L,2*n)
        miss=Y[:,n:] if not j%2 else Y[:,:n]
        assert abs(np.linalg.norm(y)-1)<1e-10
        seq.append(1-np.linalg.norm(miss)**2)
        defect=max(defect,1-seq[-1])
        if j:
            branch=expm_multiply(G*(np.pi/2),branch,traceA=0.)
            z=branch.reshape(L,2*n)
            if j%2:z[:,:n]=0
            else:z[:,n:]=0
            assert np.linalg.norm(branch-goal.ravel())**2+1-np.linalg.norm(branch)**2 <= bound**2+3e-10
    print('N=%d seed=%d dim=%d min_phase=%.8f final_overlap=%.8f all_tests=%.8f worst_norm=%.8f'%(
          n,initial,D,1-defect,abs(np.vdot(goal.ravel(),run[-1]))**2,np.linalg.norm(branch)**2,worst))
    return seq

def equal_time():
    for m in (2,5,10,20,50):
        w=m**4
        E=m*np.pi*(2+2*np.sqrt(2)*.4)/np.sqrt(w)
        print("m=%d w=%d unmeasured failure <=%.9f all-pass >=%.9f"%(m,w,min(1,E**2),max(0,1-E**2)))

if __name__=="__main__":
    local_checks()
    for n in (6,12,24,48):
        exact(n)
    exact(18,initial=121)
    equal_time()
