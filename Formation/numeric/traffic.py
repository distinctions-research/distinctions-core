"""Unmeasured evolution from table zero. No apparatus is switched at output dates.
The full registered sector with one old word uses |k,x,old XOR incident(k,x)>.
Each call to the C++ recurrence follows the actual changing assignment f_k.
"""
import os
for var in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[var]='1'
import ctypes as C, math, tempfile, sys, subprocess
from pathlib import Path
from functools import lru_cache
from itertools import product
import numpy as np
from scipy.special import jv

ROOT=Path(__file__).resolve().parent
@lru_cache(None)
def load():
    # Build the Linux shared library locally for this process only.
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        lib=Path(tmp)/'segment.so'
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-shared','-fPIC',
                        '-o',str(lib),str(ROOT/'segment.cpp')],check=True,
                       env=dict(os.environ,TMPDIR=tmp))
        f=C.CDLL(str(lib)).segment
    vec=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    f.argtypes=[C.c_int]*4+[C.c_double]*2+[vec,vec,C.c_int]
    f.restype=None
    return f

def threshold(x,logeps):
    """Smallest integer m>x with I(m,x)>=logeps, plus its tilt."""
    d=max(1,int(x)+1)
    while True:
        a=math.acosh(d/x)
        if d*a-x*math.sinh(a)>=logeps: return d,a
        d+=1

def segment(n,v,t,kap=.4,h=1.,periodic=False,logeps=43.):
    assert t>0 and h>0 and kap>0
    m=len(v)//2
    x=(3*h+2*kap)*t
    order,tilt=threshold(x,logeps)
    # The first omitted coefficient has index order.
    degree=max(1,order-1)
    c=2.*jv(np.arange(degree+1),x)
    c[0]*=.5
    assert v.shape==(len(v),2*n)
    assert len(v)<=n*(n-1) and (periodic or len(v)%2==1)
    load()(n,-m,len(v)-m,int(periodic),h,kap,v,c,degree)
    return 2*math.exp(-logeps)/(1-math.exp(-tilt))

def evolve(n,v,t0,t1,kap=.4,h=1.,logeps=43.,whole=False):
    L=n*(n-1)
    # At all dates through t1, the exact component norm on either side of
    # |k|>=m is at most exp(-logeps), via graph distance on the cycle.
    m=threshold(2*kap*t1,logeps)[0]
    periodic=whole or m>=L//2
    count=L if periodic else 2*m+1
    assert len(v)<=count
    if count>len(v):
        y=np.zeros((count,2*n))
        a=count//2-len(v)//2
        y[a:a+len(v)]=v
        v=y
    gap=segment(n,v,t1-t0,kap,h,periodic,logeps)
    if not periodic: gap+=2*kap*(t1-t0)*math.exp(-logeps)
    return v,gap

def seed(n,name):
    i=np.arange(n)
    if name=='stripe':
        a=(-1.)**i; a[0]=0
    elif name=='local':
        a=1.*(i==n//2)
    elif name=='flat':
        a=np.ones(n)
    elif name=='sine':
        a=np.sin(np.pi*i/n)
    elif name=='sinestripe':
        a=np.sin(np.pi*i/n)*(-1.)**i
    elif name=='rando':
        a=np.random.default_rng(2000+n).choice([-1.,1.],n)
    else: raise ValueError(name)
    return a/np.linalg.norm(a)

def series(n,mode,steps=(1,3,6,9),kap=.4,h=1.,logeps=43.,whole=False):
    assert n%4==0
    a=seed(n,mode)
    v=np.zeros((1,2*n)); v[0,:n]=a
    last=budget=0.
    for c in steps:
        e=round(c*n*h/np.pi)
        for j in [2*e-1,2*e]:
            t=j*np.pi/(2*h)
            v,err=evolve(n,v,last,t,kap,h,logeps,whole)
            last=t; budget+=err
            assert np.max(np.abs(v))<=1.00000001
            assert abs(np.linalg.norm(v)-1)<1e-9
            yield c,j,t,v,budget

def reference(n,h=.77,kap=.4):
    """Build the full complex generator independently in original gauge."""
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import expm_multiply
    L=n*(n-1); d=2*n; row=[]; col=[]; data=[]
    for k in range(L):
        s,r=divmod(k,n-1)
        for i in range(n):
            # Generate each permanent and each assigned contact separately.
            for q in ([i,i+1]+([i+s+int(i+r>=n)] if i else [])):
                x=k*d+i;y=k*d+n+q%n
                row.extend([x,y]);col.extend([y,x]);data.extend([h,-h])
        for i in range(d):
            x=k*d+i;y=(x+d)%(L*d)
            row.extend([x,y]);col.extend([y,x]);data.extend([-1j*kap,-1j*kap])
    G=coo_matrix((data,(row,col)),shape=(L*d,L*d)).tocsr()
    a=np.zeros((L,d),complex)
    a[0,:n]=seed(n,'rando')
    worst=0
    for c,j,t,v,b in series(n,'rando',(1,3),kap,h):
        truth=expm_multiply(t*G,a.ravel(),traceA=0).reshape(L,d)
        test=np.zeros_like(truth)
        k=np.arange(len(v))-len(v)//2
        test[k]=v*((-1j)**(k%4))[:,None]
        worst=max(worst,np.linalg.norm(test-truth))
    assert worst < 2e-10, worst
    print('N=%d direct complex sparse check max norm discrepancy %.2g'%(n,worst))

def lifts(radius,center):
    """Infinite port-labeled honeycomb. Coordinates are (color,u,v)."""
    seen={(center,0,0)}
    front=seen.copy()
    vertical=set()
    for _ in range(radius):
        fresh=set()
        for a,u,v in front:
            b=1-2*a
            fresh|={(1-a,u,v),(1-a,u+b,v),(1-a,u,v+b)}
            # B endpoint of every vertical edge touching the interior.
            vertical.add((u,v-a))
        front=fresh-seen; seen|=front
    assert len(seen)==1+3*radius*(radius+1)//2
    return seen,vertical

def atlas(n,k,radius,center):
    """Rows of exact affine, port-preserving, centered-ball certificates.
    A row is true at every root where *some* local slope b works.
    """
    s,r=np.divmod(k,n-1)
    seen,need=lifts(radius,center)
    ok=np.zeros((len(k),n),bool)
    roots=np.arange(n)
    for base in np.unique(s):
        ix=np.flatnonzero(s==base)
        cut=(n-r[ix])[:,None]
        for d in (0,1):
            b=base+d
            if len({(a,(u+b*v)%n) for a,u,v in seen})!=len(seen): continue
            src=np.array([(u+b*v)%n for u,v in need])
            images=(roots[None,:]+src[:,None])%n
            low=images.min(axis=0); high=images.max(axis=0)
            if d: ok[ix]|=(low>=cut)
            else: ok[ix]|=(low>=1)&(high<cut)
    return ok

def atlas_verify():
    count=0
    # Independent check follows each actual directed port in the candidate map.
    for n in (6,12,20):
        k=np.arange(n*(n-1))
        for R,center in product([1,2,3,4],[0,1]):
            seen,need=lifts(R,center)
            inside=lifts(R-1,center)[0]
            data=atlas(n,k,R,center)
            for t in k:
                s,r=divmod(int(t),n-1)
                f={i:(i+s+int(i+r>=n))%n for i in range(1,n)}
                g={j:i for i,j in f.items()}
                for root in range(n):
                    valid=False
                    for b in (s,s+1):
                        m={(a,u,v):(root+u+b*v)%n for a,u,v in seen}
                        if len({(a,m[a,u,v]) for a,u,v in seen})<len(seen): continue
                        good=True
                        for a,u,v in inside:
                            i=m[a,u,v]
                            if a==0:
                                good &= (i,(i+1)%n,f.get(i))==(m[1,u,v],m[1,u+1,v],m[1,u,v+1])
                            else:
                                good &= (i,(i-1)%n,g.get(i))==(m[0,u,v],m[0,u-1,v],m[0,u,v-1])
                            if not good: break
                        valid|=good
                    assert bool(data[t,root])==valid
                    count+=1
    print('Independent port checks',count)

class Measures:
    def __init__(self,n,max_t,kap=.4,logeps=43.):
        self.n=n; self.kap=kap; self.L=n*(n-1)
        self.m=min(self.L//2,threshold(2*kap*max_t,logeps)[0])
        ks=np.arange(-self.m,min(self.m+1,self.L//2))
        self.ks=ks
        self.c3=np.hstack([atlas(n,ks,3,d) for d in (0,1)])
        self.b3=self.c3[:,:n].mean(axis=1)
        self.b5=atlas(n,ks,5,0).mean(axis=1)
        # Sufficient bound from LXVI for all B roots at R=2, subtracting both seams.
        s=np.abs(ks//(n-1))
        self.suff=((s>=8)&(8*(s+2)<n))*np.maximum(0,1-(20*(s+2)+2)/n)
        assert np.all(self.b3>=-1e-15)
    def measure(self,mode,c,j,t,v):
        n=self.n; L=self.L
        if v is None:
            l=len(self.ks)
        else:
            l=len(v)
        z=slice(self.m-l//2,self.m-l//2+l)
        k=self.ks[z]
        p0=np.fft.ifft(np.exp(-2j*self.kap*t*np.cos(2*np.pi*np.arange(L)/L)))
        free=p0[k]*(1j**(k%4))
        assert np.linalg.norm(free.imag)<1e-10
        free=free.real
        if mode=='dark':
            p=free**2; W=hot=W3=modepop=ref=0.
        else:
            m=v*v; p=m.sum(axis=1)
            W=m[:,n:].sum()
            hot=(self.c3[z]*m).sum()
            W3=(self.c3[z,n:]*m[:,n:]).sum()
            # Projection onto a fixed B input only, and its coherent product
            # with the exact dark table wave. Neither checks W alone.
            projection=v[:,:n]@seed(n,mode)
            modepop=projection@projection
            ref=(projection@free)**2
        assert abs(p.sum()-1)<1e-9
        d=np.abs(k)
        net=p[d>=n].sum()
        sign=p[k>0].sum()-p[k<0].sum()
        spread=(p@d)/t
        tv=.5*np.abs(p-free**2).sum()
        return [n,mode,c,j,t,net,spread,sign,tv,p@self.b3[z],p@self.b5[z],
                p@self.suff[z],W,hot,W3,modepop,ref]
HEADER='N,mode,c,j,t,net,speed,signBias,tvDark,chart3,chart5,cert2,PW,matter3,W3,modeB,jointB'
def run(n,modes=('stripe','local','flat','sine','rando'),steps=(1,3,6,9),kap=.4):
    times=[round(c*n/np.pi)*np.pi for c in steps]
    measures=Measures(n,max(times),kap)
    records=[]
    for c,t in zip(steps,times):
        j=round(2*t/np.pi)
        for q in [j-1,j]:
            records.append(measures.measure('dark',c,q,np.pi*q/2,None))
    for mode in modes:
        bound=0
        for c,j,t,v,b in series(n,mode,steps,kap):
            records.append(measures.measure(mode,c,j,t,v))
            bound=max(bound,b)
        assert bound<1e-14
    return records

def printrow(record):
    print(','.join(str(x) for x in record[:4])+','+','.join('%.9f'%x for x in record[4:]),flush=True)

if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='check':
        for n in (4,8,16):reference(n)
        atlas_verify()
        for n in (24,32):
            for (c,j,t,v,b),(_,_,_,w,_) in zip(series(n,'stripe',(1,3,6)),
                     series(n,'stripe',(1,3,6),whole=True)):
                a=len(w)//2-len(v)//2
                gap=np.linalg.norm(w[a:a+len(v)]-v)
                assert gap<1e-10
            print('Uncut cycle and truncated calculation agree N=%d'%n)
    else:
        print(HEADER)
        for n in map(int,sys.argv[1:] or [48,96,144,192]):
            for rec in run(n):printrow(rec)
