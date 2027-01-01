"""Independent controls on packet leakage, activation, memory and geometry."""
from renewal import chart, resident
import numpy as np
from itertools import product
from math import pi,sqrt
def residual():
    checked=0;worst=0
    for n in (4,5,6,7,10,13,20):
        N=n-1
        for k in range(n*N):
            f,_=chart(n,k); g,_=chart(n,k+1)
            for i in range(1,n):
                for j in range(i+1,n+1):
                    u=np.zeros(n)
                    u[i:j]=(-1.)**np.arange(i,j)
                    v=np.zeros(n);v[f]=u[1:]
                    t=np.zeros(n);t[g]=u[1:]
                    p=u+np.roll(u,1);q=v+np.roll(v,-1)
                    worst=max(worst,q@q)
                    assert p@p==2 and q@q<=(6 if j-i==N else 4) and (t-v)@(t-v)<=2,(n,k,i,j,v)
                    if f[i-1:j-1]==[(f[i-1]+l)%n for l in range(j-i)]:
                        a=np.sin(pi*np.arange(1,j-i+1)/(j-i+1))*np.sqrt(2/(j-i+1))
                        v[f[i-1:j-1]]=a*u[i:j]
                        q=v+np.roll(v,-1)
                        assert abs(q@q-4*np.sin(pi/(2*(j-i+1)))**2)<1e-12
                    checked+=1
    print('Strip comparisons',checked,'max squared residual on W-to-B boundary',int(worst))
def phase():
    for n in [8,16,32]:
        for signs in ('stripe','flat','random'):
            x={'stripe':(-1.)**np.arange(n),'flat':np.ones(n),'random':np.random.default_rng(n).choice([-1,1],n)}[signs]
            x=x/np.sqrt(n)
            loss=np.linalg.norm(x+np.roll(x,1))
            if signs=='flat':assert abs(loss-2)<1e-10
            if signs=='stripe':assert loss==0
            if n==32:print('Permanent leakage',signs,'%.6f'%loss)
def block():
    # A logical bit is the parity, with all but the first physical bit
    # retained as gauge. All single flips act as X on the parity.
    for n in range(2,9):
        def code(x):return x.bit_count()%2,x>>1
        assert len(set(map(code,range(1<<n))))==1<<n
        for j in range(n):
            for x in range(1<<n):
                bit,rest=code(x)
                assert code(x^(1<<j))==(bit^1,rest^((1<<j)>>1))
    print('Logical action checked for 2 through 8 bits, every word and position.')
def outer():
    for n in [32,64,128,256]:
        L=n*(n-1)
        x=np.arange(L);E=2*np.cos(2*pi*x/L)
        for t in (n/4,3*n,n**1.5):
            p=abs(np.fft.ifft(np.exp(-1j*E*t)))**2
            assert np.isclose(p.sum(),1.)
            F=(x>=n)&(x<=L-n)
            s=x//(n-1);a=np.minimum(s,n-s)
            r=2
            good=(a>=2*r+4)&((2*r+4)*(a+2)<n)
            if n>=128:print('N=%d t=%.2f fired=%.8f shift_test=%.8f'%(n,t,p[F].sum(),p[good].sum()))
    # Exact finite mean on even cycle with a localized start.
    for n in range(3,30):
        L=n*(n-1);x=np.arange(L)
        law=(1-2/L)/L+((2*x)%L==0)/L
        good=law[(x>=n)&(x<=L-n)].sum()
        miss=(2*n-1)*(1-2/L)/L+1/L
        assert abs(good+miss-1)<1e-11
if __name__=='__main__':
    residual();phase();block();outer()
