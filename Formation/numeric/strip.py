"""Direct Theorem U comparison on the half-width sine envelope."""
from traffic import *

def strip(n):
    kap=.4
    w=n//2
    a=np.zeros(n)
    a[n//4+1:3*n//4+1]=np.sqrt(2/(w+1))*np.sin(np.pi*np.arange(1,w+1)/(w+1))
    for beta in (0.,.5,1.):
        h=kap*n**(-beta)
        m=round(3*(h/kap)*n**1.2/np.pi)
        end=m*np.pi/(3*h)
        out=(m-.5)*np.pi/(3*h)
        M=Measures(n,end,kap)
        v=np.zeros((1,2*n));v[0,:n]=a
        last=budget=0
        for t in [out/4,out/2,3*out/4,out,end]:
            v,b=evolve(n,v,last,t,kap,h)
            budget+=b;last=t
            if t==out:
                info=M.measure('flat',0,0,t,v)
                Wout=info[12];W3out=info[14]
            if t==end:
                info=M.measure('flat',0,0,t,v)
                k=np.arange(len(v))-len(v)//2
                L=n*(n-1)
                free=np.fft.ifft(np.exp(-2j*kap*t*np.cos(2*np.pi*np.arange(L)/L)))[k]
                free=free*(1j**(k%4))
                proj=v[:,:n]@a
                target=(-1.)**m*free.real
                overlap=target@proj
                err=math.sqrt(max(0,2-2*overlap))
                assert abs(np.linalg.norm(v)-1)<1.e-9 and budget<1.e-14
                yield [n,beta,h,m,t,kap*t/n,info[5],info[9],info[10],
                       Wout,info[12],W3out,overlap,overlap**2,err]

if __name__=='__main__':
    print('N,beta,h,m,tEnd,g,net,chart3,chart5,PWout,PWend,W3out,overlap,jointB,error')
    for n in map(int,sys.argv[1:] or [48,96,144]):
        for r in strip(n):
            print(','.join('%.9f'%x if not isinstance(x,int) else str(x) for x in r),flush=True)
