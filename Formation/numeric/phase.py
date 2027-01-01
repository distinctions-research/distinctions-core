"""Observed white-side phasing over the last nominal period before t~9N."""
from traffic import *
def sweep(n):
    c=9
    den=round(c*n/np.pi)
    K=18
    for name,base in [('fixed',1.),('log',1./math.log(n)),('sqrt',n**(-.5)),('linear',1./n)]:
        num=max(1,round(base*den))
        h=num/den
        for mode in ('stripe','flat'):
            v=np.zeros((1,2*n)); v[0,:n]=seed(n,mode)
            last=budget=0
            first=(num-1)*np.pi/h
            for t in [first/3,2*first/3,first]:
                v,b=evolve(n,v,last,t,h=h)
                last=t; budget+=b
            raw=[]
            for i in range(K):
                t=(num-1+(i+1)/K)*np.pi/h
                v,b=evolve(n,v,last,t,h=h)
                last=t; budget+=b
                assert abs(np.linalg.norm(v)-1)<1.e-9
                raw.append(np.linalg.norm(v[:,n:])**2)
            assert budget<1.e-14
            dft=4*np.abs(np.fft.fft(raw))/K
            yield [n,mode,name,h,num,raw[K//2-1]-raw[-1],max(raw)-min(raw),dft[1],dft[3]]+raw
if __name__=='__main__':
    print('N,mode,hLaw,h,cycles,V,range,A1,A3,'+','.join('P%02d'%j for j in range(1,19)))
    for n in map(int,sys.argv[1:] or [48,96]):
        for r in sweep(n):
            print(','.join(str(x) for x in r[:3])+','+','.join('%.9f'%x if not isinstance(x,int) else str(x) for x in r[3:]),flush=True)

