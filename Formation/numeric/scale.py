"""Weaker coupling controls at the exact same terminal dates."""
from traffic import *
def scales(n,fast=False):
    c=9
    den=round(c*n/np.pi)
    measures=Measures(n,den*np.pi)
    for name,base in [('fixed',1.),('log',1./math.log(n)),('sqrt',n**(-.5)),('linear',1./n)]:
        num=max(1,round(base*den))
        h=num/den
        modes=('stripe',) if fast else ('stripe','flat')
        for mode in modes:
            # Subdivide propagation only for economy. Final times are pi*den
            # and pi*den-pi/(2h), independent of the subdivision.
            a=seed(n,mode)
            v=np.zeros((1,2*n)); v[0,:n]=a
            last=budget=0
            first=(2*num-1)*np.pi/(2*h)
            for t in [first/3,2*first/3,first]:
                v,b=evolve(n,v,last,t,h=h)
                last=t; budget+=b
            out=measures.measure(mode,c,2*num-1,last,v)
            t=np.pi*den
            v,b=evolve(n,v,last,t,h=h)
            back=measures.measure(mode,c,2*num,t,v)
            assert budget+b<1.e-14
            yield [n,mode,name,h,num,last,t,back[5],back[6],back[8],back[9],back[10],out[12],back[12],
                   out[12]-back[12],out[14],back[14],back[15],back[16]]
if __name__=='__main__':
    print('N,mode,hLaw,h,cycles,tOut,tEnd,net,speed,tvDark,chart3,chart5,PWout,PWend,V,W3out,W3end,modeB,jointB')
    for n in map(int,sys.argv[1:] or [48,96,144]):
        for r in scales(n):
            print(','.join(str(x) for x in r[:3])+','+','.join('%.9f'%x if not isinstance(x,int) else str(x) for x in r[3:]),flush=True)
