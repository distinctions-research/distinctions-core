"""Terminal t≈N^(3/2), using the same generator from the first date."""
from traffic import *
def row(n):
    nominal=n**1.5
    den=round(nominal/np.pi)
    end=np.pi*den
    measures=Measures(n,end)
    dark=measures.measure('dark',0,2*den,end,None)
    yield [n,'dark','zero',0.,0,end,dark[5],dark[6],0.,dark[9],dark[10],0.,0.,0.,0.,0.]
    for mode,name in [('local','fixed'),('stripe','fixed'),('flat','fixed'),('flat','linear')]:
        num=den if name=='fixed' else max(1,round(den/n))
        h=num/den
        v=np.zeros((1,2*n)); v[0,:n]=seed(n,mode)
        last=budget=0
        first=(2*num-1)*np.pi/(2*h)
        for t in [first/4,first/2,3*first/4,first]:
            v,b=evolve(n,v,last,t,h=h)
            last=t; budget+=b
        out=measures.measure(mode,0,2*num-1,last,v)
        v,b=evolve(n,v,last,end,h=h)
        back=measures.measure(mode,0,2*num,end,v)
        assert budget+b<1.e-14
        yield [n,mode,name,h,num,end,back[5],back[6],back[8],back[9],back[10],
               out[12],back[12],out[12]-back[12],out[14],back[16]]
if __name__=='__main__':
    print('N,mode,hLaw,h,cycles,tEnd,net,speed,tvDark,chart3,chart5,PWout,PWend,V,W3out,jointB')
    for n in map(int,sys.argv[1:] or [64,100,144]):
        for r in row(n):
            print(','.join(str(x) for x in r[:3])+','+','.join('%.9f'%x if not isinstance(x,int) else str(x) for x in r[3:]),flush=True)
