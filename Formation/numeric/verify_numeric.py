"""Run the quick audit, or use --full to reproduce every archived row."""
import csv, math, sys
from traffic import ROOT, atlas_verify, reference, run, series, np
from distances import describe
from phase import sweep
from scale import scales
from growth import row
from strip import strip

def compare(label,reader,expected,full):
    with open(ROOT/(label+'.csv'),encoding='utf-8') as stream:
        data=list(csv.reader(stream))[1:]
    assert len(data)==expected,(label,len(data),expected)
    ns=sorted({int(r[0]) for r in data})
    if not full:ns=ns[:1]
    count=0
    for n in ns:
        archive=[r for r in data if int(r[0])==n]
        vals=list(reader(n))
        assert len(archive)==len(vals),(label,n,len(archive),len(vals))
        for r,a in zip(archive,vals):
            assert len(r)==len(a)
            for text,x in zip(r,a):
                if isinstance(x,str):assert text==x
                else:assert math.isclose(float(text),x,abs_tol=1.e-7,rel_tol=1.e-10),(label,n,text,x)
        count+=len(vals)
        if full:print('verified',label,n,len(vals),flush=True)
    return count

def main(full):
    if not __debug__:raise RuntimeError('Enable Python assertions')
    for n in (4,8,16):reference(n)
    atlas_verify()
    for n in (24,32):
        for (_,_,_,v,_),(_,_,_,w,_) in zip(series(n,'stripe',(1,3,6)),
                                          series(n,'stripe',(1,3,6),whole=True)):
            a=len(w)//2-len(v)//2
            u=np.zeros_like(w);u[a:a+len(v)]=v
            assert np.linalg.norm(w-u)<1e-10
    print('Both cut vs complete cycle checks passed',flush=True)
    tot=0
    for label,reader,count in [('traffic',run,192),('scale',scales,24),('growth',row,15),
                               ('phase',sweep,16),('distances',describe,12),('strip',strip,9)]:
        tot+=compare(label,reader,count,full)
    print('Numerical replay matched',tot,'rows with absolute tolerance 1e-7 and relative 1e-10')

if __name__=='__main__':
    assert sys.argv[1:] in ([],['--full'])
    main('--full' in sys.argv)
