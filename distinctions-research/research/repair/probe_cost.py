"""Enumerate the expected cost of every single switch time, without sampling.

The clock is departures and the hidden path is chosen in advance. A block
places its single probe uniformly, using the preceding fair directions.
At horizon m truncate the block (a probe beyond m is never paid).
"""
import csv
from functools import lru_cache
from pathlib import Path
from verify_learning import length
def legacy(t,j):
    return max(4,1 << ((t//(1+j)).bit_length()-1))

def profile(m,schedule):
    # count[t] = expected future probes after a switch has been observed
    count=[0.]*(m+2)
    for t in range(m,3,-1):
        L=schedule(t,1)
        count[t]=min(L,m-t+1)/L+(count[t+L]if t+L<=m else 0.)
    def ahead(t):
        if t>m:return 0.,0.
        L=schedule(t,0)
        n=min(L,m+1-t)
        # A switch occurred strictly before this block.
        return (n*(n-1)/2+n*(L-n))/L, n/L+(count[t+L]if t+L<=m else 0.)
    costs=[None]*(m+1)
    for slot in range(2,min(3,m)+1):
        wrong,extra=ahead(4)
        costs[slot]=(min(m+1,4)-slot+wrong,1+extra)
    t,q=4,1.
    while t<=m:
        L=schedule(t,0)
        n=min(L,m+1-t)
        nxt=t+L
        wrong,extra=ahead(nxt)
        for i in range(n):
            # If the probe is before the change, all remaining changed
            # departures in this block are wrong. Otherwise only the wait.
            err=(i*(n-i+wrong)+(n-i)*(n-i-1)/2+(L-n)*(n-i))/L
            probes=q+n/L+i*extra/L
            if nxt<=m:probes+=(n-i)*count[nxt]/L
            costs[t+i]=err,probes
        q+=n/L
        t=nxt
    return q,costs[2:]

def brute(m,flip,schedule):
    @lru_cache(None)
    def visit(t,b):
        if t>m:return 0.,0.
        L=schedule(t,b)
        wrong=probes=0.
        for i in range(L):
            guess=b
            for a in range(t,min(t+L,m+1)):
                if a==t+i:
                    guess=int(a>=flip)
                    probes+=1
                else:wrong+=int(guess!=(a>=flip))
            w,p=visit(t+L,guess)
            wrong+=w
            probes+=p
        return wrong/L,probes/L
    w,q=visit(4,0)
    return w+sum(t>=flip for t in [2,3]if t<=m),q+1

def test():
    cases=0
    for m in range(2,75):
        for fun in (length,legacy):
            q,results=profile(m,fun)
            assert brute(m,m+1,fun)==(0.,q)
            for pos,expected in enumerate(results,2):
                a=brute(m,pos,fun)
                assert max(abs(x-y)for x,y in zip(a,expected))<1.e-12
                cases+=1
    print(cases,'fixed switch times matched direct recursion')
    out=[['departures','schedule','stableProbes','stableErrors','worstFlipSlot',
          'ordinaryErrors','paidProbes','worstTotalErrors','meanAcrossFlipSlots']]
    for m in (64,256,1024,4096,16384,65536):
        for name,fn in [('paper',length),('old function',legacy)]:
            q,values=profile(m,fn)
            totals=[w+p/2 for w,p in values]
            j=totals.index(max(totals))
            out.append([m,name,q,q/2,2+j,*values[j],totals[j],sum(totals)/(m-1)])
    return out
if __name__=='__main__':
    import argparse,io
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    target=Path(__file__).with_name('probe_cost.csv')
    rows=test()
    text=io.StringIO()
    csv.writer(text,lineterminator='\n').writerows(rows)
    if args.write:target.write_text(text.getvalue())
    else:assert target.read_text()==text.getvalue()
    print(text.getvalue())
