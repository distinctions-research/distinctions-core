"""One local excitation. Distinguish displacement on present and original graph."""
from traffic import *
from collections import deque

def dists(n,k):
    s,r=divmod(k,n-1)
    graph=[[] for _ in range(2*n)]
    for i in range(n):
        for p in ([i,i+1]+([i+s+int(i+r>=n)] if i else [])):
            v=n+p%n
            graph[i].append(v)
            graph[v].append(i)
    a=n//2
    dst=[-1]*(2*n); dst[a]=0
    q=deque([a])
    while q:
        x=q.popleft()
        for y in graph[x]:
            if dst[y]<0:
                dst[y]=dst[x]+1; q.append(y)
    assert min(dst)>=0
    return dst

def describe(n):
    tmax=round(9*n/np.pi)*np.pi
    measures=Measures(n,tmax)
    ds=np.asarray([dists(n,int(k)) for k in measures.ks])
    d0=ds[measures.m]
    assert d0.max()==n
    for c,j,t,v,b in series(n,'local'):
        if j%2:continue
        z=slice(measures.m-len(v)//2,measures.m-len(v)//2+len(v))
        probs=v*v
        row=measures.measure('local',c,j,t,v)
        e0=(probs*d0).sum()
        e1=(probs*ds[z]).sum()
        far=d0>=n//2
        joint=(probs*far*measures.c3[z]).sum()
        yield [n,c,t,row[5],row[6],e0,e1,e0/n,e1/n,probs[:,far].sum(),joint,
               row[13],(probs*(ds[z]>=n//2)).sum()]
if __name__=='__main__':
    print('N,c,t,net,speed,Dinitial,Dpresent,DinitialN,DpresentN,far0,far0chart3,matter3,farPresent')
    for n in map(int,sys.argv[1:] or [48,96,144]):
        for r in describe(n):
            print(','.join(str(x) for x in r[:2])+','+','.join('%.9f'%x for x in r[2:]),flush=True)
