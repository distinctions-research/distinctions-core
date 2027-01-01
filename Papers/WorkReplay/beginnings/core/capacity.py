"""Resistance brackets for three layers. The cg answer is only a
proposal. The upper certificate uses exact integral flux balancing on a
spanning tree. The lower certificate uses integer node voltages."""
from walls import *
from scipy.sparse.linalg import cg
from fractions import Fraction as F
S=10**11
def solve(A,r):
    x,info=cg(A,r,atol=1e-12,rtol=1e-12,maxiter=2000)
    assert info==0
    return x
def cert(M):
    states,A=graph(M)
    V=len(states);k=comb(M+2,3)
    b=np.zeros(V);b[0]=1
    lo=solve(A[:k,:k],b[:k])
    volts=list(map(lambda x:round(x*S),lo))+[0]*(V-k)
    assert volts[0]>0
    b[k:]=-1./(V-k)
    hi=np.r_[0.,solve(A[1:,1:],b[1:])]
    # Unit source, uniform sink, scaled by S times number of sinks.
    base=S*(V-k);force=[base]+[0]*(k-1)+[-S]*(V-k)
    edges=[(i,int(j)) for i in range(V) for j in A.indices[A.indptr[i]:A.indptr[i+1]] if i<j]
    e=sum((volts[i]-volts[j])**2 for i,j in edges)
    lower=F(volts[0]**2,e)+F(1,M+1)
    flow={}
    for i,j in edges:
        f=round((hi[i]-hi[j])*base)
        flow[i,j]=f;force[i]-=f;force[j]+=f
    # Force an acyclic tree (some nodes have no incident lower index).
    tree={0:None};q=[0]
    for i in q:
        for j in A.indices[A.indptr[i]:A.indptr[i+1]]:
            j=int(j)
            if j not in tree:tree[j]=i;q.append(j)
    assert len(tree)==V
    for i in q[:0:-1]:
        j=tree[i];f=force[i]
        if j<i:flow[j,i]-=f
        else:flow[i,j]+=f
        force[j]+=f;force[i]=0
    assert not any(force)
    audit=[0]*V
    for (i,j),f in flow.items():audit[i]+=f;audit[j]-=f
    assert audit==[base]+[0]*(k-1)+[-S]*(V-k)
    tail=F(4,3*(M+1))-F(1,3*(M+1)*(M+2))
    upper=F(sum(f*f for f in flow.values()),base*base)+tail
    assert 1<=lower<=upper<=F(7,6)
    prob=lambda R:(1+1/(1+2*R))/2
    p,q=prob(upper),prob(lower)
    print(M,V,*['%.8f'%float(z) for z in (lower,upper,p,q)])
    if M==48:
        assert p>F(65,100) and q<F(2,3)
        print("Certified outward probability bracket in millionths",p.numerator*10**6//p.denominator,1+q.numerator*10**6//q.denominator)
if __name__=='__main__':
    print("M vertices R_lower R_upper P_lower P_upper (rounded)")
    for m in [2,4,8,16,32,48]:cert(m)
