"""Nonasymptotic two-time reconstruction on a sparse path with extra loops."""
from interference import np,expm,arrival_change
def run(h,t,s):
    n=len(h)
    def coeff(path,lengths):
        assert len(lengths)+1==len(path)
        k=2*len(lengths)-2
        z=0j
        for a in np.arange(2*k+1)*2*np.pi/(2*k+1):
            psi=np.eye(n,dtype=complex)[:,path[0]]
            for v,l in zip(path[1:-1],lengths[:-1]):
                assert v!=path[0]
                psi=expm(-1j*l*h)@psi
                psi[v]*=np.exp(1j*a)
                psi[path[0]]*=np.exp(-1j*a)
            value=arrival_change(h,psi,path[-1],lengths[-1])+(k==0)*(path[0]==path[-1])
            z+=np.exp(-1j*k*a)*value/(2*k+1)
        return z
    def single(t):
        q=np.array([[coeff([i,j],[t]).real for i in range(n)] for j in range(n)])
        assert np.min(q)>0
        return np.sqrt(q)
    # Deliberately choose the path 0-1-2-... as tree
    def init(t):
        m=single(t)
        U=np.zeros_like(m,dtype=complex)
        U[0,0]=m[0,0]
        for i in range(n-1):
            j=i+1
            U[j,j]=coeff([i,j,j],[t,t])/m[j,i]**2/U[i,i].conjugate()
            U[j,i]=m[j,i]
        return U
    U=init(t)
    def edge_step(i,j,V,s):
        p=[i]+list(range(j,i,-1 if j>i else 1))+[i]
        r=len(p)-2
        stay=V[i,i]*U[i,i]**r
        other=np.prod([U[b,a] for a,b in zip(p[1:],p[2:])])
        return coeff(p,[s]+[t]*r)/stay.conjugate()/other
    for i in range(n-1):U[i,i+1]=edge_step(i+1,i,U,t)
    for i in range(n):
        for j in range(n):
            if abs(i-j)>1:U[j,i]=edge_step(i,j,U,t)
    V=init(s)
    for i in range(n):
        for j in range(n):
            if i!=j:V[j,i]=edge_step(i,j,V,s)
    a,b=expm(-1j*t*h),expm(-1j*s*h)
    gauge=[1]
    for i in range(n-1):
        gauge.append(gauge[-1]*np.exp(-1j*np.angle(a[i+1,i]/a[0,0])))
    def fix(w):
        d=np.diag(gauge)
        return (d@w@d.conj().T)*np.exp(-1j*np.angle(w[0,0]))
    err=max(np.max(abs(U-fix(a))),np.max(abs(V-fix(b))))
    print('Two finite flight lengths, common gauge, largest entry error',f'{err:.5g}')
    assert err<1e-8
if __name__=='__main__':
    h=np.array([[0,1,0,1j,.7],[1,1,.7j,0,0],[0,-.7j,-1,-1,0],[-1j,0,-1,.3,.95],[.7,0,0,.95,.15]])
    assert np.allclose(h,h.conj().T)
    run(h,.57,.57*np.sqrt(2))
