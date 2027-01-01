"""Worst-case recovery of one population average from others. Requires NumPy and SciPy."""
import numpy as np
from scipy.optimize import linprog

def recover(V,u,eta=0.):
    V=np.asarray(V,dtype=float)
    u=np.asarray(u,dtype=float)
    n,m=V.shape
    if eta<0 or not n or not m or u.shape!=(n,):raise ValueError('Check V, u and eta')
    # Variables a+, a-, intercept, residual.
    D=np.column_stack((V,-V,np.ones(n)))
    A=np.column_stack((np.vstack((D,-D)),-np.ones(2*n)))
    p=linprog(np.r_[np.full(2*m,eta),0.,1.],A_ub=A,b_ub=np.r_[u,-u],
              bounds=[(0,None)]*(2*m)+[(None,None),(0,None)],method='highs')
    # Independent populations, with the same noise ball intersection condition.
    M=np.column_stack((V.T,-V.T))
    eq=np.kron(np.eye(2),np.ones((1,n)))
    q=linprog(np.r_[-u,u],A_ub=np.vstack((M,-M)),b_ub=np.full(2*m,2*eta),
              A_eq=eq,b_eq=np.ones(2),bounds=(0,None),method='highs')
    if not (p.success and q.success):raise ValueError((p.message,q.message))
    a=p.x[:m]-p.x[m:2*m];b=p.x[-2]
    mu=q.x[:n];nu=q.x[n:]
    upper=np.max(abs(u-V@a-b))+eta*sum(abs(a))
    lower=u@(mu-nu)/2
    assert np.isclose(mu.sum(),1) and np.isclose(nu.sum(),1)
    assert min(mu.min(),nu.min())>=-1e-7 and np.max(abs(V.T@(mu-nu)))<=2*eta+1e-7
    assert np.isclose(upper,lower,rtol=1e-6,atol=2e-7)
    return dict(error=float(upper),weights=a,intercept=float(b),mu=mu,nu=nu)

def check():
    V=np.array([[0,0],[0,1],[1,0],[1,1]],float)
    u=np.array([0,1,1,0],float)
    for alpha in (0.,.01,.5):
        X=np.column_stack((V,alpha*u))
        for eta in (0.,.001,.005,.01):
            r=recover(X,u,eta)
            expected=min(.5,eta/alpha) if alpha else .5
            assert abs(r['error']-expected)<1e-7
            if alpha==0. and eta==0.:
                print('Hidden disagreement',r['mu'],r['nu'])
            print('Signal',alpha,'noise',eta,'optimal error',round(r['error'],8))
    rng=np.random.default_rng(761)
    for _ in range(24):
        sub=rng.uniform(size=(12,4))
        mid=rng.uniform(size=(12,3))
        goal=rng.uniform(size=(12,1))
        # Modulus at t using the worst of the scalar target columns
        def omega(X,U,t):
            return 2*max(recover(X,v,t/2)['error'] for v in U.T)
        t=float(rng.random()*.1)
        assert omega(sub,goal,t)<=omega(mid,goal,omega(sub,mid,t))+1e-6
    print('Recovery duality and composition checks passed')
if __name__=='__main__':check()
