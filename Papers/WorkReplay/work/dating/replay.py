"""Static service on a bounded-run file. Python 3.10+, NumPy and SciPy."""
import os
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[name]='1'
import numpy as np
from itertools import groupby, product
from math import pi, sqrt, exp
from scipy.linalg import expm, solve_continuous_lyapunov, eigh

def norm(x): return np.linalg.norm(x,ord=2)
def adj(x): return x.conj().T

def legal(word):
    return all(n<=2 for n in [len(list(g)) for _,g in groupby(word)][1:-1])

def states(m):
    w=list(range(-m,0))+list(range(1,m+1))
    for r in range(1,2*m):
        a=min(r-1,2*m-1-r)
        direction=1 if r%2 else -1
        for off in range(-a,a+1,2):
            x=m-1+direction*off
            assert w[x]<0 and w[x+1]>0
            assert -w[x]+w[x+1]==r+1
            yield tuple(w),x,direction
            w[x],w[x+1]=w[x+1],w[x]
    yield tuple(w),m-1,0

def colors(w):
    return tuple(int(t>0) for t in w)

def vicinity(w,x):
    return ((None,None)+w+(None,None))[x:x+6]

def move(w,x,u,back=False):
    # Input: one bond and its pointer direction u. This routine uses colors only.
    if u==0:
        assert back
        return x,1
    u0=u
    if back: u=-u
    ahead=(x+2,x+3) if u>0 else (x-2,x-1)
    val=lambda j:w[j] if 0<=j<len(w) else None
    pair=tuple(val(j) for j in ahead)
    if pair==((1,0) if back else (0,1)):return x+2*u,u0
    # At the margin, the closest exterior color and existence of an end tell
    # which way the adjacent layer turns. Full width shrinks on either traversal.
    near=val(x+2 if u>0 else x-1)
    expanding=near is not None and near==int((u>0)!=back)
    v=vicinity(w,x)
    if not back and v==(1,1,0,1,0,0):return x,0
    if back and v==(0,0,0,1,1,1):return None
    return x+(u if expanding else -u),-u0

def paths():
    count=0
    for m in list(range(3,27))+[32,48]:
        S=list(states(m))
        assert len(S)==m*m+1
        assert len(set(colors(w) for w,_,_ in S))==len(S)
        table={}
        for k,((w,x,u),(v,y,s)) in enumerate(zip(S,S[1:])):
            assert abs(x-y)<=2 and legal(colors(w))
            assert move(colors(w),x,u)==(y,s)
            assert move(colors(v),y,s,True)==(x,u)
            assert move(colors(w),x,u,True)==(None if k==0 else S[k-1][1:])
            for a in (w,v):
                key=(x,vicinity(a,x))
                assert key not in table
                table[key]=k
        for k,(w,x,u) in enumerate(S):
            on=[table[j,vicinity(w,j)] for j in range(len(w)-1)
                if (j,vicinity(w,j)) in table]
            assert sorted(on)==[i for i in (k-1,k) if 0<=i<len(S)-1]
        assert colors(S[-1][0])==(1,)*m+(0,)*m
        count+=len(S)
    print('Cap-two tagged and untagged local paths. States checked',count)

def tridiag(b):
    return np.diag(b,1)+np.diag(b,-1)

def folded():
    print('Exact closed customer operation on every stage')
    for m in (3,5,9,12):
        d=m*m+1
        b=np.sqrt(1-(np.arange(1,d)/d)**2)
        P=np.diag([1.]+[0.]*(d-1))
        H=tridiag(b)
        U=expm(-1j*pi*d/2*(np.kron(np.eye(2),H)+np.kron([[0,1],[1,0]],P)))
        target=(-1j)**(2*d-1)*np.kron([[0,1],[1,0]],np.eye(d))
        assert norm(U-target)<1e-10
        for s in (.01,.25,.75):
            Q=expm(-1j*pi*d*s/2*(np.kron(np.eye(2),H)+np.kron([[0,1],[1,0]],P)))
            p=np.linalg.svd(Q[d:,:d],compute_uv=False)
            assert np.arcsin(np.minimum(1,p)).sum()<=pi*d*s/2+2e-5
        print('m',m,'d',d,'phase-correct full gate and angle budget passed')
    print('Fixed alphabet. eta=0.002, analytic norm bound 0.024')
    for m in (3,5,9,12):
        d=m*m+1
        c=1/sqrt(2)
        b=np.full(d-1,c)
        b[0]*=sqrt(2)
        H=tridiag(b)
        P=np.diag([1.]+[0.]*(d-1))
        E,W=eigh(H)
        assert np.allclose(E,2*c*np.cos((np.arange(d)[::-1]+.5)*pi/d))
        assert np.allclose(W[0]**2,1/d)
        eta=.002
        k=6*c*eta/(pi*pi*d)
        T=pi*d/(2*k)
        goal=(W*np.exp(-1j*T*E))@W.T
        err=[]
        for s in (-1,1):
            A,V=eigh(H+s*k*P)
            U=(V*np.exp(-1j*T*A))@V.T
            err.append(norm(U+1j*s*goal))
        assert max(err)<12*eta
        print('m',m,'d',d,'single-interval error %.6f'%max(err))

def customer():
    m=3
    S=list(states(m))
    d=len(S)
    H=tridiag(np.sqrt(1-(np.arange(1,d)/d)**2))
    P=np.diag([1.]+[0.]*(d-1))
    T=pi*d/2
    swap=np.eye(4)[[0,2,1,3]]
    E=np.kron([[0.,1.],[1.,0.]],np.eye(2))
    for b in (0,1):
        G=swap if b else np.eye(4)
        A=np.kron(H,np.eye(4))+np.kron(P,G)
        U=expm(-1j*T*A)
        for start in (.013,.28,.63,1.3):
            V=expm(-1j*T*start*A)
            Y=expm(-1j*T*(start+1)*A)
            assert norm(adj(V)@np.kron(np.eye(d),E)@V-
                        adj(Y)@np.kron(np.eye(d),G@E@G)@Y)<1e-10
        # Two actual uses with a revision of the first customer between them.
        assert norm(U@np.kron(np.eye(d),E)@U+
                    np.kron(np.eye(d),G@E@G))<1e-10
    count=0
    for bits in product(range(2),repeat=2*m+1):
        a=list(bits)
        witness=bits[m]
        carried={k:bits[i]^bits[i+1] for i,k in enumerate(S[0][0])}
        for k,(w,x,u) in enumerate(S):
            assert all(a[i]^a[i+1]==carried[label] for i,label in enumerate(w))
            assert (a[0]^int(sum(a[i]^a[i+1] for i,t in enumerate(w) if t<0)%2))==witness
            count+=1
            if k<d-1:a[x+1]^=a[x]^a[x+2]
    print('Display and carried controls',count,'both targets and intervening revisions passed')

def rigid():
    n=0
    for d in range(2,51):
        h=2/d
        b=np.sqrt(1-(np.arange(1,d)/d)**2)
        H=tridiag(b)
        P=np.diag([1.]+[0.]*(d-1))
        lo,hi=np.linalg.eigvalsh(H-P),np.linalg.eigvalsh(H+P)
        assert np.allclose(hi-lo,h)
        x=(hi+lo)/2
        assert np.allclose(np.diff(x),2*h)
        assert abs(np.var(x)+h*h/12-1/3-b[0]**2)<1e-11
        for r in range(1,d):
            y=x.copy()
            y[r:]+=2*h
            assert np.var(y)+h*h/12-1/3>1
            n+=1
    print('Rigid minimum period. Enlarged-gap exclusions',n)

def angle():
    rng=np.random.default_rng(407)
    n=0
    for d,r in ((8,2),(10,4),(12,7)):
        for _ in range(25):
            H=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            H=(H+adj(H))/(2*sqrt(d))
            C=np.linalg.svd(H[r:,:r],compute_uv=False).sum()
            for T in (.02,.3,1,3):
                U=expm(-1j*T*H)
                p=np.linalg.svd(U[r:,:r],compute_uv=False)
                assert np.arcsin(np.minimum(1,p)).sum()<=C*T+1e-9
                n+=1
    print('Random angle-transport checks',n)

def monitored():
    print('Repeated monitored gate. Moment-optimal nearest-neighbor path')
    for d in (2,3,6,12,48):
        k=1.4
        g=1.
        b=g*np.sqrt((d-1-np.arange(d-1))/(d-1))
        H=tridiag(b)
        P=np.diag([1.]+[0.]*(d-1))
        M=-1j*H-k*P/2
        X=solve_continuous_lyapunov(adj(M),-np.eye(d))
        Y=np.diag([d/k]+[d/k+k*(d-1)/(4*g*g)]*(d-1))
        Y=Y+1j*(d-1)/(2*g*g)*(np.diag(b,1)-np.diag(b,-1))
        assert norm(X-Y)<1e-8
        mu=d/k
        cv2=2*np.trace(X).real/k/mu**2-1
        assert abs(cv2-(1+k*k*(1-1/d)**2/(2*g*g)))<1e-9
        S=[]
        for v in (.125,.5,1,2,4):
            A=expm(v*mu*M)
            S.append(np.linalg.norm(A,'fro')**2/d)
            assert S[-1]>=exp(-v)-1e-11
        print('d %3d CV^2 %.6f stationary residual at mean %.6f'%(d,cv2,S[2]))

def capped_return():
    print('Equal-density full cap-two graph, m=3. Diagonal dephasing and hazard k=1')
    W=[''.join(w) for w in product('01',repeat=6) if w.count('1')==3 and legal(w)]
    d=len(W)
    H=np.zeros((d,d))
    for i,w in enumerate(W):
        for j in range(len(w)-1):
            v=w[:j]+w[j:j+2][::-1]+w[j+2:]
            if v!=w and v in W:H[i,W.index(v)]=1
    I=np.eye(d)
    P=np.diag([1]+[0]*(d-1))
    assert H[0].sum()==1 and W[0]=='000111'
    M=-1j*H-P/2
    for gamma in (.1,1.,3.):
        L=np.kron(M,I)+np.kron(I,M.conj())
        for j in range(6):
            z=np.diag([(-1)**int(w[j]) for w in W])
            L+=gamma*(np.kron(z,z)-np.eye(d*d))
        X=np.linalg.solve(-adj(L),I.ravel()).reshape(d,d)
        assert abs(X[0,0]-d)<1e-10
        cv2=2*np.trace(X).real/d**2-1
        assert cv2>=1+.5*(1-1/d)**2
        y=(expm(d*L)@I.ravel()).reshape(d,d)
        res=np.trace(y).real/d
        assert res>=exp(-1)
        print('gamma %.1f  d %d  CV^2 %.6f  stationary miss at mean %.6f'%(gamma,d,cv2,res))
    print('Poisson benchmark at mean %.6f'%exp(-1))

if __name__=='__main__':
    paths()
    folded()
    customer()
    rigid()
    angle()
    monitored()
    capped_return()
