"""Finite checks of the two-history converse. Python 3.11+ and NumPy 2."""
from itertools import product
import numpy as np
import math

I=np.eye(2)
J=np.array([[0,-1],[1,0]])
alpha=(5**.5-1)/2
def near(a,b,tol=1e-10):
    np.testing.assert_allclose(a,b,atol=tol,rtol=1e-11)
def dagger(x):return x.conj().T
def unit(i,j):return np.outer(I[i],I[j])
def adjoint_set(auxiliary):
    filters=[np.eye(4,dtype=int)]
    for i,j in ([(0,0),(0,1),(1,1)] if auxiliary else [(0,0),(0,1)]):
        filters.extend([np.kron(unit(i,j),I),np.kron(I,unit(i,j))])
    return {tuple((p.T@q).astype(int).ravel())for p,q in product(filters,repeat=2)}
def count_products():
    flat=lambda x:tuple(x)
    units={flat(u):j for j,u in enumerate(np.eye(16,dtype=int))}
    found={}
    terms=adjoint_set(False)
    assert np.linalg.matrix_rank(np.array(list(terms)))==14
    stage={tuple(np.zeros(16,dtype=int))}
    for terms_used in range(1,4):
        stage={tuple(v+w*s)for v in np.array(list(stage))for w in np.array(list(terms))for s in [1,-1]}
        for u in units:
            if u in stage:found.setdefault(units[u],terms_used)
    assert sorted(set(units.values())-set(found))==[3,12]
    assert found[15]==3 and list(found.values()).count(1)==7 and list(found.values()).count(2)==6
    assert sum(v*v for v in found.values())==40
    more=adjoint_set(True)
    assert {units[u]for u in more&set(units)}==set(found)
    print('14 units. Products used once, twice, three times:',[sum(x==i for x in found.values())for i in (1,2,3)])
    print('Missing with two terms among original products:',[divmod(j,4) for j in sorted(set(range(16))-{j for j,k in found.items()if k<=2})])
def ket(phi):return np.array([np.cos(np.pi*phi),np.sin(np.pi*phi)])
def choose(n):
    ids=np.flatnonzero((2*np.arange(n)*alpha)%1<=.25)
    phi=((n-2*ids)*alpha)%1
    arc=(2*ids*alpha)%1
    assert len(ids)>=n//5 and list(ids[:2])==[0,1]
    gap=np.diff(np.sort(arc))
    assert gap.min()>=1/(6*n)-1e-10
    return phi
def mix(rng,d,scale):
    h=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    h=h+dagger(h)
    val,basis=np.linalg.eigh(h)
    return (basis*np.exp(1j*val*scale/max(abs(val))))@dagger(basis)
def check_blocks(V,w,programs,baths):
    # A common physical isometry on an incoming program followed by V_x.
    dim,m=w[0].shape[1],len(baths)
    V0,V1=V[:,:2],V[:,2:]@J
    R0,R1=V0[:2],V1[2:]
    A0,A1=np.kron(unit(0,0),I),np.kron(unit(0,1),I)
    chi=[[v@u for u in w]for v in (V0,V1)]
    # Unrotate AB, then undo the label-specific control on B. Matched
    # 00 is the sole zero outcome in those coordinates.
    columns=np.zeros((4,dim,dim),complex)
    for j,b in enumerate(baths):
        columns[:,j,j]=V0@b
    Z=columns.reshape(4*dim,dim)
    near(dagger(Z)@Z,np.eye(dim))
    def wrong(x,y):
        v=x.ravel()
        p=Z@(dagger(Z)@v)
        err=v-p if y==0 else p
        return np.vdot(err,err).real
    err=0
    for h,b in enumerate(baths):
        for y in (0,1):
            assert wrong(chi[y][h],y)<1e-20
            for operators in ((A0,A1),[np.kron(I,np.outer(b,v)) for v in I]):
                err=max(err,sum(wrong(p@chi[y][h],y)for p in operators))
    d=4*np.sqrt(14*err)
    assert 1e-10<d<=.001
    for R in [R0,R1]:assert np.linalg.svd(R,compute_uv=False)[-1]>=.2
    eig=[]
    for h,b in enumerate(baths):
        G=w[h]@dagger(w[h])
        u=np.linalg.eigh(G)[1][:,-1]
        for actual,target in [(R0@u,b),(R1@u,J@b)]:
            ph=np.vdot(target,actual);ph/=abs(ph)
            assert np.linalg.norm(actual-ph*target)<=6*d
        eig.append(u)
    for h,k in product(range(m),repeat=2):
        for x,y in product(range(2),repeat=2):
            lhs=dagger(chi[x][h])@chi[y][k]
            near(lhs,(x==y)*dagger(w[h])@w[k])
        G=w[k]@dagger(w[h])
        overlap=np.vdot(programs[:,h],programs[:,k])
        near(np.trace(G),overlap)
        C=R1@G@dagger(R0)
        x=A1@chi[1][k]
        near(np.trace(C),np.vdot(A0@chi[0][h],x))
        pairs=[np.vdot(np.kron(I,np.outer(baths[h],v))@chi[0][h],x) for v in I]
        near(baths[h]@C,pairs)
        assert abs(np.trace(C))<=d and np.linalg.norm(pairs)<=d
        uh,uk=eig[h],eig[k]
        c=np.vdot(uh,G@uk)
        assert np.linalg.svd(G-c*np.outer(uh,uk.conj()),compute_uv=False).sum()<=132*d
        assert abs(overlap)*abs(baths[k]@J@baths[h])<=277*d
    return m*m
def tilted():
    rng=np.random.default_rng(301250)
    count=0
    for n in [8,15,30,43,57]:
        phi=choose(n)
        b=np.array([ket(a)for a in phi])
        m=len(b)
        # A legal family of strongly private writes. Programs can overlap.
        # The program basis j writes b_j in B and remembers j in scratch.
        for delta in (1e-8,1e-7,1e-6):
            P=mix(rng,m,.41)+delta*mix(rng,m,.7)
            # Make genuinely nonorthogonal vectors, then use a common unitary
            # so each supported orientation can still be read accurately.
            U=mix(rng,m,.2)
            a=np.eye(m)+delta*P
            a=a/np.linalg.norm(a,axis=0)
            P=U@a
            assert np.abs(dagger(P)@P-np.eye(m)).max()>1e-12
            w=[b.T*z for z in (dagger(U)@P).T]
            V=mix(rng,4,delta)
            count+=check_blocks(V,w,P,b)
    print('Complex program pairs with joint erasure, both resets, both cross blocks and physical overlap bound',count)
def padded():
    # No FFT. Evolve the mode state using both signed pulse directions.
    # A clean write and read must uncompute the complete program and work.
    rng=np.random.default_rng(603019)
    ncases=0
    for n in [1,2,3,4,7,12,21,34,55]:
        j=np.arange(n);grid=np.arange(2*n)/(2*n)
        amp=np.sqrt(2/(n+1))*np.sin((j+1)*np.pi/(n+1))
        W=np.exp(-2j*np.pi*np.outer(grid,j))/np.sqrt(2*n)
        near(dagger(W)@W,np.eye(n))
        for t in [0,1,2,7,19,37,97,198]:
            for b in [np.ones(t),-np.ones(t),rng.integers(-1,2,size=t)]:
                angle=alpha*sum(b)
                p=amp.astype(complex)
                for direction in b:p*=np.exp(2j*np.pi*alpha*direction*j)
                y=W@p
                near(np.vdot(y,y),1.)
                near(dagger(W)@y,p)
                expected=0
                for x,q in zip(grid,y):
                    # B hit of the logical zero. A is zero and the
                    # decoder reports zero iff B passes its projector.
                    expected+=abs(q)**2*(1-abs(ket(angle)@ket(x))**2)
                near(expected,(1-np.cos(np.pi/(n+1)))/2)
                ncases+=1
    print('Padded reads after signed histories',ncases)
def packing():
    for n in list(range(5,401))+[1000,3001,8192,16381,65536]:
        ph=choose(n)
        if n<300:
            delta=np.sort(np.mod(n*alpha-ph,1.0).round(11)%1)
            # Use explicit unwrapped phases to avoid the branch cut.
            x=(2*np.arange(n)*alpha)%1
            x=np.sort(x[x<=.25])
            s=abs(np.sin(np.pi*(x[:,None]-x)))
            idx=np.arange(len(x))
            assert np.all(s+2.e-11>=abs(idx[:,None]-idx)/(3*n))
    print('Packing checked at 401 horizons through 65,536')
if __name__=='__main__':
    count_products()
    packing()
    tilted()
    padded()
