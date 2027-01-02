"""Gravity XXXV. Replays for Tests.md. Python 3 + NumPy."""
import numpy as np

adj = lambda a: a.conj().T
norm = np.linalg.norm
I = np.eye(2, dtype=complex)
X = I[::-1]
Z = np.diag([1, -1])
Y = 1j * X @ Z
paulis = [X, Y, Z]
rng = np.random.default_rng(3517)


def check(a, b, atol=2e-11):
    np.testing.assert_allclose(a,b,atol=atol,rtol=atol)


def unitary(d):
    return np.linalg.qr(rng.standard_normal((d,d)) + 1j*rng.standard_normal((d,d)))[0]


def loss(M, weights):
    """Bell loss and average wrong bit error. Both are subnormalized."""
    a = M.reshape(-1,2,len(weights),2)
    components = [np.einsum('ij,aibj->ab',P.conj(),a)/2 for P in paulis]
    x,y,z = [np.sum(np.abs(c)**2 @ weights) for c in components]
    return x+y+z, .5*(x+2*y+z)


def horizon():
    for q in (1, 2, 3, 5, 11, 32):
        D = q+1
        r = 2**(-.5/q)
        K = np.zeros((D,D),complex)
        L = np.zeros((2,D),complex)
        V = adj(L).copy()
        K[0,0] = r
        K[1:,1:] = np.diag(np.ones(q-1),1)
        K[-1,1] = -r**q
        L[0,0] = np.sqrt(1-r*r)
        L[1,1] = np.sqrt(1-r**(2*q))
        V[0,0] = 1
        V[1:,1] = r**np.arange(q)
        V[:,1] /= norm(V[:,1])
        check(adj(V)@V,I)
        check(adj(K)@K+adj(L)@L,np.eye(D))
        T = V.copy()
        total = 0
        for n in range(45*q):
            E = L @ T
            check(E, np.sqrt(1-r*r)*r**n * (I if n//q % 2 == 0 else Z))
            z,e = loss(E,np.ones(1))
            if n < q:
                check(z,0.)
            if n == q:
                assert z>1e-3
            total+=z
            T = K @ T
        check(total,1/3)
    print("Sharp horizon D-1, D in 2,3,4,6,12,33. First bad n=D-1. Total loss",total)


def scrambled():
    h = 4
    J = unitary(2*h)
    U = unitary(h)
    p = np.array([.17,.32,.48,.81])
    K = J @ np.kron(U @ np.diag(np.sqrt(p)),I) @ adj(J)
    L = np.kron(np.diag(np.sqrt(1-p)),I) @ adj(J)
    check(adj(K)@K+adj(L)@L,np.eye(2*h))
    V = J.copy()
    weights = np.ones(h)/h
    prefixes = []
    total = 0
    for n in range(160):
        if n < 10:
            prefixes.append(V)
        check(loss(L@V,weights)[0],0.)
        total += norm(L@V)**2 / (2*h)
        V = K @ V
    check(total,1.)
    M = np.hstack(prefixes)
    G = adj(M) @ M
    check(G,np.kron(G[::2,::2],I))
    assert np.linalg.matrix_rank(M)==2*h
    print("Scrambled full-dimensional qubit. All prefix cross terms pass. Arrival", total)


def imperfect():
    h = 3
    d = 2*h
    weights = np.array([.17,.63,.20])
    D = np.kron(np.diag(np.sqrt(weights/2)),I)
    Rho = D@D
    K = .74 * unitary(d)
    L = np.sqrt(1-.74**2) * unitary(d)
    check(adj(K)@K+adj(L)@L,np.eye(d))
    R = np.vstack([L@np.linalg.matrix_power(K,n) for n in range(100)])
    check(adj(R)@R,np.eye(d))
    eps,e = loss(R,weights)
    assert e<=eps<=2*e
    def comm_error(U):
        return sum(norm((np.kron(np.eye(U.shape[0]//2),p)@U-
                        U@np.kron(np.eye(h),p))@D)**2 for p in paulis)/8
    check(comm_error(R),eps)
    M = np.hstack([np.linalg.matrix_power(K,n)@D*np.sqrt(2/8) for n in range(8)])
    U = R@M
    A = (U[::2,::2]+U[1::2,1::2])/2
    assert norm(U-np.kron(A,I))**2<=2*eps+1e-12
    assert norm(adj(M)@M-np.kron(adj(A)@A,I),2)<=2*np.sqrt(2*eps)+2*eps+1e-12
    for n in range(1,10):
        W = np.linalg.matrix_power(K,n)
        f = loss(W,weights)[0]
        check(comm_error(W),f)
        rho = W @ Rho @ adj(W)
        kap = norm(np.linalg.solve(D,rho)@np.linalg.inv(D),2)
        assert f<=(1+np.sqrt(kap))**2 * eps
        for k in (0,.2,.7):
            tail=np.maximum(np.linalg.eigvalsh(rho-k*Rho),0).sum()
            assert np.sqrt(f)<=np.sqrt(eps)+np.sqrt(k*eps+1.5*tail)
    print("Weighted frame, Pauli identity and nontracial continuation verified. Bell loss",eps)


def ages():
    h, theta = 20,.03
    U = [np.diag(np.exp(1j*(-1)**j*theta*np.array([1,-1]))) for j in range(h)]
    K = np.zeros((2*h,2*h),complex)
    L = np.zeros((2,2*h),complex)
    L[:,:2] = U[0]
    for j in range(1,h):
        K[2*j-2:2*j,2*j:2*j+2]=adj(U[j-1])@U[j]
    check(adj(K)@K+adj(L)@L,np.eye(2*h))
    tr = np.ones(h)/h
    raw = loss(K,tr)[0]
    final = sum(loss(L@np.linalg.matrix_power(K,n),tr)[0] for n in range(h))
    check(raw,(1-1/h)*np.sin(2*theta)**2)
    check(final,np.sin(theta)**2)
    print("Age example ratio",raw/final,". Limit h→∞ and angle→0 is 4.")
    # Material starts in a proper subspace, one mandatory swap, then an exit swap.
    S = np.eye(4)[[0,2,1,3]]
    K = np.kron(np.array([[0,0],[1,0]]),S)
    L = np.kron(np.array([[0,1]]),S)
    check(adj(K)@K+adj(L)@L,np.eye(8))
    wt = np.array([.5,.5,0,0])
    check(loss(K,wt)[0],.75)
    check(loss(L@K,wt)[0],0.)
    print("Restricted age support allows full relocation and exact return.")


def bond():
    phi = np.array([1,0,0,1])/np.sqrt(2)
    T0 = np.kron(phi[:,None],I)
    swap = np.eye(8).reshape(2,2,2,8).transpose(2,1,0,3).reshape(8,8)
    T1 = swap @ T0
    check(adj(T0)@T1,I/2)
    B = np.hstack([T0,(T1-T0/2)*2/np.sqrt(3)])
    check(adj(B)@B,np.eye(4))
    aux = np.linalg.svd(adj(B),full_matrices=True)[2][4:,:]
    J = np.vstack([adj(B),aux])
    check(adj(J)@J,np.eye(8))
    r=.8
    K=r*swap
    L=np.sqrt(1-r**2)*J
    check(adj(K)@K+adj(L)@L,np.eye(8))
    for n in range(10):
        W=np.linalg.matrix_power(K,n)@T0
        check(loss(L@W,np.ones(1))[0],0.)
        check(loss(W,np.ones(1))[0], (n%2)*.75*r**(2*n))
        check(norm(W-T0@adj(T0)@W)**2/2,(n%2)*.75*r**(2*n))
    rot=unitary(6)
    partial=.6*np.eye(8) + .8j*swap
    for n in range(12):
        check(loss(J@np.linalg.matrix_power(partial,n)@T0,np.ones(1))[0],0.)
    states=[rot[:,2*j:2*j+2].T/np.sqrt(2) for j in range(3)]
    for i,si in enumerate(states):
        for j,sj in enumerate(states):
            check(sj@adj(si),I*(i==j)/2)
    print("One Bell bond attains exactly 3/4 outside support at every odd step.")


def waiting():
    m,alpha,T,delta=6,.5,100.,1.
    b=(1-alpha)*T*delta/(4*m)
    tail=3*np.sqrt(m)/(2*(2*m-1)*b**(2*m-1))
    bit=(2-np.sqrt(2))/4
    B=(X+Z)/np.sqrt(2)
    check(sum(loss((I+s*B)/2,np.ones(1))[0] for s in (1,-1)),.5)
    success=np.mean([np.trace((I+s*B)@(I+s*p)/4).real for s in (-1,1) for p in (X,Z)])
    check(1-success,bit)
    max_bit=(.001/alpha+tail)/bit
    max_bell=2*(.001/alpha+tail)
    assert max_bit<.015 and max_bell<.0043
    print("Wait TΔ=100, loss .001. Isolated mass limits bit, Bell",max_bit,max_bell)


if __name__=='__main__':
    horizon()
    scrambled()
    imperfect()
    ages()
    bond()
    waiting()
    print("PASS")
