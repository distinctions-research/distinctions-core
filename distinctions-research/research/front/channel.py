"""Finite checks of channel. Requires only Python 3 and NumPy."""
from math import gamma as gamma_fn, sinh, pi, sqrt
import numpy as np

X = np.array([[0,1],[1,0]], complex)
Y = np.array([[0,-1j],[1j,0]], complex)
Z = np.diag([1.,-1.])
I = np.eye(2)
d = .48


def near(x, y, atol=2e-10):
    np.testing.assert_allclose(x,y,rtol=atol,atol=atol)


def apply_at(state, matrix, slots):
    moved = np.moveaxis(state, slots, range(len(slots)))
    flat = moved.reshape(2**len(slots),-1)
    return np.moveaxis((matrix@flat).reshape(moved.shape), range(len(slots)), slots)


def steering():
    # The idle wing is kept explicitly in the state. Only the moving wing
    # and the pilot are needed to diagonalize the isolated Hamiltonian.
    beta = .95
    v = np.diag([np.exp(-1j*d),np.exp(1j*d)]).ravel()/sqrt(2)
    target = np.outer(v,v.conj())
    errors=[]
    for L in (1,2,3,4,5,6):
        D = 2**L
        H = beta*L*np.kron(Z,np.eye(D)).astype(complex)
        for axis in (X,Y,Z):
            collective = sum(np.kron(np.eye(2**j),
                              np.kron(axis,np.eye(2**(L-1-j)))) for j in range(L))
            H += np.kron(axis,collective)
        ev,basis = np.linalg.eigh(H)
        worst=0.
        for s in (1,-1):
            launch = np.zeros((2*D,D),complex)
            at = 0 if s==1 else D
            launch[at:at+D] = np.eye(D)/sqrt(D)
            coeff = basis.conj().T@launch
            for t in (0.,.19,d,.73):
                full = basis@(np.exp(-1j*t*ev)[:,None]*coeff)
                state = full.reshape((2,)*(2*L+1))
                near(np.linalg.norm(state),1.)
                mean = sum(apply_at(state,target,[1+j,1+L+j]) for j in range(L))/L
                mismatch = .5*(state-mean)
                q = .5*np.sin(d-s*t)**2
                worst=max(worst, np.linalg.norm(mismatch-q*state))
        errors.append(worst*sqrt(L))
    assert max(errors)<1.5
    print("Static steering. Scaled rms residuals",np.round(errors,5))


def reference_residuals():
    # Nonproduct moving state. Explicit swap terms on two-dimensional letters.
    rng = np.random.default_rng(77)
    L,K,M = 3,3,3
    psi = rng.normal(size=2**L)+1j*rng.normal(size=2**L)
    psi/=np.linalg.norm(psi)
    vec = np.array([np.cos(.39),np.sin(.39)])
    ref=np.array([1.])
    for _ in range(K*M):
        ref=np.kron(ref,vec)
    word=np.kron(psi,ref).reshape((2,)*(L+K*M))
    P=np.outer(vec,vec)
    q0=.5*(word-sum(apply_at(word,P,[j]) for j in range(L))/L)
    residual=[]
    for station in range(K):
        swapped=sum(np.swapaxes(word,j,L+station*M+k)
                    for j in range(L) for k in range(M))/(L*M)
        residual.append((.5*(word-swapped)-q0).ravel())
    z=np.array(residual)
    gram=z@z.conj().T
    near(gram,np.diag(np.diag(gram)))
    near(z.conj()@q0.ravel(),0.)
    assert np.max(np.diag(gram).real)<1/M
    print("Independent reference residual squared norms", np.diag(gram).real)


def evolve(detuning,drive,dt):
    # Exact midpoint exponential modulo scalar phase. Time ordering via
    # binary products. Input grid size is a power of two.
    z=.5*np.asarray(detuning)
    norm=np.hypot(z,abs(drive))
    cs=np.cos(norm*dt)
    sn=dt*np.sinc(norm*dt/np.pi)
    u=np.empty((len(z),2,2),complex)
    u[:,0,0]=cs+1j*z*sn
    u[:,1,1]=cs-1j*z*sn
    u[:,1,0]=-1j*drive*sn
    u[:,0,1]=-1j*np.conjugate(drive)*sn
    while len(u)>1:
        assert len(u)%2==0
        u=u[1::2]@u[::2]
    state=u[0,:,0]
    near(np.linalg.norm(state),1.,1e-8)
    return state


def passage():
    coupling=.03
    C=2/3*6**(1/3)*gamma_fn(1/3)*sqrt(3)/2
    bound=coupling*(C-16/25)-(sinh(10*coupling)-10*coupling)
    assert bound>.06
    estimates=[]
    for A in (5.,9.,15.,25.):
        dt=2*A/(2**16)
        grid=(np.arange(2**16)+.5)*dt-A
        amp=abs(evolve(grid**2/2,coupling,dt)[1])
        assert amp+8*coupling/A**2>bound
        estimates.append(amp)
    print("Quadratic crossing. Rigorous lower bound",round(bound,6),
          "truncated amplitudes",np.round(estimates,6))


def phi(t,s):
    return t/4-(np.sin(2*d)-np.sin(2*d-2*s*t))/(8*s)


def q(t,s):
    return .5*np.sin(d-s*t)**2


def passive_amplification():
    ratios=[]
    for N in (1024,4096,16384,65536,262144):
        G=.03*N**(1/3)
        t=np.arcsin(np.sqrt(2*np.pi/(N*np.sin(2*d))))
        near(N*(phi(t,-1)-phi(t,1)),np.pi,1e-8)
        dt=t/8192
        grid=(np.arange(8192)+.5)*dt
        cols=[evolve(N*q(grid,s),G,dt) for s in (1,-1)]
        distinguish=abs(np.linalg.det(cols))
        ratios.append(distinguish/(2*G/(N*q(0,1))))
    assert abs(ratios[-1]-1)<.02
    print("Early trace-distance ratio to leading term",np.round(ratios,6))


def intervention(N,s,kind,steps):
    # Here gamma=1 to make the asymptotic control regime visible on a
    # finite grid. Sections 6 and 7 hold for every fixed positive gamma.
    G=N**(1/3)
    a,b=.075,.405
    dt=b/steps
    t=(np.arange(steps)+.5)*dt
    phase=N*phi(t,1)
    arg=np.pi*(t-a)/(b-a)
    h=np.where(t>a,2*np.pi/(b-a)*np.sin(arg)**2,0.)
    dh=np.where(t>a,2*np.pi**2/(b-a)**2*np.sin(2*arg),0.)
    detuning=N*q(t,s)
    drive=G
    if kind=="mixing":
        drive=drive+.5*h*np.exp(-1j*phase)
    elif kind=="diagonal":
        detuning=detuning+(dh*np.sin(phase)+N*q(t,1)*h*np.cos(phase))/G
    else:
        assert kind=="passive"
    return abs(evolve(detuning,drive,dt)[1])**2


def active_cost():
    N=131072
    for kind in ("passive","mixing","diagonal"):
        probs=np.array([[intervention(N,s,kind,n) for s in (1,-1)]
                        for n in (N,2*N)])
        near(probs[0],probs[1],.002)
        print(kind,"prearrival probabilities at two resolutions",np.round(probs,6))
        assert probs[1,1]<.01
        if kind=="passive":
            assert probs[1,0]<.1
        else:
            assert probs[1,0]>.9


def repeated_population_checks():
    # Midpoint integration in each short interval with exact two-level
    # exponentials. Resolve the detuning variation with eight steps.
    b=.4
    for s in (1,-1):
        grid=(np.arange(16384)+.5)*b/16384
        target=b*np.mean(np.sinc(q(grid,s)/(2*np.pi))**2)
        scaled=[]
        for N in (100,500,2500,12500):
            G=.03*N**(1/3)
            t=np.arange(round(N*b))/N
            a=np.ones_like(t,dtype=complex)
            r=np.zeros_like(a)
            for k in range(8):
                z=.5*N*q(t+(k+.5)/(8*N),s)
                energy=np.hypot(z,G)
                c=np.cos(energy/(8*N))
                f=np.sinc(energy/(8*N*np.pi))/(8*N)
                a,r=(c+1j*z*f)*a-1j*G*f*r,-1j*G*f*a+(c-1j*z*f)*r
            near(abs(a)**2+abs(r)**2,1.)
            scaled.append(np.sum(abs(r)**2)*N/G**2)
        near(scaled[-1],target,2e-8)
        print("Repeated population checks. sign",s,"scaled means",np.round(scaled,9),
              "limit",round(target,9))


if __name__=="__main__":
    steering()
    reference_residuals()
    passage()
    passive_amplification()
    active_cost()
    repeated_population_checks()
