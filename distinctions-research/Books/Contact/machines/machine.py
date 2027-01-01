"""Finite observer, private calibration and squared contact. Python 3 + NumPy."""
import math
from functools import reduce

import numpy as np

I = np.eye(2)
X, Y, Z = (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
           np.diag([1, -1]))
h, delta, omega, B = 1/4, 1/4, 1/20, 1/32
beta, beta0, barrier = 4., .5, 4.


def kron(*args):
    return reduce(np.kron, args)


def commute(A, D):
    return A@D-D@A


def near(a, b, tol=5.e-10):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def gibbs(E, b):
    a = np.exp(-b*(E-min(E)))
    return a/sum(a)


def binary_joint(prob):
    """Mutual information in bits."""
    p = prob/prob.sum()
    denom = np.outer(p.sum(axis=1), p.sum(axis=0))
    return np.sum(p*np.log2(p/denom))


def world(latch, bias):
    n = 4 if latch else 3
    S = range(n)
    Iw = np.eye(2**n)
    x, y, z = [[kron(*(M if i == j else I for j in S)) for i in S]
               for M in (X, Y, Z)]
    C = -sum(z[j]@z[j+1]+h*(x[j]@x[j+1]+y[j]@y[j+1]) for j in (0, 1))
    N = sum(z[:3])
    A = (Iw-z[3])/2 if latch else Iw
    L = omega*x[3]+A@(delta*Iw+C) if latch else C
    G = L-bias*N
    E, U = np.linalg.eigh(G)
    # Hermitian operators in the energy basis.
    def energy(A):
        return U.conj().T@A@U
    def diag(A):
        return np.real(np.diag(energy(A)))
    ell = diag(L)
    near(energy(L), np.diag(ell))
    near(commute(G, L), np.zeros_like(G))
    near(commute(G, C), np.zeros_like(G))
    assert np.diff(E).min() > 1.e-5
    # Closed-form energy spectrum.
    j0 = math.sqrt(1+8*h*h)
    predicted = []
    for sign in [-1, 1]:
        for c, n0 in [(-2., 3), (0., 1), (1+j0, 1), (1-j0, 1)]:
            w = (c+delta)/2
            spectrum = [w+s*math.sqrt(w*w+omega*omega) for s in [-1, 1]] if latch else [c]
            predicted.extend(l-bias*sign*n0 for l in spectrum)
    near(E, np.sort(predicted))
    # Local Pauli matrix elements and resolved transition rates.
    strengths = np.array([[abs(energy(D))**2 for D in row] for row in (x,y,z)])
    M = strengths.sum(axis=(0,1))
    M[M < 1.e-22] = 0.
    np.fill_diagonal(M, 0.)
    assert np.all(np.linalg.matrix_power((M>0).astype(float)+Iw, len(E)-1) > 0)
    gap = E[None,:]-E[:,None]
    common = M/(2*np.cosh(barrier*gap))
    leak = common*np.exp(-beta0*gap/2)
    active = common*np.exp(-(2*beta-beta0)*gap/2)
    work = -2*(beta-beta0)*gap/beta0
    heat = work-gap
    near(leak, leak.T*np.exp(-beta0*gap))
    near(active, active.T*np.exp(beta0*heat))
    near(active+leak,(active+leak).T*np.exp(-beta*gap))
    rho = gibbs(E,beta)
    flow0 = rho[:,None]*leak
    flow1 = rho[:,None]*active
    near(flow0+flow1,(flow0+flow1).T)
    power = np.sum(flow1*work)
    near(power, np.sum(-flow0*gap+flow1*heat))
    near(power, 2*(beta-beta0)/beta0*np.sum(flow0*gap))
    assert power > 0
    def rates_to_gap(R, mu):
        Lr = R-np.diag(R.sum(axis=1))
        near(mu@Lr, np.zeros_like(mu))
        sym = np.sqrt(mu[:,None]/mu[None,:])*Lr
        near(sym, sym.T)
        gap = np.linalg.eigvalsh(-sym)[1]
        assert gap>0
        return gap
    mix = rates_to_gap(leak+active,rho)
    rates_to_gap(leak, gibbs(E,beta0))
    aligned = (Iw+z[0]@z[1])@(Iw+z[1]@z[2])/4
    readout = (Iw+z[0]@z[2])/2
    def measure(Eweights):
        def m(D):
            return Eweights@diag(D)
        joint = np.array([[m(A@(Iw+s*z[0])@(Iw+r*z[2])/4)
                           for r in [1,-1]] for s in [1,-1]])
        return np.array([m(A),m(A@aligned),m(A@readout)/m(A),binary_joint(joint),
                         m(z[0]),m(z[2]),m(N),m(G),m(L)])
    service, bare = measure(rho), measure(gibbs(E,beta0))
    # Read accuracy is high even conditioned on either orientation.
    for s in [1,-1]:
        denominator = rho@diag(A@(Iw+s*z[0])/2)
        success = rho@diag(A@(Iw+s*z[0])@(Iw+s*z[2])/4)/denominator
        assert success > .98
    # The load can be varied through the source alone.
    def tilted(V):
        E1,U1=np.linalg.eigh(G+V)
        return (U1*gibbs(E1,beta))@U1.conj().T
    response = []
    for drive in (-.5,.5):
        new = tilted(-drive*z[0])
        response.append(float(np.trace(new@z[2]).real))
        near(commute(G-drive*z[0],L-drive*z[0]),np.zeros_like(G))
    assert response[0] < -.8 and response[1] > .8
    # One transverse perturbation connects all energy lines and costs work
    # when the contact retains its old private field prescription.
    V = .25*x[0]
    W = abs(energy(V))**2
    graph = (W>1.e-14).astype(float)
    assert np.all(np.linalg.matrix_power(graph+Iw,len(E)-1) > 0)
    weights = np.linalg.eigvalsh(np.diag(W.sum(axis=1))-W)
    assert weights[1] > 1.e-8
    # Contact with identical local detuning at that port.
    E1,Q1=np.linalg.eigh(G+V)
    rho1=gibbs(E1,beta)
    C1=Q1.conj().T@(L+V)@Q1
    curvature=np.sum((rho1[:,None]-rho1[None,:])*(E1[None,:]-E1[:,None])*abs(C1)**2)
    assert curvature > 1.e-6
    # Verify the uncalibrated single-port test by a real rank check.
    # Unknowns consist of the diagonal of the idle contact and 3 Pauli coefficients.
    columns=[commute(G+V,np.outer(u,u.conj())) for u in U.T]
    columns.extend(commute(G+V,P[0]) for P in [x,y,z])
    operators=np.array(columns).reshape(len(columns),-1).T
    matrix=np.concatenate([operators.real,operators.imag],axis=0)
    assert np.linalg.matrix_rank(matrix,tol=1.e-8)==len(E)+1
    # True transverse motion of the hidden term on an addressable reading.
    near(1j*commute(G-L,x[0]),2*bias*y[0])
    # Joint statistics of opposite fully aligned orientations.
    extremal = np.abs(np.abs(diag(N))-3)<1.e-8
    near(np.sort(ell[extremal])[::2],np.sort(ell[extremal])[1::2])
    if latch:
        # A classical register can perturb the latch, and the latch reacts.
        assert np.linalg.norm(commute(G,A))>0
        assert np.linalg.norm(commute(commute(G,x[0]),x[3]))>0
    # Exact excess work for formation from a disengaged latch and raw spins.
    raw = (Iw-A)/8 if latch else Iw/8
    mu0 = diag(raw)
    total = leak+active
    Lr = total-np.diag(total.sum(axis=1))
    instantaneous = (work*active).sum(axis=1)
    corrector = np.linalg.solve(-Lr+np.ones((len(E),1))*rho,instantaneous-power)
    near(-Lr@corrector,instantaneous-power)
    excess = (mu0-rho)@corrector
    stored = (rho-mu0)@E
    raw_free = mu0@E + (np.log(np.sum(np.exp(-beta0*E)))-np.log(8))/beta0
    # An actual memory test. Exact lower bound on matching the initial
    # source after an independent exponential holding time, via no exits.
    no_exit = -np.diag(Lr)
    good = (abs(diag(N))>2.9) & (ell<0)
    one_unit = sum((rho*diag(A)*good)*np.exp(-no_exit))
    mean_one = sum((rho*diag(A)*good)/(1+no_exit))
    initial_read_cost = rho@diag((z[0]@G@z[0]-G)/2)
    assert one_unit>.95 and mean_one>.95
    # An exact parity-preserving alternative. The logical bit is encoded
    # in the three material spins. Each individual spin can be replaced.
    parity = z[0]@z[1]@z[2]
    signs = diag(parity)
    near(abs(signs), np.ones(len(E)))
    Eops = [z[0],z[1],z[2],x[0]@x[1],x[1]@x[2]]
    if latch:
        Eops += [x[3],y[3],z[3]]
    a2 = sum(abs(energy(P))**2 for P in Eops)
    np.fill_diagonal(a2, 0.)
    a2[a2<1e-22]=0.
    near(a2*(signs[:,None]-signs[None,:]),np.zeros_like(a2))
    assert np.max(abs(a2*(diag(N)[:,None]-diag(N)[None,:])))>1e-2
    kbase = a2/(2*np.cosh(barrier*gap))
    kpass = kbase*np.exp(-beta0*gap/2)
    kactive = kbase*np.exp(-(2*beta-beta0)*gap/2)
    k2 = kpass+kactive
    sector=[]
    for sign in [1,-1]:
        idx = np.where(sign*signs>0)[0]
        local = k2[np.ix_(idx,idx)]
        size = len(idx)
        assert np.all(np.linalg.matrix_power((local>0).astype(float)+np.eye(size),size-1)>0)
        state = (sign*signs>0)*rho
        state /= state.sum()
        pk=state[:,None]*k2
        near(pk,pk.T)
        power2=np.sum(state[:,None]*kactive*work)
        near(power2,np.sum(state[:,None]*(-kpass*gap+kactive*heat)))
        ready=state@diag(A)
        good=state@diag(A@(Iw+sign*z[2])/2)
        accuracy=state@diag((Iw+sign*z[2])/2)
        assert power2>0 and good>.98 and accuracy>.98
        sector.append([ready,good,accuracy,power2])
    return dict(sector=np.array(sector),formation=[excess,stored,raw_free],read=[one_unit,mean_one,initial_read_cost],
                service=service,bare=bare,power=power,flow=flow0+flow1,
                response=response,gap=mix,W=W,transfer_gap=weights[1],curvature=curvature,
                G=G,L=L,E=E,ell=ell,U=U,min_gap=np.diff(E).min(),N=N)


def report():
    for latch in (False,True):
        m=world(latch,B)
        n=world(latch,-B)
        print('\nLatch' if latch else '\nThree spins')
        print('assembly, joint aligned, endpoint fidelity, conditional information,')
        print('source sign, record sign, total magnetization, mean energy, contact')
        print('operating',m['service'])
        print('passive  ',m['bare'])
        print('power, gap, source-only response',m['power'],m['gap'],m['response'])
        print('formation excess, stored energy change, raw free energy',m['formation'])
        print('readout at t=1, rate 1 clock, input disturbance',m['read'])
        print('parity + and − rows. ready, joint success, sign accuracy, power')
        print(m['sector'])
        near(m['sector'],n['sector'][::-1])
        print('min G gap, probe graph gap, idle prescription cost curvature',
              m['min_gap'],m['transfer_gap'],m['curvature'])
        near(m['service'][0:4],n['service'][0:4])
        near(m['service'][4:7],-n['service'][4:7])
        near(m['service'][7:],n['service'][7:])
        near(m['power'],n['power'])
        for key in ('E','ell','flow'):
            near(m[key],n[key])
        near(n['response'],-np.array(m['response'])[::-1])



def certified_gaps():
    """Rational enclosures using integer square roots. No float rank test here."""
    from fractions import Fraction as F
    D=10**13
    def sqrt_interval(lo, hi):
        assert lo>=0 and lo<=hi
        def floor(x):
            return math.isqrt((D*D*x.numerator)//x.denominator)
        return F(floor(lo),D),F(floor(hi)+1,D)
    r0,r1=sqrt_interval(F(3,2),F(3,2))
    for latch in (False,True):
        E=[]
        for lo,hi,m in [(F(-2),F(-2),3),(F(0),F(0),1),(1-r1,1-r0,1),(1+r0,1+r1,1)]:
            values=[(lo,hi)]
            if latch:
                wl,wh=(lo+F(1,4))/2,(hi+F(1,4))/2
                assert wl*wh>0
                sl,sh=sqrt_interval(min(wl**2,wh**2)+F(1,400),max(wl**2,wh**2)+F(1,400))
                values=[(wl-sh,wh-sl),(wl+sl,wh+sh)]
            for a,b in values:
                for sign in (-1,1):
                    E.append((a+F(m*sign,32),b+F(m*sign,32)))
        E.sort()
        assert min(c-b for (a,b),(c,d) in zip(E,E[1:])) > (
             F(27,100000) if latch else F(6,100))


def path_check():
    for n in (3,4,7,12):
        edges = np.arange(1,n,dtype=float)/n+.35
        T = np.diag(edges,1)+np.diag(edges,-1)
        G = 3*np.eye(n)+T
        L = T@T
        assert L[0,2]>0 and G[0,2]==0
        e = np.eye(n)[0]
        basis = np.stack([np.linalg.matrix_power(T,k)@e for k in range(n)])
        assert np.linalg.matrix_rank(basis)==n
        for v in (-1.,.5,1.25):
            V=v*np.outer(e,e)
            new=(T+V)@(T+V)
            near(commute(G+V,new),np.zeros_like(G))
            near(new-L,T@V+V@T+V@V)
            assert abs((new-L)[0,1])>1.e-3
            near((new-L)[2:],np.zeros((n-2,n)))


if __name__ == '__main__':
    certified_gaps()
    report()
    path_check()
    print('PASS. Certified spectral gaps, energy and readout tests, one private perturbation, path example.')

