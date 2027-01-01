"""Finite autonomous controllers. Run with OPENBLAS_NUM_THREADS=1 for speed."""
import numpy as np
from numpy import pi
from scipy.linalg import expm
from scipy.sparse.linalg import LinearOperator, expm_multiply
from scipy.integrate import quad
from numpy.linalg import norm, eigvalsh

def a(x):
    x=np.asarray(x)
    return (2*np.exp(1j*pi*x)*np.sinc(x)
            -np.exp(1j*pi*(x+1))*np.sinc(x+1)
            -np.exp(1j*pi*(x-1))*np.sinc(x-1))/np.sqrt(6)

def bias_constant(n):
    # Integrate w tail up to n and use symmetry so the summation never subtracts from 1.
    grid=np.arange(0,2*n)+.5
    def fun(x):
        r=np.sum(abs(a(grid+x))**2)
        return r*(1-r)
    return 2*sum(quad(fun,k,k+1,epsabs=2e-13)[0] for k in range(n))

def clk(d,b):
    # One eigencomponent of the pulse; time unit is one cycle.
    j=np.arange(d)
    Fourier=np.exp(2j*pi*np.outer(j,j)/d)/np.sqrt(d)
    W=np.exp(1j*b*(j/d-(j>d//2)))
    f=W[:,None]*Fourier
    en=2*pi*j+b
    chi=np.zeros(d,complex)
    chi[0]=2/np.sqrt(6)
    chi[[1,-1]]=-1/np.sqrt(6)
    h=(f*en)@f.conj().T
    vec=f.conj().T@chi
    def state(t):
        return f@(np.exp(-1j*np.outer(en,np.atleast_1d(t)))*vec[:,None])
    return h,chi,state

def check_packet():
    d=21
    b=1.73
    h,c,state=clk(d,b)
    assert norm(state(1).ravel()-np.exp(-1j*b)*c)<1e-12
    assert abs(c.conj()@h@c-pi*d)<16/d**4
    for time in [.001,.273,.52,.937]:
        q=d*time
        j=np.arange(d)
        lifted=np.zeros(d,complex)
        # independent numerical check of alias identity
        for n in range(-90,91):
            k=j+n*d
            lifted+=a(k-q)*np.exp(-1j*b*(n+(j>d//2)))
        assert norm(lifted-state(time).ravel())<1e-8
        w=abs(a(np.arange(-300,301)-q))**2
        assert abs(w.sum()-1)<1.e-10
        assert abs(w@((np.arange(-300,301)-q)**2)-1/3)<1.e-7
    print("Exact return, endpoint energy, unfolded packet and second moment checks passed")

def pair(d,J,both=True):
    # X eigenbasis on both spins. Z is a swap in this frame.
    h0,c,_=clk(d,0); h1,_,_=clk(d,pi)
    ids=np.eye(d)
    H=np.block([[h0,0*ids],[0*ids,h1]])
    G=H if both else 0*H
    Z=np.kron(np.array([[0,1],[1,0]]),ids)
    n=2*d
    def action(x):
        y=x.reshape(n,n)
        return (H@y+y@G.T+J*(Z@y@Z.T)).ravel()
    A=LinearOperator((n*n,n*n),matvec=lambda x:-1j*action(x),
         rmatvec=lambda x:1j*action(x),dtype=complex)
    psi=np.kron([1.,0.],np.array([1.,1.])/np.sqrt(2))
    psi0=np.kron(np.kron([1.,0.],c),np.kron(np.array([1.,1.])/np.sqrt(2),c))
    tr=-1j*n*(H.trace()+G.trace())
    out=expm_multiply(A,psi0,traceA=tr)
    amp=out.reshape(2,d,2,d).transpose(0,2,1,3).reshape(4,-1)
    z=np.array([[0,1],[1,0]])
    u=np.diag([1,-1])
    V=np.kron(u,u if both else np.eye(2))
    F=expm(-.5j*J*np.kron(z,z))
    ideal=F@V@F@psi
    diff=amp@amp.conj().T-np.outer(ideal,ideal.conj())
    assert abs(diff.trace())<1e-9
    return .5*sum(abs(eigvalsh(diff))),norm(amp-np.outer(ideal,np.kron(c,c)))

def readout():
    # One local X field, a single conditional phase, and an independently armed reader.
    h=.7*np.array([[0,1],[1,0]])
    y=np.array([1,1j])/np.sqrt(2)
    def primary(d):
        a,chi,_=clk(d,0)
        b,_,_=clk(d,pi/2)
        K=np.block([[a,0*b],[0*b,b]])
        H=np.kron(h,np.eye(d))
        start=np.kron(y,chi)
        final=expm(-1j*(K+H))@start
        ideal=expm(-.5j*h)@np.diag([1,-1j])@expm(-.5j*h)@y
        exact=np.vdot(ideal,h@ideal).real
        inferred=np.vdot(start,K@start).real-np.vdot(final,K@final).real
        bare=np.kron(np.eye(2),a)
        raw=np.vdot(start,bare@start).real-np.vdot(final,bare@final).real
        assert abs(np.vdot(final,H@final).real-inferred)<1e-9
        assert norm((K-bare)@start)<100/d**1.5
        print("Local energy target, inferred, bare",d,*[round(float(v),8) for v in (exact,inferred,raw)])
        return K,H,start,final,abs(exact-inferred),abs(exact-raw)
    for d in [5,11,23,47]:
        *_,err,raw=primary(d)
        assert err*d*d<1 and raw*d<2
    d=5
    K,H,start,final,*_=primary(d)
    energies,Q=np.linalg.eigh(K)
    k=len(energies)
    goal=abs(Q.conj().T@final)**2
    n=np.arange(k)
    for r in [5,9,15]:
        branches=[]
        Hbase=Q.conj().T@(K+H)@Q
        for l in range(k):
            # In pointer momentum l, controlled SUM has eigenphases 2 pi l n / k.
            R=np.kron(Hbase,np.eye(r))
            for m in range(k):
                v,c,_=clk(r,2*pi*((l*m)%k)/k)
                R[m*r:(m+1)*r,m*r:(m+1)*r]+=v/2
            eig,U=np.linalg.eigh(R)
            z=U.conj().T@np.kron(Q.conj().T@start,c)
            branches.append(U@(np.exp(-2j*eig)*z))
        amps=np.fft.ifft(np.array(branches),axis=0)
        probs=np.sum(abs(amps)**2,axis=1)
        tv=abs(probs-goal).sum()/2
        print("Secondary reader size, TV, energy error",r,float(tv),float(abs(energies@(probs-goal))))
        assert abs(probs.sum()-1)<1e-10
    assert tv<.01

def test():
    readout()
    check_packet()
    c=bias_constant(28)
    assert abs(c-bias_constant(50))<1e-8
    print("Integral c from windowed interpolation",c)
    print("Single trigger reduced error times D^2, double trigger reduced error times D, joint errors times D")
    J=.37
    for d in [7,11,17,25,37]:
        single,x=pair(d,J,False)
        double,y=pair(d,J,True)
        print(d,*[round(float(v),8) for v in [single*d*d,double*d,x*d,y*d]])
        assert single*d*d<8 and x*d<8 and y*d<8
    assert abs(double*d/(4*J*c)-1)<.03
    print("Double trigger limiting coefficient",round(float(4*J*c),8))
    print("Weak-contact deficit times D and width bound times D")
    for d in [9,21,51,101]:
        h0,_,c0=clk(d,0);h1,_,c1=clk(d,pi)
        t=np.linspace(0,1,20*d+1)
        m=np.sum(c0(t).conj()*c1(t),axis=0).real
        deficit=np.trapezoid(1-m*m,t)
        width=2*pi*(d-1)+pi
        print(d,round(float(deficit*d),9),round(float(d*pi/(2*width)),9))
        assert deficit>=pi/(2*width)-1.e-10
    assert abs(deficit*d-4*c)<.001
    print("Autonomous controller checks passed")
if __name__=="__main__":test()
