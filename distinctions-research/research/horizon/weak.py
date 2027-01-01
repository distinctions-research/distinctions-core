"""Two-track reader, fresh blanks. High-precision comparisons, not interval certificates."""
import mpmath as m

def scenario(j,n_values,prec):
    m.mp.dps=prec
    I=m.eye(2)
    X=m.matrix([[0,1],[1,0]])
    Y=m.matrix([[0,-1j],[1j,0]])
    Z=m.diag([1,-1])
    Q=m.matrix([[0,0,0,0],[0,1,-1,0],[0,-1,1,0],[0,0,0,0]])/2
    def kron(a,b): return m.matrix([[a[i//2,k//2]*b[i%2,k%2] for k in range(4)] for i in range(4)])
    g=m.mpf('0.5')
    C=6*j
    D=m.sqrt(3)*(m.pi**2/C)**m.mpf('.25')*m.quad(lambda z:1/m.sqrt(1+z**4),[0,1])
    A=m.mpf('.8')*D
    L=m.mpf('.92')*D
    kappa=m.pi/(j*g*g*(L*L-A*A)**2)
    phase=kappa*j*g*g*(L*L-A*A)**2/2
    vis=m.exp(-kappa**2*g*g*L**4/4)
    assert 2*(D-A)<m.sqrt(2)*g*A and L<D
    target=vis*m.exp(1j*phase)
    def show(*row): print(*(m.nstr(i,12) for i in row))
    print("j C D kappa V limit")
    show(j,C,D,kappa,vis,(1+vis)/2)
    for n in n_values:
        N=n**4
        a0=(C*N/m.pi**2)**m.mpf('.25')
        reach=m.sqrt(3)/a0*m.quad(lambda z:1/m.sqrt(1+z**4-3*z*z/a0**2), [0,1])
        assert L<n*reach and 2*(n*reach-A)<m.sqrt(2)*g*A
        def output(s):
            def u(r):
                h0=g*(kron(X,I)+r*kron(I,Y))
                h1=h0+s*j*kron(Z-I,I)
                def run(x):
                    return m.expm(-1j*(L-A)/n*(h1+x*Q))*m.expm(-1j*A/n*(h0+x*Q))*m.matrix([1,0,0,0])
                return (run(0).H*run(kappa))[0]
            return m.exp(N*(m.log(u(1))+m.conj(m.log(u(-1)))))
        signal=output(1)
        minus=output(-1)
        show(n,n*reach,abs(signal),m.arg(signal),(2+signal.imag-minus.imag)/4,max(abs(signal-target),abs(minus-m.conj(target))))
    assert max(abs(signal-target),abs(minus-m.conj(target)))<m.mpf('.0001')
    return signal

if __name__=='__main__':
    for j in (100,1000,10000):
        a=scenario(j,[10**i for i in (3,4,5,6,7)],72)
        b=scenario(j,[10**7],93)
        assert abs(a-b)<m.mpf('1e-34')

def four_cuts():
    from math import sqrt, pi, sin, cos
    from scipy.integrate import quad
    # Exact free sender and reference products, using the determinant in §33.
    j=1000
    g=.5
    D=sqrt(3)*(pi*pi/(6*j))**.25 * quad(lambda z:1/sqrt(1+z**4),0,1)[0]
    A=.8*D; L=.92*D
    kappa=pi/(j*g*g*(L*L-A*A)**2)
    for n in (1000,10000,100000):
        def mismatch(s,r,u):
            z=s*j
            w=sqrt(z*z+g*g)
            c=cos(g*A/n); d=-1j*sin(g*A/n)
            mid=w*(u-A)/n
            a=c*cos(mid)-1j*sin(mid)*(c*z+g*d)/w
            b=d*cos(mid)-1j*sin(mid)*(c*g-z*d)/w
            return abs(a*r*sin(g*u/n)-b*cos(g*u/n))**2/2
        def mixed(u):
            return kappa*n**3*sum(s*r*mismatch(s,r,u) for s in (1,-1) for r in (1,-1))
        value=quad(mixed,A,L,epsabs=1e-9)[0]
        print('integrated mixed charge, n',n,'=',value)
    assert abs(value+pi)<1e-6
if __name__=='__main__':four_cuts()
