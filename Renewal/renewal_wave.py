"""Optional floating-point controls. The numbers are not part of the byte comparison."""
import numpy as np
from scipy.fft import rfft, irfft
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply


def back_action(n=4):
    # Pure conversion J=0, h=kappa=1, on the physical 2n modes only.
    # Particle-hole on W gives ordinary skew hopping with fermion signs.
    L = n*(n-1)
    D = 1 << (2*n)
    a, b, c = [], [], []
    for k in range(L):
        s, r = divmod(k, n-1)
        links = [(i,n+t) for i in range(n) for t in
                 ([i,(i+1)%n]+([(i+s+(i>=n-r))%n] if i else []))]
        for z in range(D):
            h = D*k+z
            for l in ((k-1)%L,(k+1)%L):
                a.append(l*D+z);b.append(h);c.append(1)
            for i,j in links:
                charge = ((z>>j)&1) - ((z>>i)&1)
                if charge:
                    flipped = z ^ (1<<i) ^ (1<<j)
                    sign = (-1)**((z>>(i+1)) & ((1<<(j-i-1))-1)).bit_count()
                    a.append(k*D+flipped); b.append(h); c.append(1j*charge*sign)
    H = coo_matrix((c,(a,b)),shape=(L*D,L*D)).tocsr()
    assert (H-H.getH()).nnz == 0
    inputs = np.zeros((L*D,2),dtype=complex)
    inputs[0,0]=1
    inputs[D-(1<<n),1]=1
    t = 1.25
    out = expm_multiply(-1j*t*H,inputs).reshape(L,D,2)
    bare = np.fft.ifft(np.exp(-2j*t*np.cos(2*np.pi*np.arange(L)/L)))
    assert np.linalg.norm(out[:,0,0]-bare)<1e-12
    assert np.linalg.norm(out[:,1:,0])<1e-12
    m = out[:,:,1]
    rho = m @ m.conj().T
    purity = np.trace(rho@rho).real
    assert purity < 0.999
    print(f"N={n}, unprimed full dimension {D*L}, alternating background exact within 1e-12,"
          f" all-straight orbit purity {purity:.8f}")


def evolution(m, length=None):
    n, w = 16*m**4, 4*m**3
    L = n*(n-1)
    size = L if length is None else length
    step = 2*(n-1)
    # Gauge out the carrier (-i)^k. A real pair of counterpropagating
    # amplitudes then starts as twice the even subsample of the packet.
    B = np.ones(w, dtype=np.int64)
    for _ in range(3):
        B = np.convolve(B, np.ones(w, dtype=np.int64))
    B[1::2]=0
    y = np.zeros(size)
    y[:len(B)] = B/np.linalg.norm(B)
    walk = np.exp(-1j*step*np.sin(2*np.pi*np.arange(size//2+1)/size))
    x = np.arange(size)
    x[x>=size//2]-=size
    s,r = np.divmod(x,n-1)
    phase = ((s%4)//2).astype(bool)
    known = ((s%2)==0) | (r==0)
    # Check the actual simultaneous bit observable, not a measurement of k.
    for j in range(1,2*m*m+1):
        y = irfft(rfft(y)*walk,n=size)
        y[~(known & (phase == bool(j%2)))]=0
    loss = 1-float(np.sum(y*y))
    bound = 160/m**6
    assert -1e-10 <= loss <= bound
    print(f"m={m}, {2*m*m} reads, {'full cycle' if length is None else 'padded line'}"
          f" length {size}, probability of any failed bit test {loss:.10g}, bound {bound:.8g}")
    return loss


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    back_action()
    evolution(2)
    evolution(3)
    # Select two cutoffs well beyond travel in the m=4 run.
    a = evolution(4,2**20)
    b = evolution(4,2**21)
    assert abs(a-b)<1e-10
    import sys
    if '--full' in sys.argv:
        c = evolution(4)
        assert abs(c-b)<1e-10
