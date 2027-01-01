"""Table-by-table shuffled contacts. All matchings are sampled once and held fixed."""
from pathlib import Path
from math import pi
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import expm_multiply

def audit(seed=None):
    n, h = 16, 1/32
    size = n*(n-1)
    rng = np.random.Generator(np.random.PCG64(seed)) if seed is not None else None
    rows = []
    for k in range(size):
        s, r = divmod(k,n-1)
        i = np.arange(1,n)
        j = (i+s+(i+r>=n))%n
        if rng is not None:
            rng.shuffle(j)
        assert sorted(j)==[a for a in range(n) if a != (-k)%n]
        C = np.eye(n)+np.roll(np.eye(n),1,axis=1)
        C[i,j] += 1
        assert np.all(C.sum(1)==3-(np.arange(n)==0))
        assert np.all(C.sum(0)==3-(np.arange(n)==(-k)%n))
        rows.append(sparse.bmat([[None, sparse.csr_matrix(C)],
                                 [sparse.csr_matrix(-C.T),None]], format="csr"))
    D = sparse.csr_matrix((np.ones(size), (np.arange(size), (np.arange(size)+1)%size)))
    A = -1j*sparse.kron(D+D.T, sparse.eye(2*n),format="csr")+h*sparse.block_diag(rows,format="csr")
    assert (A+A.getH()).nnz==0
    psi = np.zeros(size*2*n,dtype=complex)
    psi[:n]=n**(-.5)
    for t in range(4):
        psi=expm_multiply((pi/(6*h))*A,psi,traceA=0.)
        psi.reshape(size,2,n)[:,t%2,:] = 0.
    return float(np.vdot(psi,psi).real)

if __name__=='__main__':
    regular=audit()
    assert abs(regular-.9850142548)<1e-9
    p=np.array([audit(k) for k in range(16)])
    print('Ring',format(regular,'.10f'))
    print('PCG64, seeds 0..15, one permutation per table')
    for i,v in enumerate(p): print(i,format(v,'.10f'))
    print('Min mean max',*(format(e,'.10f') for e in (p.min(),p.mean(),p.max())))
    assert np.all(np.isfinite(p)) and np.all((p>.97)&(p<1))
    expected=np.loadtxt(Path(__file__).with_name("shuffled.txt"),skiprows=2,max_rows=16)[:,1]
    np.testing.assert_allclose(p,expected,rtol=0,atol=2e-9)
