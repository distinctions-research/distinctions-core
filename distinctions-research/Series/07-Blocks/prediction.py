"""Integer checks of §§5–7 and a protocol restoration example with two signatures."""
from itertools import product, combinations
from collections import defaultdict
from math import expm1, log1p, exp
from random import Random
from blocks import op

def fourier():
    # Three readers own {0,1}, {2}, {}. Bit 3 is unassigned.
    F=list(product(range(16),range(4),range(2)))
    L=list(product([0,6,10,12],[0,2],[0]))
    def predict(f,x):
        return (f[0]>>(x&3)&1)+2*(f[1]>>(x>>2&1)&1)+4*(f[2]&1)
    def chi(x):return (-1)**x.bit_count()
    def hat(f,k,v):
        return sum(chi(y&v)*(-1)**(f>>y&1) for y in range(1<<k))
    def score(v):return 2**(3-v.bit_count())
    def weight(u):return 3**(3-u.bit_count())
    # s=1. Z multiplied by 16 inputs * 2^3; U weights have denominator 64.
    n=0
    for A in product(range(0,16,4),range(4),range(16)):
        out=[op(A,x) for x in range(16)]
        V=[(A[0] if u&1 else 0)^(A[1] if u&2 else 0)^(A[2] if u&4 else 0) for u in range(8)]
        E=[u for u,v in enumerate(V) if v<8 and (u&1 or not v&3) and (u&2 or not v&4)]
        support=sum(weight(u) for u in E)
        values={}
        for f in F:
            errors=[y^predict(f,x) for x,y in enumerate(out)]
            values[f]=sum(map(score,errors))
            rhs=0
            for u in E:
                a=hat(f[0],2,V[u]&3) if u&1 else 4
                b=hat(f[1],1,V[u]>>2) if u&2 else 2
                c=(-1)**f[2] if u&4 else 1
                rhs+=weight(u)*a*b*c
            assert 4*values[f]==rhs
            # The translate by this input has the translated success set.
            a=sum(A)%16
            for x in range(16):
                assert errors[x^a]==out[x]^predict(f,x^a)^out[a]
            n+=1
        exact=max(values.values());linear=max(values[f] for f in L)
        assert linear<=exact and exact**2<=2*support*linear
    print(n,"integer Fourier identities and translation tests, 256 optimization inequalities.")

def center_cover(columns,K):
    """Bounded search for a radius-one cover, without brute force over the cube."""
    def search(fixed,pending):
        for c in columns:
            if c not in pending and all((v^c).bit_count()>1 for v in fixed):break
        else:return fixed+pending
        if len(fixed)+len(pending)<K:
            a=search(fixed,pending+(c,))
            if a is not None:return a
        for v in pending:
            z=v^c
            if z.bit_count()>2:continue
            b=z&-z
            for a in (c^b,v^b):
                r=search(fixed+(a,),tuple(w for w in pending if w!=v))
                if r is not None:return r
        return None
    return search((),())

def cover_test():
    n=0
    for K in (1,2):
        centers=[sum(1<<v for v in range(8) if (v^u).bit_count()<=1) for u in range(8)]
        for m in range(256):
            cols=[x for x in range(8) if m>>x&1]
            good=any(not m&~(a|(b if K==2 else 0)) for a,b in product(centers,repeat=2))
            S=center_cover(cols,K)
            assert (S is not None)==good
            if good: assert len(S)<=K and all(any((x^v).bit_count()<=1 for v in S) for x in cols)
            n+=1
    print(n,"small center-cover decisions checked against all center sets.")

def restore():
    # 2 bits. One center for each of the two row classes; a third center is zero.
    # Structured task x indexed by (attachment i, center t), t=0,1,2.
    # A forced sender uses the two center parities, his local decoders correct by
    # their attached bits. Some rows have a different attachment pattern.
    b=2;K=2**b
    size=160
    rows=list(range(2*size))
    tags={i:([0,1,2] if i%5 else [1,2]) for i in rows}
    slots=[(i,t) for i in rows for t in tags[i]]
    H=4*K+4*K*K+K+1
    reserved={}
    keep=set()
    zero={}
    for g in range(2):
        G=[i for i in rows if i//size==g]
        for t in range(3):
            reserved[g,t]=[i for i in G if t in tags[i]][:4*K+1]
            keep.update(reserved[g,t])
        others=[i for i in G if i not in keep]
        keep.update(others[:H])
        zero[g]=others[0]
    assert len(keep)<len(rows)
    # Unattached inputs go directly to the encoder and can be left unowned.
    absorb={(g,t):reserved[g,t][0] for g,t in reserved}
    rng=Random(7067)
    for j in range(1024):
        x={a:rng.getrandbits(1) for a in slots}
        fixed=[rng.getrandbits(1) for i in range(2)]
        small={a:v for a,v in x.items() if a[0] in keep}
        for (i,t),v in x.items():
            g=i//size
            if i not in keep or i==zero[g]:
                if i in keep: small[i,t]=0
                small[absorb[g,t],t]^=v
        def sender(bits):return [(fixed[t]+sum(v for (i,k),v in bits.items() if k==t))%2 for t in range(2)]
        def decode(i,M,y):return (M[i//size]+sum(y[i,k] for k in tags[i]))%2
        M=sender(small)
        witness=[decode(z,M,small) for z in zero.values()]
        expected=sender(x)
        for i in rows:
            assert (witness[i//size]+sum(x[i,k] for k in tags[i]))%2==decode(i,expected,x)
    print("Restoration:",len(rows),"rows down to",len(keep),", 1024 inputs decoded.")

def repeats():
    for k in (3,6,9,12,18):
        n=1<<k
        epsilon=2/n**2
        gap=2*(exp(2*n*log1p(-1/n))-exp(n*log1p(-2/n)))
        assert 0.15<gap/(epsilon**.5)<.3
        print("rare-word OR k =",k, "absolute discrepancy / sqrt(epsilon) = %.6f"%(gap/(epsilon**.5)))
if __name__=="__main__":
    fourier()
    cover_test()
    restore()
    repeats()
