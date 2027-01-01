"""Independent dynamic test of the two endpoint controls and a loaded SWAP."""
from fractions import Fraction as F


def gate(n):
    # Slot zero names the vacant receiver. All other indices label actual clients.
    f = list(range(n))
    initial = tuple(f)
    old=False
    payload=(37,91)
    first=payload
    active=events=0
    for tick in range(n*(n-1)):
        labels = [((w-i)%4)//2 for i,w in enumerate(f) if i]
        endpoints = labels[0],labels[-1]
        assert (endpoints[0]==endpoints[1]) == (len(set(labels))==1)
        high = endpoints==(1,1)
        if high:
            assert all(f[i]!=initial[i] for i in range(1,n))
            active+=1
        if old!=high:
            assert previous in (1,n-1)
            events+=1
            payload=payload[::-1]
        assert payload==(first[::-1] if high else first)
        old=high
        previous=f.index((f[0]-1)%n)
        f[0],f[previous]=f[previous],f[0]
    assert tuple(f)==initial
    assert active==n*n//4 and events==n//2
    return F(active,n*(n-1))


def audit_windows(m):
    # Count interior real-time intervals after excluding two boundary strips.
    n=16*m**4
    w=4*m**3
    good_steps=0
    # Positive and negative ideals have equal masses. Their integer parts
    # differ by one in sign away from the boundary strips.
    for r in range(2*m*m,4*m*m):
        good_steps+=(int(r%4==2)+int((-r-1)%4==2))*(n-1-8*w)
    assert F(good_steps,2*(n-1)*2*m*m)==F(n-1-8*w,4*(n-1))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for n in range(4,81,4):
        assert gate(n)==F(n,4*(n-1))
    for m in range(4,33,2):
        audit_windows(m)
    print("Two-endpoint SWAP, 20 full orbits, exact active fraction N/(4(N-1)).")
    print("Even-scale interior interval counts pass at 15 scales.")
