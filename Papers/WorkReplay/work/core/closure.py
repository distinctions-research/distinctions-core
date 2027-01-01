"""Lift a two-holder operation to the occupied work letters."""
from errors import *
def visible(z):
    return tuple(t%6 for t in z)
def code(z):
    return visible(z),sum(t//6 for t in z)%2
def representative(w):
    v,b=w
    return add(v,(6*b,0,0,0))
def step(w):
    return code(u(representative(w)))
def change(w,r):
    return code(add(representative(w),r))
def exchange(w):
    return swap(w[0]),w[1]
def allcodes():
    for z in product(range(6),repeat=4):
        if sum(z)%2==0:
            for b in range(2):
                yield z,b
def fullturn(z):
    w=code(z);y=step(w);bits=tuple(t//6 for t in z);v,tau=y
    if w==y:
        if bits!=swap(bits):
            a,b=bits[:2];bits=(1-b,a,b,1-a)
    elif step(y)==w:
        if w>y:bits=swap(bits)
    else:
        orbit=[w,y,exchange(w),exchange(y)]
        k=(-orbit.index(min(orbit)))%4
        if k>=2:bits=swap(bits)
        bits=(bits[0]^w[1]^tau,)+bits[1:]
        if k in (1,2):bits=swap(bits)
    return add(v,mul(6,bits))
def verify():
    for w in allcodes():
        assert step(step(w))==exchange(w)
        for r in roots:assert step(change(w,r))==change(step(w),u(r))
    c=Counter()
    for z in product(range(12),repeat=4):
        if sum(z)%2:continue
        y=fullturn(z);assert code(y)==step(code(z))
        assert fullturn(y)==swap(z)
        if z==swap(z):assert y==z
        c[code(z)]+=1
    assert set(c.values())=={8}
    print(len(c),'projected states,',sum(c.values()),'raw states,',len(c)*24,'projected directed edges')
if __name__=='__main__':verify()
