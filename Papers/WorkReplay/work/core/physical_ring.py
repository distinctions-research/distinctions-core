"""An occupied instance of the old reversible packet API, including closure and uncompute."""
from random import Random
import unified as u
from service import contact,contacts,inverse,new
from order import bad
def encode(z):
    w,s,a,c=z
    return sum(x<<(5*i+j) for i,b in enumerate(w)
               for j,x in enumerate((int(b),s[i],a[i],*c[i])))
def apply(st,mask):
    ports=u.ports(st)
    while mask:
        j=(mask&-mask).bit_length()-1
        k=ports[j];mask^=1<<j
        st=u.W(u.D(st,k),k)
    return st
def trial(n,rng,count):
    z0=z=new("1"*(n//2)+"0"*(n//2),rng)
    base=u.put(u.motif(rng,n*5),0)
    init=st=u.join(encode(z),base)
    history=[];fronts=controls=routes=0
    approvals=u.rights(base)
    for _ in range(count):
        i=rng.choice(contacts(z[0]))
        target,flags=contact(z,i)
        mask=encode(z)^encode(target)
        if all(flags):controls+=1
        if target[3]!=z[3]:routes+=1
        fronts+=mask.bit_count()
        st=apply(st,mask)
        x,b=u.split(st)
        assert x==encode(target) and b==base
        assert u.cells.legal(u.cells.winners(st))
        assert u.rights(st)==[b^(x>>p&1) for p,b in enumerate(approvals)]
        z=target;history.append(i)
    assert not bad(z[0])
    for i in history[::-1]:
        past=inverse(z,i)
        st=apply(st,encode(z)^encode(past));z=past
    assert init==st and z==z0
    print(len(base[2])//5,'packets',count,'services',fronts,'front edits',controls,'closes',routes,'effective customer swaps. Inverses and approvals passed.')
if __name__=='__main__':
    trial(8,Random(606),96)

