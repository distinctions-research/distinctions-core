"""Raw-input and bit-exact broadcast baselines for the matched polynomial pair.

Only the encoder sees every input. Decoder j receives one packed message and
the parity of raw positions on its own list. The direct lists never overlap.
Position 0 is the least significant bit of a little-endian input word.
"""
from random import Random
from tasks import Pair, split_hamming, check_value


class Baseline:
    def __init__(self, r, wide):
        if r>8:
            raise ValueError("Use tasks.Pair for sparse or larger instances.")
        self.p, self.wide = p, wide = Pair(r), wide
        self.global_cover=wide and p.d-p.r==p.summary()["high_upper"]
        if self.global_cover:
            # For the smallest instances a single cover of d bits is cheaper.
            self.width=p.d-p.r
            self.nonpivots=[j for j in range(p.d) if (j+1)&j]
            self.routes=[[] for _ in range(p.d)]
            self.symbol=[]
            for i in range(p.n):
                unit,code=split_hamming(p.column(i,True),p.d)
                if unit:
                    self.routes[unit.bit_length()-1].append(i)
                self.symbol.append(code)
            assert len({i for route in self.routes for i in route})==sum(map(len,self.routes))
            return
        self.s = (r+1).bit_length()-1
        self.nonpivots = [j for j in range(r) if j+1 not in (1<<k for k in range(self.s))]
        self.group_width = len(self.nonpivots)
        self.width = r+1+(p.groups*self.group_width if wide else 0)
        # Store wiring by group mask. All affine seeds at that mask share one owner.
        self.routes = [[] for _ in range(p.d)]
        self.correction = []
        for z in range(1<<r):
            unit,code = split_hamming(z,r)
            assert not check_value(code) & ((1<<self.s)-1)
            payload = sum((code>>j & 1)<<i for i,j in enumerate(self.nonpivots))
            self.correction.append(payload)
            if wide and unit:
                for g in range(p.groups):
                    j=g*r+unit.bit_length()-1
                    if j<p.d:
                        self.routes[j].append(p.index(g,z,0))
        assert len({x for route in self.routes for x in route})==sum(map(len,self.routes))
        self.seed_masks=[sum(1<<u for u in range(1<<r) if u>>j & 1) for j in range(r)]
        self.basis=[p.affine(1<<i)^p.full for i in range(r)]

    def chunks(self,x):
        p = self.p
        if x<0 or x.bit_length()>p.n:
            raise ValueError("Raw input outside declared cube.")
        size=(1<<p.r)//8
        data=(x>>p.d).to_bytes(p.groups*(1<<p.q)*size,"little")
        for i in range(0,len(data),size):
            yield int.from_bytes(data[i:i+size],"little")

    def send(self,x):
        p=self.p
        if self.global_cover:
            word=0
            while x:
                b=x&-x
                word^=self.symbol[b.bit_length()-1]
                x^=b
            assert check_value(word)==0
            return sum((word>>j&1)<<i for i,j in enumerate(self.nonpivots))
        affine=payload=0
        for i,v in enumerate(self.chunks(x)):
            affine ^= v
            if self.wide and v.bit_count()%2:
                g,z=divmod(i,1<<p.q)
                payload ^= self.correction[z] << (g*self.group_width)
        seed=sum(((affine&m).bit_count()%2)<<j for j,m in enumerate(self.seed_masks))
        msg = (payload<<(p.r+1)) | (seed<<1) | (affine.bit_count()%2)
        assert msg.bit_length()<=self.width
        return msg

    def local_bits(self,x):
        # Simulate all readers. These disjoint XORs can run separately.
        p=self.p
        if self.global_cover:
            return sum((sum((x>>i)&1 for i in route)&1)<<j for j,route in enumerate(self.routes))
        ans=x&p.full
        if not self.wide:
            return ans
        packed=list(self.chunks(x))
        for j,route in enumerate(self.routes):
            y=0
            for first in route:
                y^=packed[(first-p.d)>>p.r]
            ans^=(y.bit_count()&1)<<j
        return ans

    def decode_bit(self,j,msg,local_bit):
        p=self.p
        if self.global_cover:
            word=sum((msg>>i&1)<<pos for i,pos in enumerate(self.nonpivots))
            check=check_value(word)
            for b in range(p.r):
                word^=((check>>b)&1)<<((1<<b)-1)
            return local_bit ^ (word>>j&1)
        seed=(msg>>1)&((1<<p.r)-1)
        value=local_bit ^ (msg&1) ^ ((seed&(j+1)).bit_count()&1)
        if self.wide:
            g,pos=divmod(j,p.r)
            data=msg>>(p.r+1+g*self.group_width)
            code=sum((data>>i&1)<<t for i,t in enumerate(self.nonpivots))
            # Restore the missing unit-check positions so the syndrome is zero.
            check=check_value(code)
            for b in range(self.s):
                code ^= ((check>>b)&1)<<((1<<b)-1)
            value^=(code>>pos)&1
        return value

    def recover(self,x):
        msg,local=self.send(x), self.local_bits(x)
        return sum(self.decode_bit(j,msg,(local>>j)&1)<<j for j in range(self.p.d))

    def direct(self,x):
        """Reference evaluation of the requested parities, independent of the cover."""
        p=self.p
        out=x&p.full
        total=0
        for i,v in enumerate(self.chunks(x)):
            total ^= v
            if self.wide and (v.bit_count()&1):
                g,z=divmod(i,1<<p.r)
                out ^= (z<<(p.r*g))&p.full
        for u in range(1<<p.r):
            if total>>u&1:
                out ^= p.affine(u)
        return out


def verify():
    rng=Random(90210)
    for r,trials in [(4,64),(5,64),(6,64),(7,64),(8,64)]:
        lo,hi=Baseline(r,False), Baseline(r,True)
        p=lo.p
        assert lo.width==p.summary()["low_public"]
        assert hi.width==p.summary()["high_upper"]
        sparse=list(range(min(16,p.d)))+[rng.randrange(p.n) for _ in range(50)]
        raw=0
        for i in sparse: raw^=1<<i
        for task in (lo,hi):
            assert task.recover(raw)==task.direct(raw)==p.change(sparse,task.wide)
        for _ in range(trials):
            x=rng.getrandbits(p.n)
            target=rng.getrandbits(p.d)
            xp=x
            for i in p.intervention(target,rng): xp^=1<<i
            for task in (lo,hi):
                y=task.recover(x)
                assert y==task.direct(x)
                change=target if task.wide else 0
                assert task.recover(xp)==task.direct(xp)==y^change
        print(f"d={p.d}: {p.n:,} raw inputs. A={lo.width}, B={hi.width} broadcast bits. "
              f"{trials} full random inputs and paired interventions passed.")
    print("All raw-input baselines passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions.")
    verify()
