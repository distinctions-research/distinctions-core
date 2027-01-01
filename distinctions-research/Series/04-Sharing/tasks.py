"""Generate the two Boolean maps, without allocating a dense matrix.

Every column of a binary linear map is the output change caused by flipping
one raw input. Integer masks use bit 0 for the first output. Even a very
large map can be queried with a short list of flipped input positions.
"""
from dataclasses import dataclass
from math import comb
from random import Random
from itertools import combinations


def ball(d, k):
    a = total = 1
    for j in range(min(d,k)):
        a = a*(d-j)//(j+1)
        total += a
    return total


def ceil_log2(n):
    return (n-1).bit_length()


def rank(words):
    pivots = {}
    for v in words:
        while v:
            top = v.bit_length()
            if top in pivots:
                v ^= pivots[top]
            else:
                pivots[top] = v
                break
    return len(pivots)


def linear_word(labels, seed):
    return sum(((a & seed).bit_count() % 2) << j for j,a in enumerate(labels))


def avoid_short_relations(d, t):
    """Greedy column labels with no nonempty XOR of <=t distinct labels zero."""
    labels = []
    for _ in range(d):
        avoid = {0}
        for n in range(1, min(t, len(labels)+1)):
            for subset in combinations(labels, n):
                u = 0
                for a in subset:
                    u ^= a
                avoid.add(u)
        x = 1
        while x in avoid:
            x += 1
        labels.append(x)
    return labels


def row_counts(d):
    """Common count of each nonzero two-bit input column type in Section 8."""
    return 1 << (d-2)


def small_columns(d, wide):
    assert d >= 3
    a = row_counts(d)
    n = (d+1)*a
    if wide:
        return list(range(1 << d)) + [0]*(n-(1 << d))
    return [(1 << d)-1]*a + [1 << j for j in range(d) for _ in range(a)]


def check_value(z):
    """Parity check with columns 1,..,d. Use d=2**r-1."""
    s = 0
    while z:
        v = z & -z
        s ^= v.bit_length()
        z ^= v
    return s


def split_hamming(z, d):
    """Write z = one-local-bit residual XOR a vector in a common subspace."""
    r = (d+1).bit_length()-1
    s = check_value(z) & ((1 << r)-1)
    bit = 1 << (s-1) if s else 0
    return bit, z ^ bit


@dataclass(frozen=True)
class Pair:
    """Section 10 pair. The first d raw inputs are the private unit columns."""
    r: int

    def __post_init__(self):
        if self.r < 4:
            raise ValueError("Use r >= 4")

    @property
    def d(self): return (1 << self.r)-1

    @property
    def q(self): return self.r

    @property
    def groups(self): return (self.d+self.q-1)//self.q

    @property
    def n(self): return self.d + self.groups*(1 << (self.q+self.r))

    @property
    def radius(self): return self.groups + self.groups%2

    @property
    def full(self): return (1 << self.d)-1

    def index(self, group, z, seed):
        assert 0 <= group < self.groups and 0 <= z < (1 << self.q)
        assert 0 <= seed < (1 << self.r)
        return self.d + (((group << self.q) | z) << self.r) + seed

    def affine(self, seed):
        # Vector whose j-th coordinate is 1 + <seed, j>, j=1,...,d.
        return self.full ^ linear_word(range(1,self.d+1),seed)

    def column(self, i, wide):
        assert 0 <= i < self.n
        if i < self.d:
            return 1 << i
        gz,seed = divmod(i-self.d,1 << self.r)
        group,z = divmod(gz,1 << self.q)
        base = self.affine(seed)
        return base ^ (((z << (group*self.q)) & self.full) if wide else 0)

    def change(self, indices, wide):
        y = 0
        for i in indices:
            y ^= self.column(i,wide)
        return y

    def intervention(self, target, rng=None):
        """Sparse XOR mask. Low change 0, high change target.

        If supplied, rng randomizes the base columns subject to cancellation.
        Repeated flips to a raw coordinate cancel modulo two.
        """
        assert 0 <= target <= self.full
        seeds = [0]*self.groups
        balance = 0
        if rng is not None:
            for i in range(self.groups):
                seeds[i] = rng.randrange(1 << self.r)
                balance ^= seeds[i]
        if self.groups % 2 == 0:
            seeds[-1] ^= balance
        items = set()
        for i,u in enumerate(seeds):
            z = (target >> (i*self.q)) & ((1 << self.q)-1)
            items.add(self.index(i,z,u))
        if self.groups % 2:
            items.symmetric_difference_update([self.index(0,0,balance)])
        return tuple(sorted(items))

    def sample(self,rng,extra=0):
        """Exact marginal of baseline output and controlled output change.

        The exact joint baseline for BOTH maps on one underlying uniform raw
        input is two independent uniform words. Private pads make the low output
        uniform, and the difference map is onto by the intervention identity.
        """
        z = rng.getrandbits(self.d)
        flips = set(self.intervention(z,rng))
        for _ in range(extra):
            flips.symmetric_difference_update([rng.randrange(self.n)])
        a,b = rng.getrandbits(self.d),rng.getrandbits(self.d)
        return dict(r=self.r, n=self.n, d=self.d, perturbation=sorted(flips),
                    low_start=hex(a), high_start=hex(b),
                    low_after=hex(a ^ self.change(flips,False)),
                    high_after=hex(b ^ self.change(flips,True)),
                    intended_displacement=hex(z), extra_random_flips=extra)

    def summary(self):
        d,q = self.d,self.q
        lower = d-(ball(d,self.radius).bit_length()-1)
        upper = min(d-self.r, self.r+1+self.groups*(q-((q+1).bit_length()-1)))
        return dict(r=self.r, outputs=d, raw_inputs=self.n, edits=self.radius,
                    private=d-1, low_public=self.r+1, high_lower=lower, high_upper=upper)


if __name__ == "__main__":
    import argparse, json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--r",type=int,default=6,choices=range(4,15))
    parser.add_argument("--count",type=int,default=4)
    parser.add_argument("--seed",type=int,default=8128)
    parser.add_argument("--extra",type=int,default=0)
    a = parser.parse_args()
    rng = Random(a.seed)
    pair = Pair(a.r)
    for _ in range(a.count):
        print(json.dumps(pair.sample(rng,a.extra), sort_keys=True))
