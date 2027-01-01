"""Independent rational tests of seeding, return currents and hidden offsets.

Use the transition law itself to propagate both conditional distributions.
Use a separate signed edge array to compare with the energy identities.
"""
from fractions import Fraction as F
from random import Random

def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def trial(edges, waits, seed, detector, horizon):
    size = len(waits)
    degree = waits[:]
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    assert min(degree) > 0 and dot(seed, detector) == 0
    m = dot(seed, seed)
    r = dot(detector, detector)
    p = F(m, sum(degree))
    delta = min(F(k, d) for k, d in zip(waits, degree))
    mass = [[F(0)]*size for _ in range(2)]
    for (i, j), s in zip(edges, seed, strict=True):
        if s:
            if s < 0:
                i, j = j, i
            mass[0][j] += F(1, m)
            mass[1][i] += F(1, m)

    def density():
        return [(x-y)*m/d for (x,y),d in zip(zip(*mass),degree,strict=True)]

    current = list(seed)
    own = other = F(0)
    energy = [m]
    differences = []
    for n in range(1, horizon+1):
        u = density()
        differences.append([a-b for a,b in zip(*mass)])
        old = 2*energy[-1] - sum(d*x*x for d,x in zip(degree,u))
        for arm, distribution in enumerate(mass):
            next_mass = [v*w/d for v,w,d in zip(distribution,waits,degree)]
            for e, (i,j) in enumerate(edges):
                a = distribution[i]/degree[i]
                b = distribution[j]/degree[j]
                next_mass[j] += a
                next_mass[i] += b
                own += (a-b) * (1-2*arm) * seed[e]
                other += (a-b) * (1-2*arm) * detector[e]
            assert sum(next_mass) == 1 and min(next_mass) >= 0
            mass[arm] = next_mass

        current = [z + u[i] - u[j] for z,(i,j) in zip(current,edges)]
        q = dot(current,current)
        v = density()
        remaining = 2*q - sum(d*x*x for d,x in zip(degree,v))
        assert 0 <= remaining <= old
        assert old-remaining == sum(d*(x+y)**2 for d,x,y in zip(degree,u,v))
        assert own == dot(seed,current)/m-1 and -2 <= own <= 0
        assert other == dot(detector,current)/m and m*other**2 <= r
        energy.append(q)
        if n%2 == 0:
            assert own == energy[n//2]/m-1
            assert m*other**2 <= -r*own*(1+own)
    differences.append([a-b for a,b in zip(*mass)])
    distances = [sum(map(abs,z))/2 for z in differences]
    assert 8*p*delta*sum(d*d for d in distances[:-1]) <= 1
    for w in ((1,1),(1,0,0,1),(1,3,3,1),(2,2,1,2,1)):
        assert sum(w[::2]) == sum(w[1::2])
        alt = fee = 0
        for count in reversed(w):
            fee += abs(alt)
            alt = count - alt
        score = F(0)
        for k in range(len(differences)-len(w)+1):
            ds = differences[k:k+len(w)]
            tv = sum(abs(dot(z,w)) for z in zip(*ds))/(2*sum(w))
            score += tv**2
        assert 8*p*score <= F(2*fee,sum(w))**2 * (1-2*p*distances[0]**2)
    return own, other


def current_tests():
    if not __debug__:
        raise ValueError('Enable Python assertions')
    parallel = [(0,1)]*2
    assert trial(parallel, [2,2], [1,0], [0,-1], 2) == (-F(1,2),F(1,2))
    assert trial(parallel, [0,0], [1,0], [0,-1], 1) == (-1,1)
    assert trial([(0,1)], [0,0], [1],[0], 1) == (-2,0)
    rng = Random(2201)
    runs = 80
    for _ in range(runs):
        size = rng.randrange(2,7)
        edges = [(x,(x+1)%size) for x in range(size)]
        for _ in range(rng.randrange(6)):
            edges.append(tuple(rng.sample(range(size),2)))
        waits = [rng.randrange(5) for _ in range(size)]
        seed = [1,0] + [rng.choice([-1,0,1]) for _ in edges[2:]]
        detector = [0 if s else rng.choice([-1,1]) for s in seed]
        trial(edges, waits, seed, detector, 10)
    return f'{runs} exact rational networks, 800 horizons, 4 hidden offset laws, 3 sharp examples'


if __name__ == '__main__':
    print(current_tests())
