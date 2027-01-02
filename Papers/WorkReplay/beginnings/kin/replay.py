#!/usr/bin/env python3
"""Exact local checks and complete finite trajectories. Standard library only."""
from collections import Counter
from itertools import product
from math import comb, log2, sqrt, exp
from random import Random


def vel(z):
    mobile, direction, speed, p = z
    return mobile*direction*speed


def turn(z):
    m, h, k, p = z
    return m, -h if m else h, k, p


def mirror(z):
    m, h, k, p = z
    return m, -h, k, p


def scatter(l, r, q):
    """q and p are integers packing two XOR coordinates."""
    u, v = vel(l), vel(r)
    assert u > v
    x, y = list(r), list(l)
    if x[0]:
        x[3] ^= q
    if y[0]:
        y[3] ^= q
    if u > 0 > v and (l[3] ^ r[3] ^ q) == 3:
        x[2], y[2] = y[2], x[2]
    return tuple(x), tuple(y)


def local_tests():
    tuples = list(product((0, 1), (-1, 1), (1, 2), range(4)))
    ct = 0
    for l, r, q in product(tuples, tuples, range(4)):
        u, v = vel(l), vel(r)
        if u <= v:
            continue
        x, y = scatter(l, r, q)
        assert vel(turn(x))-vel(turn(y)) == u-v
        assert scatter(turn(x), turn(y), q) == (turn(l), turn(r))
        assert scatter(mirror(r), mirror(l), q) == (mirror(y), mirror(x))
        assert sum(map(abs, (u, v))) == sum(map(abs, (vel(x), vel(y))))
        ct += 1
    for word in product(range(-2, 3), repeat=5):
        pairs = list(zip(word, word[1:]+word[:1]))
        forward = sum(max(0, u-v) for u, v in pairs)
        back = sum(max(0, v-u) for u, v in pairs)
        assert forward == back
        idle = sum(min(abs(u), abs(v)) for u, v in pairs if u*v > 0)
        assert forward + idle == sum(map(abs, word))
    print(f"Local reversal, reflection and rates passed for {ct} active rows and all 3125 five-velocity words.")


def presentation(x, win, triples, undo=False):
    t = [list(z) for z in triples]
    def edges():
        for i, ok in enumerate(win):
            if ok and win[i-1]:
                t[i][1] ^= t[i-1][2]
                t[i-1][1] ^= t[i][2]
    if undo:
        edges()
    for i, ok in enumerate(win):
        if not ok:
            continue
        a, h, w = t[i]
        if undo:
            a, h, w = w, h ^ w, a ^ w
        if x[i]:
            a, h = h, a
        if not undo:
            a, h, w = a ^ w, h ^ a, a
        t[i] = [a, h, w]
    if not undo:
        edges()
    return tuple(map(tuple, t))


def put(x, s, win, triples, payload):
    r = tuple(t ^ (s[i-1] & s[i]) for i, t in enumerate(x))
    return r, tuple(s), presentation(x, win, triples), tuple(payload)


def get(state):
    r, s, raw, payload = state
    x = tuple(t ^ (s[i-1] & s[i]) for i, t in enumerate(r))
    public = tuple(t ^ (s[i-1] | s[i]) for i, t in enumerate(r))
    win = [int(a == b) for a, b in zip(x, public)]
    assert sum(x) % 2 == 0
    for i in range(len(payload)):
        a, b, m, c, d = win[5*i:5*i+5]
        assert a+b == c+d == 1
    return x, win, presentation(x, win, raw, True)


def make(n, gap, right_fast, rng):
    assert n % 2 == 0 and 0 < gap < n
    x = [rng.randrange(2) for _ in range(5*n)]
    x[0] ^= sum(x) % 2
    win = []
    pay = []
    for i in range(n):
        a, b = rng.randrange(2), rng.randrange(2)
        m = int(i in (0, gap))
        win.extend((a, 1-a, m, 1-b, b))
        if m:
            h = 1 if i == 0 else -1
            k = 1 + ((h == 1) == right_fast)
        else:
            h, k = rng.choice((-1, 1)), rng.choice((1, 2))
        pay.append((h, k, rng.randrange(4)))
    prev = rng.randrange(2)
    s = []
    for ok in win:
        prev ^= 1-ok
        s.append(prev)
    t = tuple(tuple(rng.randrange(2) for _ in range(3)) for _ in x)
    return put(x, s, win, t, pay)


def word(state):
    s, payload = state[1], state[3]
    return [(int(s[5*i+1] == s[5*i+2]),)+z for i, z in enumerate(payload)]


def reverse(state):
    return state[:3]+(tuple(turn(z)[1:] for z in word(state)),)


def cues(state):
    x, win, _ = get(state)
    return [2*(win[i] ^ win[(i+1) % len(x)]) + (x[i] ^ x[(i+1) % len(x)])
            for i in range(4, len(x), 5)]


def step(state, i):
    x, win, triples = get(state)
    s, pay = list(state[1]), list(state[3])
    j = (i+1) % len(pay)
    a, b = 5*i+4, 5*j
    z = word(state)
    l, r = z[i], z[j]
    q = 2*(win[a] ^ win[b]) + (x[a] ^ x[b])
    l1, r1 = scatter(l, r, q)
    win[a-2], win[b+2] = l1[0], r1[0]
    pay[i], pay[j] = l1[1:], r1[1:]
    for v in (a-1, a, b, b+1):
        win[v] ^= 1
    # Six adjacent reports. The right exterior shared reading stays fixed.
    right = s[b+2]
    for off in range(6):
        idx = (a-2+off) % len(s)
        s[idx] = s[idx-1] ^ (1-win[idx])
    assert s[b+2] == right
    out = put(x, s, win, triples, pay)
    assert get(out) == (x, win, triples)
    return out


def xor(values):
    result = 0
    for v in values:
        result ^= v
    return result


def histories():
    rng = Random(914)
    total = 0
    for d in range(1, 10):
        n = 12
        src = make(n, d, True, rng)
        evidence = cues(src)
        command = src[3][0][2] ^ src[3][d][2] ^ xor(evidence[:d])
        outputs = Counter()
        for moves in product((0, 1), repeat=d-1):
            left, right, state = 0, d, src
            for advance in moves:
                if advance:
                    state = step(state, left)
                    left += 1
                else:
                    right -= 1
                    state = step(state, right)
            assert right == left+1
            assert state[3][left][2] ^ state[3][right][2] ^ evidence[left] == command
            state = step(state, left)
            assert (vel(word(state)[right]) == 2) == (command != 3)
            assert cues(state) == evidence
            outputs[state] += 1
            total += 1
        assert len(outputs) == d
        assert sorted(outputs.values()) == sorted(comb(d-1, i) for i in range(d))
    print(f"All {total} approach words through gap 9 agree on their respective commands.")
    print("Complete output multiplicities for gap 9:", *sorted(outputs.values()))
    n = 95
    missing = sum(comb(n, i)*2**i/3**n*log2(comb(n, i)) for i in range(n+1))
    print(f"Missing conditional order entropy at gap 96: {missing:.6f} bits.")


def intervention():
    # Two complete starts with identical decoded inputs and opposite first
    # archive contribution on one edge. Take all sixteen paired tests.
    rng = Random(234)
    tally = Counter()
    for _ in range(16):
        st = make(16, 7, True, rng)
        x, win, triples = get(st)
        before = cues(st)
        j = 5+3
        win[j] ^= 1
        win[j+1] ^= 1
        s = list(st[1])
        s[j] ^= 1
        alt = put(x, s, win, triples, st[3])
        assert get(alt) == (x, win, triples)
        assert before[1] ^ cues(alt)[1] == 2
        assert sum(a != b for a,b in zip(before, cues(alt))) == 1
        for edge in (0, 6, 1, 2, 5, 4):
            st, alt = step(st, edge), step(alt, edge)
            assert list(map(vel,word(st))) == list(map(vel,word(alt)))
        bit = (st[3][3][2] ^ st[3][4][2] ^ before[3]) & 1
        st, alt = step(st,3), step(alt,3)
        changed = vel(word(st)[4]) != vel(word(alt)[4])
        assert changed == bool(bit)
        tally[changed] += 1
    assert len(tally) == 2
    print(f"One earlier archive bit toggled in 16 pairs. Steering reversed in all {tally[True]} cases with channel two high and zero others.")


def recurrent():
    rng = Random(114)
    n = 12
    seen = Counter()
    for _ in range(24):
        src = state = make(n, 6, True, rng)
        q = cues(src)
        bulk = xor(q)
        contacts, path, old, first = 0, [], None, None
        while contacts < 12:
            z = word(state)
            u = list(map(vel, z))
            choices = []
            for i in range(n):
                choices.extend([i]*max(0, u[i]-u[(i+1) % n]))
            assert len(choices) == 3
            i = rng.choice(choices)
            j = (i+1) % n
            if u[i] > 0 > u[j]:
                command = z[i][3] ^ z[j][3] ^ q[i]
                if contacts:
                    assert command == old ^ bulk
                    assert len(path)-last == n-1
                if contacts == 0:
                    first = command
                if contacts == 1:
                    seen[first, command] += 1
                contacts += 1
                last, old = len(path), command
            state = step(state, i)
            assert cues(state) == q
            path.append(i)
        inv = reverse(state)
        for i in reversed(path):
            inv = step(inv, i)
        assert inv == reverse(src)
    print("24 disordered rings, 288 collisions. Alternation, intervals, complete physical reversal passed.")
    # Count the four-cycle mean using every pair of initial comparison words.
    means = Counter()
    for c, d in product(range(4), repeat=2):
        speed_sign, net = 1, 0
        for h in (c, d, c, d):
            if h == 3:
                speed_sign *= -1
            net += speed_sign
        means[net] += 1
    assert means == {4: 9, 0: 7}
    print("Of 16 equiprobable two-command inputs, 9 persist and 7 balance within four collisions.")


def experiment(trials=12000, d=32, t=8.):
    # Isolated line. All trials count, including ties and adverse fluctuations.
    rng = Random(139)
    counts = Counter()
    for _ in range(trials):
        direction = rng.choice((-1, 1))
        fast_left_packet = direction == 1
        k = 1+fast_left_packet
        x, y = rng.randrange(4), rng.randrange(4)
        left, right = 0, d
        q = [rng.randrange(4) for _ in range(d)]
        while right-left > 1:
            if rng.randrange(3) < k:
                x ^= q[left]
                left += 1
            else:
                right -= 1
                y ^= q[right]
        l, r = (1, 1, k, x), (1, -1, 3-k, y)
        a, b = scatter(l, r, q[left])
        outsign = 1 if vel(b) == 2 else -1
        signed = 0
        time = rng.expovariate(3)
        while time <= t:
            signed += 1 if rng.randrange(3) < vel(b) else -1
            time += rng.expovariate(3)
        counts['persist'] += outsign == direction
        counts['error'] += outsign*signed <= 0
        counts['net'] += signed*direction
    print(f"Unfiltered sample size {trials}, gap {d}, elapsed after collision {t:g}.")
    print(f"Incoming faster side retained {counts['persist']/trials:.5f} (exact 0.75000).")
    print(f"Net transfer sign errors including ties {counts['error']/trials:.5f} (bound {exp(-(3-2*sqrt(2))*t):.5f}).")
    print(f"Mean transfer along incoming faster side {counts['net']/trials:.5f} (exact {t/2:.5f}).")


if __name__ == '__main__':
    local_tests()
    histories()
    intervention()
    recurrent()
    experiment()
    print("All checks passed.")
