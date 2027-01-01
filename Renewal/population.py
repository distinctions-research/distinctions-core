"""Direct finite trials of the delayed cell. No mean-field transition probabilities.

Run with Python 3.12. Every offer is counted. The second window is fixed
before sampling and disjoint from the first. The same law applies to both.
"""
from random import Random
from statistics import fmean
from pathlib import Path
import csv
import sys


def run(n, spent, denominator, seed, half_sweeps=120):
    rng = Random(seed)
    pick = rng.randrange
    signs = [1]*(n//2) + [-1]*(n//2)
    rng.shuffle(signs)
    # All local supplies depleted. No initial sign advantage.
    cells = [1]*n
    touched = bytearray(n)
    margin, stock = 0, n
    for epoch in [1, 2]:
        work = waste = direction = active = changes = from_repair = 0
        magnet = absolute = fraction = 0
        offers = n * half_sweeps
        for t in range(offers):
            i = pick(n)
            j = pick(n-1)
            if j >= i:
                j += 1
            k = pick(n-2)
            if k >= min(i, j):
                k += 1
            if k >= max(i, j):
                k += 1
            x, y, s, b = signs[i], signs[j], signs[k], cells[k]
            # Only the resident cell acts on k.
            if x == y:
                new_b = int(s != x)
                new_s = x if not b else -x
            else:
                new_b = b
                new_s = s if not b else -s
            charge = new_b - b
            work += charge
            direction += charge*x
            if charge > 0:
                from_repair += int(bool(touched[i] or touched[j]))
                active += 1
            if new_s != s:
                touched[k] = charge > 0
                changes += 1
            margin += new_s-s
            signs[k], cells[k] = new_s, new_b
            # Sample pair parities directly. The two fair first bits
            # cancel in every population observable measured here.
            a, c = int(pick(denominator) < spent), int(pick(denominator) < spent)
            loss = cells[i] + cells[j] - a - c
            waste += loss
            stock += charge - loss
            cells[i], cells[j] = a, c
            magnet += margin
            absolute += abs(margin)
            fraction += stock
        assert sum(signs)==margin and sum(cells)==stock
        yield dict(n=n, p=f'{spent}/{denominator}',seed=seed,window=epoch,offers=offers,
                   net_repairs=work,net_input=waste,heading=direction,
                   changed=changes,repairs=active,with_repaired_reader=from_repair,
                   mean_m=magnet/(n*offers),mean_abs_m=absolute/(n*offers),
                   spent_fraction=fraction/(n*offers),final_stock=stock)


def main():
    rows = []
    for num, den in ((1,10),(1,8),(3,20),(1,2)):
        for seed in range(1,9):
            rows.extend(run(1024,num,den,seed))
    with Path(sys.argv[1]).open("w", newline="") as out:
        w = csv.DictWriter(out,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    for p in dict.fromkeys(r["p"] for r in rows):
        full = [r for r in rows if r["p"]==p]
        for t in (0,2):
            win = [r for r in full if not t or r["window"]==t]
            total = sum(r["offers"] for r in win)
            print(p,"all" if not t else "second",total,
                  "J",sum(r["net_repairs"] for r in win)/total,
                  "supply",sum(r["net_input"] for r in win)/total,
                  "mean|m|",fmean(r["mean_abs_m"] for r in win),
                  "mean|signed rate|",sum(abs(r["heading"]) for r in win)/total,
                  "reuse",sum(r["with_repaired_reader"] for r in win)/sum(r["repairs"] for r in win),
                  "s",fmean(r["spent_fraction"] for r in win))


if __name__ == '__main__':
    main()
