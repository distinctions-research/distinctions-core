"""Check the public renewal ledger against named Lean declarations and proof terms."""
import argparse
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / 'maps'
KEYS = frozenset("""access second-visit exchange width weight space density static short late
live local trace stale rank support writer arc address hidden report parity path
four-turn monitored persistent loss conditional-floor spin-disk unequal-arms twelve five-optimum six-packing sixteen seat angular angular-loss two-scores ray loan station compromise compulsory first-visit
recoil balance-finite controller contraction turn-gains
two-reads tilt predictor shared-arrow prepared-bank cold-path clear-radius dated-echo minimum-echo seven-tests six-pulses borrow-cross forty-eight lost-words odd-probe exit-pair packed ring-visits home-echo home-space home-defect home-age home-probe home-period recurrent-set permanent-distance permanent-inverse fixed-tests four-questions two-axis exact-reports crossed-turn independent-test signal-control uniform-exchange travelers local-wall archive-size repeated-cover step-pressure seven-label quiet-cycle three-horizons echo-forms split-report delivery-cuts last-turn corner-echo patch-scale work-access alignment-loss
twin-width middle-copy one-wave blind-ring coin-test ring-game fair-side formation-box trail-law trail-mean exit-keys relay-history relay-route relay-budget return-rank full-return lost-tail
paid-run billion post-sales lean-start thin-fuel priced-sign closed-stock stock-rate
single-draw one-switch mask-cost mask-law sample-law last-reader collected orientation
pair-average zero-blocks outside-test slot-extract slot-average slot-dilution two-slot noisy-archive
quiet-price quiet-equality physical-cut trip-wire trip-fault repeat-prefix repeat-fare verdict-rank
reads-failure equal-verdict entry-space route-phase pulse-lower pulse-upper mixer-price charge-source
off-path
physical-echo quantum-arrow
source-floor spectral local-gates routing source action anonymous filtration renewal""".split())


def rows(path):
    with path.open(encoding='utf-8', newline='') as f:
        yield from csv.DictReader(f, delimiter='\t')


def dependencies(graph, name):
    seen, stack = set(), [name]
    while stack:
        node = graph[stack.pop()]
        for target in node['direct'] + node['via_helpers']:
            if target not in seen:
                stack.append(target)
                seen.add(target)
    return seen


def check(records, graph, public):
    ids, used, pending = set(), set(), []
    for item in records:
        key, name = item['id'], item['theorem']
        if set(item) != {'id','status','theorem','requires','scope'} or not item['scope'].strip():
            raise ValueError(f'{key} needs a scope and the five ledger columns')
        if key in ids:
            raise ValueError(f'duplicate item {key}')
        ids.add(key)
        if item['status'] == 'open':
            if name or item['requires']:
                raise ValueError(f'{key} assigns a proof to an open question')
            pending.append(key)
            continue
        if item['status'] != 'checked' or name not in public or name not in graph or name in used:
            raise ValueError(f'{key} needs a distinct public indexed theorem')
        used.add(name)
        needed = set(item['requires'].split(',')) if item['requires'] else set()
        missing = needed - (dependencies(graph, name) & public)
        if missing:
            raise ValueError(f'{key} expected proof dependencies {sorted(missing)}')
    if ids != KEYS:
        raise ValueError(f'check ledger keys {sorted(ids ^ KEYS)}')
    return pending


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--require-closure', action='store_true',
                    help='exit 2 while the central renewal question is open')
    ap.add_argument('--json', action='store_true')
    args = ap.parse_args()
    lean = MAP / 'lean'
    graph = json.loads((lean / 'proofs.json').read_text(encoding='utf-8'))['theorems']
    public = {r['name'] for r in rows(lean / 'declarations.tsv')
              if r['access'] == 'public' and r['kind'] in ('theorem','lemma')}
    records = list(rows(MAP / 'renewal.tsv'))
    pending = check(records, graph, public)
    if args.json:
        print(json.dumps({'open': pending, 'claims': records}, ensure_ascii=False))
    else:
        print(len(records) - len(pending), 'checked entries. Open items include', ', '.join(pending))
    if args.require_closure and 'renewal' in pending:
        raise SystemExit(2)


if __name__ == '__main__':
    main()
