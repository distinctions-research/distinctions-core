"""Check a flagship from source in a clean directory with Lean 4.19.0 and Python 3.11+."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import index_lean as lean

ROOT, LIB = lean.ROOT, lean.LIB
GROUPS = {
    'access': ('WitnessAccess',),
    'carriers': ('SustainOrigins', 'RallyCarriers'),
    'barrier': ('WitnessMergeBarrier', 'WitnessMergeSeven', 'RallyTwin'),
    'rings': ('RallyChoices', 'RallyShift', 'RallyOddStatic'),
    'echo': ('WitnessGasEcho', 'SustainEcho', 'RallyFormation'),
}
BANNED = re.compile(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b')


def lint():
    total = 0
    for base, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {'.git', '.lake', '.venv', '__pycache__'}]
        for name in files:
            if not name.endswith('.lean'):
                continue
            p = Path(base) / name
            total += 1
            for line, code in lean.source_lines(p.read_text(encoding='utf-8')):
                if bad := BANNED.search(code):
                    raise SystemExit(f'{p.relative_to(ROOT)}:{line} — review {bad[0]}')
    if not total:
        raise SystemExit('No sources')
    print(f'{total} Lean files · no banned proof tokens in code', flush=True)


def check(groups, temp):
    env = {**os.environ, 'LEAN_PATH': str(temp), 'LEAN_NUM_THREADS': '2'}
    version = subprocess.check_output(['lean', '--version'], cwd=LIB, env=env, text=True)
    if 'version 4.19.0,' not in version:
        raise SystemExit('Expected Lean 4.19.0, found ' + version.strip())
    folder = Path('Distinctions/Observer')
    (temp/folder).mkdir(parents=True)
    modules = []
    graph, statements = {}, set()

    def schedule(mod):
        if mod in graph:
            return
        if not mod.startswith('Distinctions.Observer.'):
            raise SystemExit(f'Unexpected dependency {mod}')
        path = Path(*mod.split('.')).with_suffix('.lean')
        imports, decls = lean.scan(mod, (LIB/path).read_text())
        graph[mod] = imports - {'Std'}
        statements.update((mod, d.name) for d in decls if d.kind in ('theorem', 'lemma'))
        for dep in sorted(graph[mod]):
            schedule(dep)
        modules.append(mod)

    for group in groups:
        for stem in GROUPS[group]:
            schedule('Distinctions.Observer.' + stem)

    def build(mod):
        path = Path(*mod.split('.')).with_suffix('.lean')
        dest = temp / path.with_suffix('.olean')
        subprocess.run(['lean', '-DwarningAsError=true', '-o', dest, path],
                       check=True, cwd=LIB, env=env)

    done = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as jobs:
        while len(done) < len(modules):
            layer = [m for m in modules if m not in done and graph[m] <= done]
            if not layer:
                raise SystemExit('Import cycle')
            list(jobs.map(build, layer))
            done.update(layer)
    raw = subprocess.check_output(['lean', '--run', ROOT/'tools/Footprint.lean', *modules],
                                  cwd=LIB, env=env, text=True)
    entries = [json.loads(line) for line in raw.splitlines()]
    actual = {(m, n) for m, n, _, _ in entries}
    if not statements or statements - actual:
        raise SystemExit(f'Check theorem coverage {sorted(statements - actual)}')
    for m in modules:
        print(f'{m.rsplit(".", 1)[1]} · {sum(k == m for k, _ in statements)} named proofs')
    print(f'{len(entries)} kernel theorems including helpers · dependencies ' +
          ', '.join(sorted({a for *_, used in entries for a in used})), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('case', nargs='?', choices=[*GROUPS, 'all', 'lint'], default='all')
    args = ap.parse_args()
    start = time.monotonic()
    lint()
    if args.case == 'lint':
        return
    groups = list(GROUPS) if args.case == 'all' else [args.case]
    with tempfile.TemporaryDirectory() as tmp:
        check(groups, Path(tmp))
    cases = [] if args.case == 'all' else groups
    subprocess.run([sys.executable, '-B', 'tools/flagships.py', *cases], cwd=ROOT, check=True)
    print(f'PASS {args.case} · {time.monotonic() - start:.1f} s')


if __name__ == '__main__':
    main()
