"""Publish source headers and transitive Lean dependencies. Run without flags to check."""
import argparse
import csv
import io
import json
from collections import defaultdict
import re
import sys

import find
from index_lean import ROOT

TABLE = 'maps/lean/theorems.tsv'
COLUMNS = ['project', 'module', 'name', 'access', 'path', 'line', 'axioms', 'statement']
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}
DIVISION = 'Theorems'
BACK = '[All modules](../THEOREM_INDEX.md)'


def key(p):
    return p.project, p.details['module'], p.title


def sources():
    return sorted((d for d in find.declarations(list(find.files())) if d.kind == 'proof'),
                  key=lambda d: (find.PROJECTS.index(d.project), d.path, d.line))


def export(project, proofs):
    """Check every named proof against the clean environment, including private names."""
    need = {key(p) for p in proofs if p.project == project}
    if not need:
        raise ValueError('No named proofs')
    result = {}
    kernels = set()
    for line in sys.stdin:
        mod, name, kernel, used = json.loads(line)
        if kernel in kernels or set(used) - ALLOWED:
            raise ValueError(f'Unexpected kernel declaration {kernel}')
        kernels.add(kernel)
        k = project, mod, name
        if k in need:
            if k in result:
                raise ValueError(f'Ambiguous declaration {name}')
            result[k] = ','.join(sorted(used))
    if missing := need - result.keys():
        raise ValueError(f'Missing {len(missing)} proof terms, including {min(missing)}')
    if project == find.SHARED:
        expected = json.loads((ROOT/'maps/lean/proofs.json').read_text())['kernel_theorem_count']
        if len(kernels) != expected:
            raise ValueError(f'Found {len(kernels)} terms, expected {expected}')
    print(f'{project} · {len(result)} named proofs in {len(kernels)} kernel theorems')
    return result


def earlier(proofs):
    old = defaultdict(dict)
    for row in find.rows('Guide/Axioms.csv'):
        used = row['transitive_axioms'][2:-1].split(', ')
        old[row['project'], row['origin']][row['declaration']] = ','.join(sorted(filter(None, used)))
    result = {}
    for p in proofs:
        if p.project == find.SHARED:
            continue
        project, mod, name = key(p)
        matches = [v for k, v in old[project, mod].items() if k == name or k.endswith('.' + name)]
        if len(matches) != 1:
            raise ValueError(f'Review the earlier audit for {name}')
        result[key(p)] = matches[0]
    return result


def saved():
    rows = list(find.rows(TABLE))
    out = {(r['project'], r['module'], r['name']): r['axioms'] for r in rows}
    if len(out) != len(rows):
        raise ValueError('Duplicate rows')
    return out


def formatted(proofs, reports):
    stream = io.StringIO()
    table = csv.writer(stream, delimiter='\t', lineterminator='\n')
    table.writerow(COLUMNS)
    groups = defaultdict(list)
    for p in proofs:
        project, mod, name = key(p)
        used = reports[key(p)]
        if used and set(used.split(',')) - ALLOWED:
            raise ValueError(f'Unexpected dependencies for {name}')
        statement = ' '.join(p.details['signature'].split())
        if not statement or ':= by' in statement:
            raise ValueError(f'Check source header at {p.path}:{p.line}')
        table.writerow([project, mod, name, p.details['access'], p.path, p.line, used, statement])
        groups[project, mod].append((p, used, statement))
    yield TABLE, stream.getvalue()
    top = ['# Theorem index', '',
           f'**{len(proofs):,} named proofs in four projects.** Open a module below for its declarations. '
           'Each name links to the proof. The [complete table](maps/lean/theorems.tsv) gives one row '
           'per proof, including private lemmas. Source headers retain the local notation. '
           'Open the enclosing section for variables and type classes.', '',
           '[Five checks](Guide/QuickCheck.md) · [Build instructions](Guide/Formalization.md) · '
           '[Proof dependencies](maps/lean/README.md) · [Search by idea](Guide/Search.md)', '',
           'The last column in each module lists axioms reached through types, definitions and '
           'proof terms. A dash means none. The allowed set is `propext`, `Quot.sound` and '
           '`Classical.choice`. These are separate from a theorem’s mathematical hypotheses. '
           'Compiler helpers count in the kernel audit and have no separate source entry.', '',
           '~~~sh', 'python3 -B tools/find.py --show parity_from_jordan --json', '~~~', '']
    for i, project in enumerate(find.PROJECTS):
        parts = [(m, items) for (p, m), items in groups.items() if p == project]
        top.extend([f'## {project}', '', f'{sum(len(items) for _, items in parts):,} named proofs.',
                    '', '| Module and statements | Source | Proofs |', '|---|---|---:|'])
        chunk, size, page = [], 0, 0
        for mod, items in parts:
            if size >= 240:
                yield filename, '\n'.join(chunk) + '\n'
                chunk, size = [], 0
            if not chunk:
                page += 1
                filename = f'{DIVISION}/{i+1}-{page:02}.md'
                chunk = [f'# {project} · {page}', '', BACK, '',
                         'A dash in the last column means no axioms were found. '
                         'See the source for enclosing variables.', '']
            path = items[0][0].path
            title = mod.replace('.', ' ')
            anchor = title.lower().replace(' ', '-')
            short = path.rsplit('/', 1)[-1]
            top.append(f'| [{mod}]({filename}#{anchor}) | [{short}]({path}) | {len(items)} |')
            chunk.extend([f'## {title}', '', f'[{path}](../{path})', '',
                          '| Name | Statement in context | Transitive axioms |', '|---|---|---|'])
            for p, used, statement in items:
                header = re.sub(r'^.*?\b(?:theorem|lemma)\s+\S+\s*', '', statement)
                ticks = chr(96) * (1 + max(map(len, re.findall(r"`+", header)), default=0))
                body = ticks + ' ' + header.replace('|', r'\|') + ' ' + ticks
                deps = used.replace(',', ', ') or '—'
                chunk.append(f'| [`{p.title}`](../{p.path}#L{p.line}) | {body} | {deps} |')
            chunk.append('')
            size += len(items)
        if chunk:
            yield filename, '\n'.join(chunk) + '\n'
        top.append('')
    yield 'THEOREM_INDEX.md', '\n'.join(top)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--write', action='store_true', help='read shared Footprint.lean JSON lines from stdin')
    group.add_argument('--compare', choices=find.PROJECTS, help='compare one compiled project from stdin')
    args = cli.parse_args()
    proofs = sources()
    if args.compare:
        new = export(args.compare, proofs)
        old = saved()
        changed = [k for k, v in new.items() if old.get(k) != v]
        if changed:
            raise SystemExit(f'{len(changed)} changed footprints including {changed[:3]}')
        return
    reports = earlier(proofs) | export(find.SHARED, proofs) if args.write else saved()
    if set(reports) != {key(p) for p in proofs}:
        raise SystemExit('Different theorem inventory')
    wanted = set()
    for path, value in formatted(proofs, reports):
        target = ROOT/path
        wanted.add(target)
        if args.write:
            target.parent.mkdir(exist_ok=True)
            target.write_text(value, encoding='utf-8')
        elif target.read_text(encoding='utf-8') != value:
            raise SystemExit(f'Stale {path}')
    if set((ROOT/DIVISION).glob('*.md')) - wanted:
        raise SystemExit('Review obsolete theorem pages')
    print(f'{len(proofs)} named proofs · {len(wanted)-2} pages')


if __name__ == '__main__':
    main()
