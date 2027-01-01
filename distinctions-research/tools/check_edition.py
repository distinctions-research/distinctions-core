"""Validate the offline reading room in place, with no browser or server."""
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit
from reader import books, guides, root, out
import json, re


class Page(HTMLParser):
    def __init__(self, name, text):
        super().__init__()
        self.name, self.ids, self.links = name, set(), []
        self.math = self.plates = self.chapters = self.figures = self.alts = 0
        self.feed(text)
        self.close()
        assert self.alts == self.figures, (name, 'missing diagram description')
        if name in books:
            assert self.chapters == (16 if 'World' in name else 10), name

    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        if tag in ('h1','h2','h3') and self.name.endswith('.md'):
            assert d.get('id'), (self.name, self.getpos())
        if 'id' in d:
            assert d['id'] not in self.ids, (self.name, 'duplicate ID', d['id'])
            self.ids.add(d['id'])
        if self.name.endswith('.md'):
            assert tag not in ('script','iframe','embed','object','link','style','form','base'), (self.name,tag)
            assert not any(x.startswith('on') for x in d), self.name
        if tag == 'h1':
            self.chapters += 1
        if tag == 'img':
            assert d.get('alt'), self.name
            self.plates += 1
        if tag == 'math':
            self.math += 1
        if tag == 'figure' and d.get('class') == 'map':
            self.figures += 1
        if tag == 'summary' and self.name.endswith('.md'):
            self.alts += 1
        for key in ('href','src','poster','action'):
            if key in d:
                self.links.append(d[key])


def content():
    dest = out/'data'
    index = json.loads((dest/'contents.js').read_text().removeprefix(
        'const catalogue=').removesuffix(', edition=Object.create(null);\n'))
    found = {}
    for key in sorted({v[0] for v in index.values()}):
        for line in (dest/(key+'.js')).read_text().split('\n'):
            if not line:
                continue
            name, data = line.removeprefix('edition[').removesuffix(';').split(']=',1)
            name, data = json.loads(name), json.loads(data)
            assert index[name][0] == key and name not in found, name
            found[name] = data
    assert found.keys() == index.keys()
    assert {k for k in found if k.endswith('.md')} == set(guides())
    sources = {p.relative_to(root).as_posix() for p in root.rglob('*.lean')
               if not any(x.startswith('.') for x in p.relative_to(root).parts)}
    assert {k for k in found if k.endswith('.lean')} == sources
    for k in sources:
        assert found[k] == (root/k).read_text(), k
    return found


def main():
    edition = content()
    pages = {k:Page(k,v) for k,v in edition.items() if k.endswith('.md')}
    assert sum(pages[k].plates for k in books) == 12
    for k in ('Read.html','index.html','Explore.html'):
        pages[k] = Page(k,(root/k).read_text())
    errors = []
    proofs = 0
    for name, page in pages.items():
        for link in page.links:
            u = urlsplit(unquote(link))
            path = u.path or ('Read.html' if name.endswith('.md') else name)
            dest = (root/path).resolve()
            if u.scheme or u.netloc or not dest.is_relative_to(root) or not dest.exists():
                errors.append((name,link,'missing or external'))
                continue
            if not u.fragment:
                continue
            fragment = u.fragment
            if path == 'Read.html' and fragment not in pages[path].ids:
                k,_,anchor = fragment.partition('!')
                if k not in edition:
                    errors.append((name,link,'missing reading room entry'))
                elif k.endswith('.lean') and anchor:
                    if not re.fullmatch(r'L[1-9]\d*',anchor) or int(anchor[1:])>len(edition[k].splitlines()):
                        errors.append((name,link,'missing Lean line'))
                    proofs += 1
                elif anchor and anchor not in pages[k].ids:
                    errors.append((name,link,'missing section'))
            elif path in pages and fragment not in pages[path].ids:
                errors.append((name,link,'missing anchor'))
    for e in errors:
        print(*e)
    print(f'{len(edition)} reading room entries, {sum(len(p.links) for p in pages.values())} links, '
          f'{proofs} Lean line links, {sum(p.math for p in pages.values())} equations, '
          f'{sum(p.figures for p in pages.values())} diagram transcripts, {len(errors)} errors')
    raise SystemExit(int(bool(errors)))


if __name__ == '__main__':
    main()
