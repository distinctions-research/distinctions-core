"""Prose checks for the edited guides and landing page. Books and papers are sources."""
import argparse
import re
from html.parser import HTMLParser
from reader import books, guides, root

FILLER = re.compile(
    r"\b(?:todo|tbd|fixme|lorem ipsum|insert (?:text|title) here|"
    r"it is (?:important|worth) (?:to note|noting) that|in today's (?:world|landscape)|"
    r"let us delve|delve into|at its core|in this section we will|without further ado|"
    r"the key takeaway|game.changing|groundbreaking|revolutionary|first.ever|"
    r"as (?:an? )?(?:ai|language model)|as previously mentioned|needless to say)\b", re.I)


class Landing(HTMLParser):
    def __init__(self):
        super().__init__()
        self.lines = {}
        self.errors = []
        self.live = False

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'p':
            self.live = self.getpos()[0]
        if tag == 'img' and not attrs.get('alt', '').strip():
            self.errors.append((self.getpos()[0], 'describe image'))
        if tag in ('svg','video') and not attrs.get('aria-label'):
            self.errors.append((self.getpos()[0], 'label visual'))

    def handle_data(self, data):
        if self.live:
            self.lines[self.live] = self.lines.get(self.live,'') + data

    def handle_endtag(self, tag):
        if tag == 'p':
            self.live = False


def blocks(text):
    """Skip commands, display equations, section titles and lookup table cells."""
    fence = None
    para = []
    first = 0
    for no, raw in enumerate(text.splitlines()+[''], 1):
        line = raw.strip()
        if fence:
            if line == fence:
                fence = None
            continue
        if line.startswith(('~~~', '\x60'*3)) or line == '$$':
            fence = line[:3]
        if not line or fence or line.startswith(('#','|','<!--','![')):
            if para:
                yield first, ' '.join(para)
                para = []
            continue
        if para and re.match(r'(?:[-*+]|\d+[.)])\s+',line):
            yield first, ' '.join(para)
            para = []
        if not para:
            first = no
        para.append(line)


def check(name, text, seen, report):
    if name == 'index.html':
        html = Landing()
        html.feed(text)
        html.close()
        yield from html.errors
        items = html.lines.items()
    else:
        for m in re.finditer(r'!\[\s*\]\(', text):
            yield text.count('\n',0,m.start())+1, 'describe image'
        items = blocks(text)
    for no, passage in items:
        prose = re.sub(r'\[([^]]*)\]\([^)]+\)',r'\1',passage)
        prose = re.sub(r'\x60[^\x60]+\x60|\$[^$]+\$', ' ',prose)
        match = FILLER.search(prose)
        if match:
            yield no, 'revise '+repr(match.group())
        if len(prose.split()) > 150:
            yield no, 'split the paragraph or move detail to a note'
        for sentence in re.split(r'(?<=[.?!])\s+',prose):
            words = re.findall(r"[\w’']+",sentence.lower())
            if len(words) >= 45:
                report.append(f'{name}:{no} — {len(words)} words, read aloud')
            if len(words) >= 18:
                key = ' '.join(words)
                if key in seen:
                    yield no, 'sentence repeated from '+seen[key]
                seen[key] = f'{name}:{no}'


def fixtures():
    seen = {}
    def run(s, name='test.md'):
        return list(check(name,s,seen,[]))
    assert run('It is worth noting that the apparatus is ready.')
    assert run('![](test.png)')
    assert run('<img src="test.png">','index.html')
    assert not run('~~~\nTODO\n~~~\n\nWe saw four records.')
    line = 'A test can give the right answer today and fail after we press the same button a second time.'
    assert not run(line)
    assert run(line)
    assert run('word '*151)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--report',action='store_true',help='also show long sentences for human review')
    args = ap.parse_args()
    fixtures()
    pages = sorted(set(guides()) - books.keys()) + ['index.html']
    seen, errors, report = {}, [], []
    for page in pages:
        for no, issue in check(page,(root/page).read_text(),seen,report):
            errors.append(f'{page}:{no} — {issue}')
    for note in errors+(report if args.report else []):
        print(note)
    print(f'{len(pages)} pages, {len(errors)} editing errors, {len(report)} longer sentences')
    raise SystemExit(int(bool(errors)))
