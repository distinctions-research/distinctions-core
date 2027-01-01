"""Local publication checks. Run from any directory with Python 3.11+."""
from pathlib import Path
from functools import lru_cache
import argparse, csv, hashlib, json, os, re, sys, zipfile, zlib, subprocess

ROOT = Path(__file__).resolve().parents[1]
SKIP = {'.git', '.lake', '.venv', '__pycache__'}
BAD = re.compile(
    r'https?[:][/][/]|file[:][/][/]|sandbox[:][/]|www[.]|(?:docs|drive)[.]google[.]com|'
    r'(?:libfile|libdir|doc|rpt)_[a-z0-9]{8,}|[/](?:Users|home|workspace|mnt/data)[/]|'
    r'[A-Za-z][:][\\]Users[\\]|(?:ghp_|gho_|AKIA|sk-)[a-z0-9_-]{18,}|'
    r'-----BEGIN [A-Z ]*PRIVATE KEY-----|(?:^|\s)[\w.+-]+@[\w.-]+\.[a-z]{2,}\b',
    re.I | re.M)
issues = []
count = dict(files=0, links=0, pages=0, members=0)

def flag(name, message):
    issues.append(f'{name} — {message}')

def files():
    for base, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in SKIP)
        for d in dirs:
            if (Path(base)/d).is_symlink():
                flag(Path(base)/d, 'linked directory')
        for name in sorted(names):
            yield Path(base) / name

def scan(name, text):
    if name.endswith(('lakefile.toml', 'lake-manifest.json')):
        text = re.sub(r'"https[:][/][/]github[.]com/(?:leanprover-community|leanprover)/'
                      r'(?:mathlib4|plausible|LeanSearchClient|import-graph|ProofWidgets4|aesop|'
                      r'quote4|batteries|lean4-cli)(?:[.]git)?"', '""', text, flags=re.I)
    if name in {'Reader/cover.svg', 'Reader/pairings.svg', 'Reader/reset.svg', 'Reader/formation.svg'}:
        # The SVG namespace names the file format and does not load a resource.
        text = re.sub(r'^<svg xmlns="http[:][/][/]www[.]w3[.]org/2000/svg" ', '<svg ', text)
    match = BAD.search(text)
    if match:
        flag(name, f'check external address, identifier or local path on line {text[:match.start()].count(chr(10))+1}')

def local(src, path):
    target = (src.parent / path).resolve()
    if not target.is_relative_to(ROOT) or not target.exists():
        flag(src.relative_to(ROOT), f'missing or nonlocal target {path}')
    else:
        count['links'] += 1

@lru_cache(maxsize=None)
def headings(path):
    titles = re.findall(r'^#+ (.+)$', path.read_text(), re.M)
    return {re.sub(r'[^\w -]', '', x).lower().replace(' ', '-') for x in titles}


def markdown(path, text):
    prose = re.sub(r'(?ms)^([~]{3}|[\x60]{3}).*?^\1\s*$', '', text)
    for target in re.findall(r'\[[^\]\n]*\]\(([^)\n]+)\)', prose):
        name, _, anchor = target.strip().partition('#')
        if name:
            if name == 'SHA256SUMS' or name.endswith('/SHA256SUMS'):
                if (path.parent / name).resolve() == ROOT/'SHA256SUMS':
                    continue  # Validated by the inventory comparison after the file walk.
            local(path, name)
        dest = (path.parent / name).resolve() if name else path
        if anchor and dest.is_relative_to(ROOT) and dest.is_file():
            if dest.suffix == '.md' and anchor not in headings(dest):
                flag(path.relative_to(ROOT), 'missing heading '+target)
            if dest.suffix == '.lean' and (not re.fullmatch('L[1-9][0-9]*', anchor)
                                            or int(anchor[1:]) > len(dest.read_text().splitlines())):
                flag(path.relative_to(ROOT), 'invalid source location '+target)

def check_pdf(path, label):
    import fitz
    with fitz.open(path) as doc:
        if doc.embfile_count() or doc.get_xml_metadata() or doc.is_encrypted:
            flag(label, 'attachments, metadata or encryption')
        if any(doc.metadata.get(k) for k in ('author','creator','subject','keywords','producer')):
            flag(label, 'document metadata')
        for p in doc:
            if p.get_links() or p.first_annot or p.first_widget:
                flag(label, f'annotations on page {p.number+1}')
            scan(f'{label}, page {p.number+1}', p.get_text())
            count['pages'] += 1

def check_archive(path, label):
    with zipfile.ZipFile(path) as z:
        if z.comment or len(set(z.namelist())) != len(z.namelist()):
            flag(label, 'comment or duplicate members')
        for info in z.infolist():
            n = info.filename
            if (n.startswith('/') or '..' in n.split('/') or '\\' in n or info.comment
                    or not n.endswith(('.csv', '.json')) or info.file_size > 30_000_000):
                flag(label, 'unexpected data member')
                continue
            scan(n, z.read(info).decode())
            count['members'] += 1

def check_image(path, label):
    data = path.read_bytes()
    if not data.startswith(b'\x89PNG\r\n\x1a\n'):
        return flag(label, 'invalid PNG signature')
    i = 8
    blocks = []
    while i + 12 <= len(data):
        end = i + 8 + int.from_bytes(data[i:i+4], 'big')
        kind = data[i+4:i+8]
        if kind not in (b'IHDR', b'IDAT', b'IEND', b'pHYs', b'bKGD', b'PLTE', b'tRNS'):
            flag(label, 'unreviewed PNG chunk '+repr(kind))
        if end+4 > len(data) or zlib.crc32(data[i+4:end]) != int.from_bytes(data[end:end+4], 'big'):
            return flag(label, 'invalid PNG checksum')
        blocks.append(kind)
        i = end+4
        if kind == b'IEND':
            break
    if i != len(data) or b'IDAT' not in blocks or blocks[0] != b'IHDR' or blocks[-1] != b'IEND':
        flag(label, 'malformed image or trailing data')


def check_movie(path, label, deep):
    with path.open('rb') as f:
        if f.read(8)[4:8] != b'ftyp':
            flag(label, 'invalid video header')
    if deep:
        data = json.loads(subprocess.check_output([
            'ffprobe','-v','error','-show_entries','stream=codec_name,width,height,nb_frames:stream_tags:format_tags',
            '-of','json',str(path)]))
        scan(label, json.dumps(data))
        streams = data['streams']
        if len(streams) != 1 or streams[0]['codec_name'] != 'h264':
            flag(label, 'expected a silent H.264 film')
        for obj in streams + [data['format']]:
            if set(obj.get('tags', {})) - {
                'major_brand','minor_version','compatible_brands','encoder','language','vendor_id','handler_name'
            }:
                flag(label, 'review embedded video metadata')


def indexes():
    for name, fields in [
        ('Guide/Papers.csv','pdf editable_source companion relevant_lean_files'),
        ('Guide/Sections.csv','pdf_target source'),
        ('Guide/Theorems.csv','source_file'),
        ('Guide/Imports.csv','file'),
        ('maps/systems.tsv','pdf text source_edition lean_file'),
        ('maps/text.tsv','pdf text'),
        ('maps/foundations.tsv','source lean_file'),
        ('maps/lean/declarations.tsv','path'),
    ]:
        with (ROOT/name).open() as f:
            for row in csv.DictReader(f, delimiter='\t' if name.endswith('tsv') else ','):
                for key in fields.split():
                    for value in row[key].split():
                        value = value.partition('#')[0]
                        if value and value != '-':
                            local(ROOT / 'README.md', value)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--pdf',action='store_true',help="Inspect PDFs with PyMuPDF and film metadata with ffprobe")
    ap.add_argument('--manifest',action='store_true',help="Regenerate SHA256SUMS after passing checks")
    args = ap.parse_args()
    digests = {}
    for path in files():
        label = path.relative_to(ROOT).as_posix()
        if label == 'SHA256SUMS':
            continue
        if path.is_symlink() or not path.is_file():
            flag(label, 'non-regular file')
            continue
        if path.name.startswith('.env') or path.suffix in {'.pem','.key','.log','.olean','.pyc'}:
            flag(label, 'unexpected local file')
        digests[label]=hashlib.sha256(path.read_bytes()).hexdigest()
        count['files'] += 1
        if path.suffix == '.pdf':
            if args.pdf:
                check_pdf(path, label)
        elif path.suffix == '.png':
            check_image(path, label)
        elif path.suffix == '.mp4':
            check_movie(path, label, args.pdf)
        elif path.suffix == '.zip':
            check_archive(path, label)
        else:
            text = path.read_text()
            scan(label,text)
            if path.suffix == '.md' or label == 'llms.txt':
                markdown(path,text)
    for name in digests:
        if name.endswith('/SHA256SUMS'):
            folder = Path(name).parent
            checked = set()
            for row in (ROOT/name).read_text().splitlines():
                digest, sep, item = row.partition('  ')
                key = (folder/item).as_posix()
                if (not sep or key in checked or '..' in Path(item).parts or
                        not key.startswith(folder.as_posix()+'/') or digest != digests.get(key)):
                    flag(name,'invalid, duplicate or stale member '+item)
                checked.add(key)
    indexes()
    target=ROOT/'SHA256SUMS'
    wanted=''.join(f'{digest}  {name}\n' for name,digest in sorted(digests.items()))
    if args.manifest and not issues:
        target.write_text(wanted)
    elif not target.exists() or wanted != target.read_text():
        flag('SHA256SUMS','distribution inventory differs')
    print(count)
    if issues:
        print(*sorted(set(issues)), sep='\n', file=sys.stderr)
        return 1
    return 0

if __name__ == '__main__':
    sys.exit(main())
