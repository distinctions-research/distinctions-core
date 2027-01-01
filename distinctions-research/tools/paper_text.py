"""Generate indexed PDF readings or check them without Poppler."""
import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "maps/text.tsv"
HEADER = re.compile(r"^\[\[page ([1-9][0-9]*)\]\]\n", re.M)
LIGATURES = str.maketrans(dict(zip("ﬀﬁﬂﬃﬄﬅﬆ", ("ff","fi","fl","ffi","ffl","st","st"))))


def inventory():
    for base, dirs, names in os.walk(ROOT):
        dirs[:] = [s for s in dirs if not s.startswith(".") and s not in ("__pycache__", "build")]
        for name in names:
            if name.lower().endswith(".pdf"):
                yield Path(base) / name


def extract(pdf):
    raw = subprocess.check_output(["pdftotext", "-enc", "UTF-8", "-layout", str(pdf), "-"],
                                  timeout=120).decode("utf-8").split("\f")
    if raw and not raw[-1].strip():
        raw.pop()
    for i, body in enumerate(raw, 1):
        # Some embedded math fonts map delimiters to terminal control bytes.
        body = re.sub(r"[\x00-\x08\x0b-\x1f\x7f]", " ", body)
        lines = [line.rstrip() for line in body.translate(LIGATURES).splitlines()]
        content = re.sub(r"\n{3,}", "\n\n", "\n".join(lines).strip("\n"))
        yield f"[[page {i}]]\n{content}\n"


def pages(file):
    parts = HEADER.split(file.read_text(encoding="utf-8"))
    if parts[0] or len(parts) < 3:
        raise ValueError(f"Missing page header in {file}")
    for i, (number, body) in enumerate(zip(parts[1::2], parts[2::2]), 1):
        if int(number) != i:
            raise ValueError(f"Unexpected page {number} in {file}")
        yield body.strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate text and hashes using pdftotext")
    args = parser.parse_args()
    rows = ["pdf\ttext\tpages\twords\tpdf_sha256\ttext_sha256"]
    total = words = 0
    for pdf in sorted(inventory()):
        side = pdf.with_suffix(".txt")
        if args.write:
            if side.exists() and not HEADER.match(side.read_text(encoding="utf-8")):
                raise ValueError(f"Existing source at {side}")
            side.write_text("\n".join(extract(pdf)), encoding="utf-8")
        sheets = list(pages(side))
        n = sum(len(p.split()) for p in sheets)
        if not n or not all(sheets):
            raise ValueError(f"Review text extraction for {pdf}")
        rows.append("\t".join((pdf.relative_to(ROOT).as_posix(), side.relative_to(ROOT).as_posix(),
                               str(len(sheets)), str(n), digest(pdf), digest(side))))
        total += len(sheets)
        words += n
    manifest = "\n".join(rows) + "\n"
    if args.write:
        MAP.write_text(manifest, encoding="utf-8")
    elif manifest != MAP.read_text(encoding="utf-8"):
        raise SystemExit("PDF or text changed. Inspect the change and run tools/paper_text.py --write.")
    print(f"{len(rows)-1} PDF and text pairs, {total} pages, {words:,} whitespace-delimited tokens")


if __name__ == "__main__":
    main()
