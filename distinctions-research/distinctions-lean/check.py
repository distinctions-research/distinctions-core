"""Check coverage, build the pinned library, audit dependencies and replay proofs."""
from pathlib import Path
import argparse
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^import[ \t]+(Distinctions(?:\.\w+)*)[ \t]*$", re.MULTILINE)
BANNED = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe)\b")


def check_sources(sync=False):
    root = ROOT / "Distinctions.lean"
    files = sorted((ROOT / "Distinctions").rglob("*.lean"))
    if not files:
        raise SystemExit("No project sources")
    sources = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in files}
    deps = {}
    for name, path in sources.items():
        text = path.read_text(encoding="utf-8")
        if match := BANNED.search(text):
            raise SystemExit(f"Review {match.group()} in {name} (also checks comments)")
        deps[name] = set(IMPORT.findall(text))
    old = root.read_text(encoding="utf-8")
    if any(line.strip() and not IMPORT.fullmatch(line) for line in old.splitlines()):
        raise SystemExit("Library root must contain only project imports and blank lines")
    leaves = sorted(set(sources).difference(*deps.values()))
    imports = leaves if sync else IMPORT.findall(old)
    seen, visiting = set(), set()

    def visit(name):
        if name in visiting:
            raise SystemExit(f"Import cycle through {name}")
        if name in seen:
            return
        if name not in deps:
            raise SystemExit(f"Missing local module {name}")
        visiting.add(name)
        for child in sorted(deps[name]):
            visit(child)
        visiting.remove(name)
        seen.add(name)

    for name in imports:
        visit(name)
    missing = sorted(set(sources) - seen)
    if missing:
        raise SystemExit(f"Unimported local modules {missing}")
    if sync:
        root.write_text("".join(f"import {name}\n" for name in imports), encoding="utf-8")
    print(f"Checked {len(seen)} source modules plus the library root", flush=True)
    return len(seen) + 1


def report(lake, args, pattern):
    result = subprocess.run([*lake, "env", "lean", *args], cwd=ROOT, text=True,
                            capture_output=True)
    print(result.stdout, end="", flush=True)
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="")
    match = re.fullmatch(pattern, result.stdout)
    if result.returncode or result.stderr or not match:
        raise SystemExit(f"Failed or unexpected output from {args[-1]}")
    return tuple(map(int, match.groups()))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--sync-root", action="store_true",
                        help="regenerate the import-only library root before checking")
    parser.add_argument("--sources-only", action="store_true",
                        help="check the source graph only, without proof verification")
    options, flags = parser.parse_known_args()
    modules = check_sources(options.sync_root)
    if options.sources_only:
        return
    # Optional Lake flags allow an offline package cache.
    lake = ["lake", *flags]
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    actual = subprocess.check_output([*lake, "env", "lean", "--version"], cwd=ROOT, text=True)
    if f"version {version}," not in actual:
        raise SystemExit(f"Expected Lean {version}, got {actual.strip()}")
    print(actual.strip(), flush=True)
    subprocess.run([*lake, "--wfail", "build"], cwd=ROOT, check=True)
    audited, = report(lake, ["Audit.lean"],
                      r"(?:Distinctions(?:\.\w+)* \d+\n)+PASS (\d+) theorem declarations including auxiliaries\n?")
    replayed, imported = report(lake, ["--run", "Replay.lean"],
                                r"REPLAY (\d+) theorem declarations in (\d+) modules including the root\n?")
    if not audited or (audited, modules) != (replayed, imported):
        raise SystemExit(f"Coverage mismatch {audited=} {replayed=} {modules=} {imported=}")


if __name__ == "__main__":
    main()
