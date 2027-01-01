#!/usr/bin/env python3
"""First pass from the Distinctions 4.19/4.24 import layout to Lean modules.

Dry run by default. Use --write on a working copy. Refuse unfamiliar
layouts. The transformation does not guarantee proof compatibility.
"""
import argparse
import os
from pathlib import Path
import re

MOVED = {
    "Algebra.GeomSum": "Algebra.Ring.GeomSum",
    "Analysis.InnerProductSpace.Projection": "Analysis.InnerProductSpace.Projection.Basic",
    "Analysis.NormedSpace.HahnBanach.Extension": "Analysis.Normed.Module.HahnBanach",
    "Analysis.NormedSpace.OperatorNorm.Basic": "Analysis.Normed.Operator.Basic",
    "Analysis.SpecialFunctions.Integrals": "Analysis.SpecialFunctions.Integrals.Basic",
    "Data.Complex.Exponential": "Analysis.Complex.Exponential",
    "Data.Complex.ExponentialBounds": "Analysis.Complex.ExponentialBounds",
    "Data.Complex.Trigonometric": "Analysis.Complex.Trigonometric",
    "Data.Matrix.ConjTranspose": "LinearAlgebra.Matrix.ConjTranspose",
    "Data.Matrix.Kronecker": "LinearAlgebra.Matrix.Kronecker",
    "Data.Matrix.Notation": "LinearAlgebra.Matrix.Notation",
    "Data.Matrix.Rank": "LinearAlgebra.Matrix.Rank",
    "Data.Real.Irrational": "NumberTheory.Real.Irrational",
    "Data.Real.Sqrt": "Analysis.Real.Sqrt",
    "Data.Real.StarOrdered": "Algebra.Order.Star.Real",
    "GroupTheory.Abelianization": "GroupTheory.Abelianization.Defs",
    "LinearAlgebra.Matrix.Spectrum": "Analysis.Matrix.Spectrum",
}
IMPORT = re.compile(r"import ([A-Za-z_][A-Za-z_0-9.]*)[ \t]*")


def lean_files(root):
    for directory, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake"})
        for name in sorted(files):
            if name.endswith(".lean"):
                path = Path(directory) / name
                if path.is_symlink() or not path.is_file():
                    raise ValueError(f"Not a regular source: {path}")
                yield path


def transform(text):
    if re.match(r"module(?:\s|$)", text.lstrip()):
        return text
    newline = "\r\n" if "\r\n" in text else "\n"
    lines = text.splitlines(keepends=True)
    imports = []
    i = 0
    while i < len(lines):
        if not lines[i].strip():
            i += 1
            continue
        match = IMPORT.fullmatch(lines[i].rstrip("\r\n"))
        if not match:
            break
        mod = match[1]
        if mod.startswith("Mathlib."):
            old = mod[len("Mathlib."):]
            mod = "Mathlib." + MOVED.get(old, old)
        imports.append("public import " + mod)
        i += 1
    body = "".join(lines[i:])
    if not imports or re.search(r"^(?:public )?import\s", body, flags=re.M):
        raise ValueError("expected an initial block of plain import commands")
    header = ["module", "", *imports]
    if body:
        header.extend(["", "@[expose] public section", ""])
    return newline.join(header) + newline + body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--write", action="store_true", help="apply to this working copy")
    options = parser.parse_args()
    if not options.root.is_dir():
        parser.error("root must be an existing source directory")
    planned = {}
    scanned = 0
    for path in lean_files(options.root):
        if path.name == "lakefile.lean":
            continue
        scanned += 1
        before = path.read_bytes().decode()
        try:
            after = transform(before)
        except ValueError as e:
            parser.error(f"{path}: {e}")
        if after.count("\n") + int(not after.endswith("\n")) > 10000:
            parser.error(f"Split the source first: {path}")
        if before != after:
            planned[path] = after
    if options.write:
        for path, text in planned.items():
            path.write_bytes(text.encode())
    print(f"{scanned} sources, {len(planned)} {'updated' if options.write else 'would change'}")


if __name__ == "__main__":
    main()
