"""Check claim identifiers, index locations, highlighted links and handoff provenance."""
import csv
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

def table(path):
    with path.open(encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def main():
    proofs = [r for r in table(ROOT/"proofs.tsv") if r["project"] == "Spacetime"]
    lookup = {r["declaration"]: r for r in proofs}
    names = set()
    for claim in table(HERE/"claims.tsv"):
        name = claim["declaration"]
        require(all(claim.values()) and name not in names, f"Incomplete or repeated claim {name}")
        names.add(name)
        for dep in [name, *claim["related_declarations"].split(",")]:
            require(dep in lookup and lookup[dep]["access"] == "public", f"Missing public theorem {dep}")
            require(sum(r["declaration"] == dep for r in proofs) == 1, f"Ambiguous reference {dep}")
        for k in ("file", "line"):
            require(lookup[name][k] == claim[k], f"Stale {k} for {name}")
    require(names and all(any(n.startswith(f"G{i}.") for n in names) for i in range(28,37)),
            "Missing gravity coverage in claims.tsv")
    locations = {(r["file"], r["line"]) for r in proofs}
    for guide in ("Recoil.md", "Encounters.md", "CubicCover.md", "Arrivals.md"):
        for f, line in re.findall(r"\]\((Spacetime/\w+\.lean)#L(\d+)\)", (HERE/guide).read_text()):
            src = "Spacetime/" + f
            if (src, line) not in locations:
                text = (ROOT/src).read_text().splitlines()[int(line)-1]
                require(text.startswith(("structure Rules ", "def Delivered ", "def A3 ",
                                         "def GridCover ", "def SharedLeg ", "def BellDelivery ", "def odd ")), f"Stale theorem link in {guide} to {src}:{line}")
    origins = list(table(HERE/"sources.tsv"))
    require(len({(x["archive"],x["member"]) for x in origins}) == len(origins), "Repeated input member")
    print(f'Checked {len(names)} claims and {len(origins)} source records')

if __name__ == "__main__":
    main()
