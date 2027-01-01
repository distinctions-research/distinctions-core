"""Exact orbit and record checks, with optional Lean and matrix replays."""
import argparse
from itertools import combinations
import json
from math import comb
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RENEWAL = HERE.parents[1] / "Renewal"


def require(test, why):
    if not test:
        raise ValueError(why)


def tables(n):
    """Generate the orbit by individual transfers, independently of the formula."""
    owners = list(range(n))  # zero marks the vacancy
    recipients = list(range(n))
    vacancy = 0
    seen = set()
    for k in range(n * (n - 1)):
        s, r = divmod(k, n - 1)
        expected = tuple((i + s + (i + r >= n)) % n for i in range(1, n))
        word = tuple(recipients[1:])
        require(word == expected and vacancy == -k % n and word not in seen, (n, k))
        seen.add(word)
        yield word
        source = (vacancy - 1) % n
        mover = owners[source]
        recipients[mover] = vacancy
        owners[vacancy], owners[source] = mover, 0
        vacancy = source
    require(owners == list(range(n)) and vacancy == 0, f"Period failed for {n}")


def geometry():
    total = duplicates = roots = stars = 0
    maximum = [0, 0]
    for n in range(3, 45):
        period = n * (n - 1)
        for k, word in enumerate(tables(n)):
            total += 1
            black = [{i, (i + 1) % n} for i in range(n)]
            repeated = any(j in black[i] for i, j in enumerate(word, 1))
            for i, j in enumerate(word, 1):
                black[i].add(j)
            if k == period - 1:
                require(word == (0, *range(2, n)) and black[1] == {0, 1, 2}, (n, word))
                stars += 1
            if not repeated:
                continue
            duplicates += 1
            offsets = {(j - i) % n for i, row in enumerate(black) for j in row}
            require(offsets <= {n-1, 0, 1} or offsets <= {0, 1, 2}, (n, k, offsets))
            if n >= 4:
                signed = k if k < period // 2 else k - period
                require(-(n-1) <= signed < 2*(n-1), (n, k, signed))
            white = [set() for _ in range(n)]
            for i, row in enumerate(black):
                for j in row:
                    white[j].add(i)
            for color, (a, b) in enumerate(((black, white), (white, black))):
                for i, row in enumerate(a):
                    shell = {i} | {z for j in row for z in b[j]}
                    require(shell <= {(i+d) % n for d in range(-2, 3)}, (n, k, color, i))
                    maximum[color] = max(maximum[color], len(shell))
                    roots += 1
    require(maximum == [5, 5], maximum)
    print(f"N=3..44: {total} tables, {duplicates} with duplicates, {roots} two-hop balls, "
          f"maximum {maximum[0]} black and {maximum[1]} white, {stars} backward stars")


def records():
    """Pack (b XOR w, b XOR shift(w)) into 2n bits and enumerate each fiber."""
    inputs = fibers = 0
    for n in range(1, 11):
        mask = (1 << n) - 1
        full = (1 << (2*n)) - 1
        first = {}
        for occupied in combinations(range(2*n), n):
            word = sum(1 << i for i in occupied)
            b, w = word >> n, word & mask
            following = (w >> 1) | ((w & 1) << (n-1))
            key = ((b ^ w) << n) | (b ^ following)
            if key in first:
                require(word ^ first[key] == full, (n, word, key))
            else:
                first[key] = word
        # Distinct inputs are enumerated once. Each key has at most two possible
        # preimages by the complement check. Equality forces two for every key.
        require(2*len(first) == comb(2*n, n), (n, len(first)))
        inputs += comb(2*n, n)
        fibers += len(first)
    print(f"N=1..10: {inputs} half-filled inputs, {fibers} exact complement pairs")


def lean_audit():
    """Use the repository's kernel and dependency checkers in an empty directory."""
    binary = shutil.which(os.environ.get("LEAN", "lean"))
    require(binary, "Set LEAN to the Lean 4.19.0 executable")
    binary = str(Path(binary).absolute())
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        env = dict(os.environ, LEAN_PATH=folder, LEAN_NUM_THREADS="2")

        def lean(*args):
            p = subprocess.run([binary, *args], cwd=tmp, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(p.returncode == 0, p.stdout)
            return p.stdout.strip()

        require("version 4.19.0," in lean("--version"), "Expected Lean 4.19.0")
        for script in ("Replay.lean", "Footprint.lean"):
            shutil.copyfile(RENEWAL / script, tmp / script)
        module = "SelectedContacts"
        source = HERE / (module + ".lean")
        text = source.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|bv_decide|sorryAx|unsafe)\b",
                              text), "Unexpected proof shortcut")
        named = re.findall(r"^(private )?theorem\s+(\w+)", text, re.M)
        require(len(named) == 15 and sum(bool(p) for p, _ in named) == 3, named)
        shutil.copyfile(source, tmp / source.name)
        lean("-DwarningAsError=true", "-o", module + ".olean", source.name)
        rows = list(map(json.loads, lean("--run", "Footprint.lean", module).splitlines()))
        index = ["file\tdeclaration\tdependencies"]
        for access, short in sorted(named, key=lambda x: x[1]):
            name = module + "." + short
            found = [(actual, deps) for m, user, actual, deps in rows
                     if m == module and user == name]
            require(len(found) == 1, name)
            actual, deps = found[0]
            require(actual.startswith("_private.") == bool(access), actual)
            index.append(f"{source.name}\t{name}\t{', '.join(deps) or 'none'}")
        expected = (HERE / "SELECTED.tsv").read_text(encoding="utf-8").splitlines()
        require(index == expected, "SELECTED.tsv disagrees with the dependency audit")
        result = lean("--run", "Replay.lean", module)
        require(result == f"REPLAY {len(rows)} theorem declarations in 1 modules", result)
        print(f"Lean 4.19.0: {len(named)} named proofs including 3 private, "
              f"{len(rows)} kernel declarations replayed, SELECTED.tsv matched")
        orbit = RENEWAL / "R67Orbit.lean"
        if orbit.exists():
            shutil.copyfile(orbit, tmp / orbit.name)
            lean("-DwarningAsError=true", "-o", "R67Orbit.olean", orbit.name)
            (tmp / "Bridge.lean").write_text(
                "import R67Orbit\nimport SelectedContacts\n"
                "example : SelectedContacts.partner = R67.matchAt := rfl\n",
                encoding="utf-8")
            lean("-DwarningAsError=true", "Bridge.lean")
            print("SelectedContacts.partner = R67.matchAt by definitional equality")
        else:
            print("R67Orbit.lean absent, skipped definitional bridge")


def matrix():
    """Small-system check in the undressed basis, on the entire occupation space."""
    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[key] = "1"
    import numpy as np
    from scipy import sparse
    from scipy.sparse.linalg import expm_multiply

    for n in (3, 4):
        # The indices of black sites precede those of white sites in the Fock word.
        dim = 1 << (2*n)
        orbit = list(tables(n))
        length = len(orbit)
        blocks = []
        for word in orbit:
            edges = [(i, j) for i in range(n) for j in (i, (i+1) % n)]
            edges.extend(enumerate(word, 1))  # multiplicity matters
            row, col, data = [], [], []
            for i, j in edges:
                a, b = 1 << i, 1 << (j+n)
                between = b - 2*a
                for w in range(dim):
                    if w & b and not w & a:
                        v = w ^ a ^ b
                        factor = 1j * (-1)**((w & between).bit_count())
                        row.extend((v, w))
                        col.extend((w, v))
                        data.extend((factor, -factor))
            blocks.append(sparse.csr_matrix((data, (row, col)), shape=(dim, dim)))
        work = sparse.block_diag(blocks, format="csr")
        shift = np.roll(np.eye(length), 1, axis=0)
        walk = sparse.kron(shift + shift.T, sparse.eye(dim), format="csr")
        initial = np.zeros((length*dim, dim), dtype=complex)
        initial[:dim] = np.eye(dim)
        for h, kappa in ((0.25, 1.), (1., 1.), (1., 0.25)):
            t = 1 / (10 * max(h, kappa))
            hamiltonian = h*work + kappa*walk
            require((hamiltonian - hamiltonian.getH()).nnz == 0, "Hamiltonian is not Hermitian")
            block = expm_multiply((-1j*t)*hamiltonian, initial, traceA=0.)[-dim:]
            # The block includes every charge sector, including empty and full.
            minimum = np.linalg.svd(block, compute_uv=False)[-1]**2
            bound = (kappa*t/2)**2
            require(minimum >= bound, (n, h, kappa, minimum, bound))
            print(f"N={n}, h/κ={h/kappa:g}: minimum squared singular value "
                  f"{minimum:.9f} >= {bound:.9f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="run the Lean 4.19.0 audit")
    parser.add_argument("--matrix", action="store_true", help="run NumPy/SciPy block checks")
    args = parser.parse_args()
    geometry()
    records()
    if args.matrix:
        matrix()
    if args.lean:
        lean_audit()
