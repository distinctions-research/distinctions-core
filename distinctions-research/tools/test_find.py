"""Regression tests for the offline finder. Run with python3 -B tools/test_find.py."""

import io
import json
import shutil
import subprocess
import sys
import unittest
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

if __package__:
    from . import find
else:
    import find


class Catalog(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items = find.catalog()

    def test_all_sources(self):
        sources = {}
        for name, r in self.items.items():
            self.assertEqual(r.id, name)
            path = find.ROOT / r.path
            self.assertTrue(path.is_file(), r.id)
            if r.line:
                if path not in sources:
                    sources[path] = path.read_text(encoding="utf-8").splitlines()
                lines = sources[path]
                self.assertTrue(1 <= r.line <= r.end_line <= len(lines), name)
                self.assertEqual(r.source, "\n".join(lines[r.line-1:r.end_line]), name)
            if r.kind == "proof":
                self.assertTrue(r.source.startswith(r.details["signature"] + " "), name)
                self.assertIn(":=", r.source[len(r.details["signature"]):], name)
        self.assertFalse(find.ALIASES.keys() - self.items.keys())

    def test_project_coverage(self):
        shared = {d["name"] for d in find.rows("maps/lean/declarations.tsv")}
        self.assertEqual(shared, {r.id for r in self.items.values() if r.project == find.SHARED})
        earlier = Counter(t["project"] for t in find.rows("Guide/Theorems.csv"))
        self.assertEqual(earlier, Counter(r.project for r in self.items.values()
                         if r.kind == "proof" and r.project != find.SHARED))
        self.assertIn("Planar/Lean:Distinctions.E", self.items)
        self.assertEqual(self.items["Lean:Distinctions.Batch.attainable_closed"].kind, "proof")
        example = self.items["Certified:Distinctions.FiveReaders.exact_price"]
        self.assertIn("where\n  functorial", example.source)
        self.assertNotIn("end Distinctions", example.source)
        self.assertNotIn("uses", example.details)

    def test_proof_footprints(self):
        remaining = {(r.project, r.title): r for r in self.items.values() if r.kind == "proof"}
        for row in find.rows("maps/lean/theorems.tsv"):
            item = remaining.pop((row["project"], row["name"]))
            self.assertEqual((item.path, item.line), (row["path"], int(row["line"])))
            self.assertEqual(row["statement"], " ".join(item.details["signature"].split()))
            used = item.record(full=True)["transitive_axioms"]
            self.assertEqual(",".join(used), row["axioms"])
            self.assertFalse(set(used) - {"propext", "Quot.sound", "Classical.choice"})
        self.assertFalse(remaining)
        proof = find.resolve(self.items, "RallyTwin.Choices.minimax")
        self.assertEqual(proof.details["module"], "Distinctions.Observer.RallyChoices")

    def test_exact_graph_both_directions(self):
        path = find.ROOT / "maps/lean/proofs.json"
        graph = json.loads(path.read_text(encoding="utf-8"))["theorems"]
        reverse = {name: {"direct": [], "via_helpers": []} for name in graph}
        for name, links in graph.items():
            self.assertEqual(self.items[name].details["uses"], links)
            for key, targets in links.items():
                for target in targets:
                    reverse[target][key].append(name)
        for name, links in reverse.items():
            self.assertEqual(self.items[name].details["used_by"], links, name)

    def test_written_statement(self):
        d = self.items["Distinctions.Observer.RawScore.pair_tests_insufficient"]
        self.assertIn("let δ : ℝ := 1 / 5", d.details["signature"])
        self.assertIn("¬ Contrast", d.details["signature"])
        self.assertNotIn(":= by", d.details["signature"])
        self.assertEqual(find.header("theorem t : P (n := 1) := h"), "theorem t : P (n := 1)")

    def test_catalog_links(self):
        paper = self.items["paper:12b"].details
        self.assertTrue(paper["checked_scope"] and paper["outside_scope"])
        self.assertTrue(any(d["page"] == 2 for d in paper["sections"]))
        self.assertIn("system:register", self.items["Distinctions.Memory.Registration.geometry"]
                      .details["catalog_entries"])
        r = self.items["result:last"].details
        self.assertEqual(r["status"], "paper")
        self.assertEqual(r["related_lean"], ["Lean:Distinctions.Operators.obstruction"])
        for item in self.items.values():
            for linked in item.details.get("related_lean", ()):
                self.assertIn(item.id, self.items[linked].details["catalog_entries"])
        self.assertTrue(any(r.kind == "open" and r.path == "maps/PROBLEMS.md"
                            for r in self.items.values()))

    def test_books_and_pdfs(self):
        books = {r.id for r in self.items.values() if r.kind == "book"}
        self.assertEqual(books, {"book:journey", "book:monograph"})
        chapters = {(d.details["book"], d.details["chapter"]) for d in self.items.values()
                    if d.kind == "section" and "book" in d.details}
        self.assertIn(("book:monograph", 15), chapters)
        self.assertEqual({n for key, n in chapters if key == "book:journey"}, set(range(15)))
        for title, n in (("Before there was an object", 0), ("Who chooses the questions?", 5),
                         ("Sixty accepted commands", 6), ("How sure do we want to be?", 14),
                         ("The fourth book", 14)):
            self.assertTrue(any(item.title == title and item.details.get("book") == "book:journey"
                                and item.details.get("chapter") == n for item in self.items.values()), title)
        self.assertEqual({p for p in find.files() if p.endswith(".pdf")},
                         {d.path for d in self.items.values() if d.kind in ("book", "paper")})

    def test_ranking(self):
        proofs = {k: v for k, v in self.items.items() if v.kind == "proof"}
        for query, first in (("memory geometry", "Memory.Registration.geometry"),
                             ("integer recoil bounded ends", "Observer.EncounterRecoil.balanced"),
                             ("correlated finite entropy balance", "Observer.EncounterEntropy.balance"),
                             ("finite controller Gibbs reservoir energy", "Observer.EncounterEntropy.finite_comparison"),
                             ("repeated contraction Gram loss", "Observer.EncounterDefect.trace_square"),
                             ("signed directional gains common decoder", "Observer.EncounterTurn.signed_sharp"),
                             ("five visits permanent readiness one sixteenth", "Observer.Encounter.sixteenth"),
                             ("conditional spectral rounding zero history floor", "Observer.Encounter.floor_of_zero"),
                             ("unequal independent arms trace disk", "Observer.Encounter.different_arms"),
                             ("six visits sixteen spins wrong order", "Observer.EncounterCycle.comparison"),
                             ("angular modes triplet minimum dimension", "Observer.EncounterAngular.least"),
                             ("reciprocal loans occupied lenders", "Observer.EncounterLoan.reciprocal"),
                             ("fresh distributed bisector compromise", "Observer.EncounterPartner.optimum"),
                             ("lifetime new core opposing job", "Observer.EncounterTraffic.sharp"),
                             ("hidden Bell pairings", "Observer.MatchingRate.entropy_iff_cover"),
                             ("coherent returns", "Observer.MarkedReturn.accounting"),
                             ("three Kraus operations", "Observer.NoiseWord.three_qubit"),
                             ("adaptive encoding schedule", "Observer.Scheduled.minimum"),
                             ("quantum encoding reduction", "Observer.LearnerBlocks.minimum"),
                             ("five old cores freshness", "Observer.Renewal.Sweep.every_cycle"),
                             ("moving shell deadlines three", "Observer.Renewal.Sweep.cycle"),
                             ("frozen snapshots late reader", "Observer.Renewal.Sweep.snapshot_gap"),
                             ("two copy access bound", "Observer.AccessVisit.criterion"),
                             ("borrowed packet exchange criterion", "Observer.Borrow.packet_criterion"),
                             ("exchange closure width three", "Observer.Borrow.Stock.minimum"),
                             ("pending strings stock capacity", "Observer.RenewalCut.coherent_iff"),
                             ("writer phase angle minimum", "Observer.WriterOmission.minimum_arc"),
                             ("missing middle operation omission", "Observer.WriterOmission.repeated"),
                             ("hidden port process fidelity", "Observer.Refill.optimum_fidelity"),
                             ("reported pair fixed port", "Observer.Refill.report_optimum"),
                             ("singlet distinct ranks preparation", "Observer.MotionRank.exact_support"),
                             ("parity grid path fair", "Observer.RenewalParity.fair_mixture"),
                             ("coherent first fault memory", "Observer.FirstRows.Supports.dimension"),
                             ("isolated missed reports", "Observer.Deadline.unknown"),
                             ("one bit recoding", "Observer.Deadline.separation"),
                             ("current flags only", "Observer.Deadline.three_fresh"),
                             ("adaptive probe cost", "Observer.ProbeScale.run_rate"),
                             ("occupied carrier Bell fidelity", "Observer.Transfer.optimum"),
                             ("partner change coherence", "Observer.PartnerChange.selector"),
                             ("single parent confidence curve", "Observer.FormationExchange.ResourcePair.optimum"),
                             ("memory switch cluster", "Observer.MemorySwitch.signal"),
                             ("persistence gradient", "Observer.PersistenceGradient.separation"),
                             ("learner Hamiltonian", "Observer.LearnerGate.Spectrum.realization"),
                             ("physical gate construction", "Observer.ServiceGate.sharing_gate"),
                             ("three tests", "Observer.ThreeRepair.service"),
                             ("two tests", "Observer.RepairLaw.service"),
                             ("bit_or_three", "Memory.Registration.bit_or_three")):
            hits = find.search(proofs, query)
            self.assertEqual(hits[0][0].id, "Distinctions." + first, query)
        exact = find.search(proofs, "2/27", literal=True)
        self.assertIn("2/27", exact[0][1])
        self.assertEqual(find.resolve(proofs, "ThreeRepair.service").id,
                         "Distinctions.Observer.ThreeRepair.service")
        with self.assertRaisesRegex(ValueError, "Ambiguous name"):
            find.resolve(proofs, "service")

    def test_exit_codes_and_pagination(self):
        def call(*argv):
            out, err = io.StringIO(), io.StringIO()
            with patch.object(find, "catalog", return_value=self.items), redirect_stdout(out), redirect_stderr(err):
                code = find.main(["--json", *argv])
            return code, out.getvalue(), err.getvalue()

        code, out, err = call("missingzz938")
        self.assertEqual((code, json.loads(out)["results"], err), (1, [], ""))
        code, out, err = call("--show", "missingzz938")
        self.assertEqual((code, out), (2, ""))
        self.assertIn("No entry", err)
        single = json.loads(call("--limit", "1", "--offset", "1")[1])
        pair = json.loads(call("--limit", "2")[1])
        self.assertEqual(pair["results"][1:], single["results"])
        self.assertEqual(single["total"], pair["total"])

    def test_filters_from_another_directory(self):
        args = [sys.executable, "-B", str(find.ROOT / "tools/find.py"), "repair",
                "--kind", "proof", "--project", "distinctions-lean", "--path",
                "distinctions-lean/Distinctions/Observer/ThreeRepair.lean", "--json"]
        p = subprocess.run(args, capture_output=True, text=True, cwd=find.ROOT.parent, check=True)
        data = json.loads(p.stdout)
        self.assertEqual((p.stderr, data["version"], data["operation"]), ("", 1, "search"))
        self.assertTrue(data["results"])
        for r in data["results"]:
            self.assertEqual((r["kind"], r["project"]), ("proof", "distinctions-lean"))
            self.assertTrue(r["path"].endswith("/ThreeRepair.lean"))

    def test_text_without_pdf_tool(self):
        p = "Systems/Autonomy.pdf"
        with patch.object(shutil, "which", return_value=None), patch.object(subprocess, "run", side_effect=AssertionError):
            first = next(find.pdf_pages([p]))
            self.assertEqual(first.page, 1)
            self.assertIn("1,594,295", first.source)
            self.assertEqual(first.record()["text_path"], "Systems/Autonomy.txt")

    def test_pdf_roundtrip(self):
        p = "Books/How_the_Question_Changed.pdf"
        first, *rest = find.pdf_pages([p])
        self.assertTrue(rest)
        self.assertEqual(first.page, 1)
        self.assertEqual(list(find.pdf_pages([p], first.id)), [first])


if __name__ == "__main__":
    unittest.main()
