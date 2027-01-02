#!/usr/bin/env python3
"""Offline regression tests. Run python3 -B test_search.py beside search.py."""

import csv
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import search


class SearchTests(unittest.TestCase):
    def test_refresh_preserves_other_proof_blocks(self):
        lines = (search.ROOT / "proofs.tsv").read_text(encoding="utf-8").splitlines()
        for project in ("QuantumWalk", "Literature"):
            with self.subTest(project=project):
                rows = [line for line in lines if line.startswith(project + "\t")]
                self.assertEqual(search.replace_proof_rows(lines, project, rows), lines)
                start = lines.index(rows[0])
                stop = start + len(rows)
                self.assertLess(stop, len(lines))
                changed = search.replace_proof_rows(lines, project, rows[:-1])
                self.assertEqual(changed, lines[:stop-1] + lines[stop:])
                with self.assertRaises(ValueError):
                    search.replace_proof_rows(lines + [rows[0]], project, rows)
                with self.assertRaises(ValueError):
                    search.replace_proof_rows(lines, project, ["Other\twrong"])

    def test_papers(self):
        # The release may rename papers or put them in subject directories.
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            papers = root / "Papers" / "topic"
            papers.mkdir(parents=True)
            article = papers / "untitled.txt"
            article.write_text("Chapter 1\f\n\nA single vacancy on a ring builds a surface.\n",
                               encoding="utf-8")
            (papers / "other.md").write_text("# Collisions\n\nTwo collisions hide a bit.",
                                            encoding="utf-8")
            total, results = search.search(root, "How does one empty slot build a surface?", "paper")
            self.assertGreater(total, 0)
            self.assertEqual(results[0]["path"], article.relative_to(root).as_posix())
            self.assertEqual(results[0]["line"], 3)
            self.assertIn("vacancy", results[0]["snippet"])
            _, matches = search.search(root, "collisions", "paper")
            self.assertEqual(matches[0]["path"], "Papers/topic/other.md")

    def test_namespaces(self):
        with tempfile.TemporaryDirectory() as folder:
            module = Path(folder) / "small.lean"
            module.write_text(
                "namespace A\n/- /- hidden -/\ntheorem not_real : True := trivial\n-/\n"
                "section\nnamespace B\nprivate theorem z : True := trivial\n"
                "end B\nend\n@[simp] theorem z : True := trivial\nend A\n", encoding="utf-8")
            self.assertEqual([(n, i, flag) for n, _, i, flag, _ in search.declarations(module)],
                             [("A.B.z", 7, True), ("A.z", 10, False)])

    def test_index_coverage_and_lines(self):
        root = search.ROOT
        with (root / "Renewal/THEOREMS.tsv").open(encoding="utf-8", newline="") as f:
            expected = {(r["file"], r["declaration"]): r["dependencies"]
                        for r in csv.DictReader(f, delimiter="\t")}
        with (root / "Formation/Selection/SELECTED.tsv").open(encoding="utf-8", newline="") as f:
            expected.update({(r["file"], r["declaration"]): r["dependencies"]
                             for r in csv.DictReader(f, delimiter="\t")})
        with (root / "proofs.tsv").open(encoding="utf-8", newline="") as f:
            expected.update({(Path(r["file"]).name, r["declaration"]): r["dependencies"]
                             for r in csv.DictReader(f, delimiter="\t") if r["project"] in ("Literature", "QuantumWalk", "Spacetime")})
        actual = {}
        lines = {}
        for record in search.proofs(root):
            path = root / record["path"]
            if path not in lines:
                lines[path] = path.read_text(encoding="utf-8").split("\n")
            match = search.DECL.match(lines[path][record["line"]-1])
            self.assertIsNotNone(match, record)
            self.assertEqual(record["title"].split(".")[-1], match[2].split(".")[-1])
            if "dependencies" in record:
                key = (path.name, record["title"])
                self.assertNotIn(key, actual)
                actual[key] = record["dependencies"]
        self.assertEqual(actual, expected)

    def test_cli_from_another_directory(self):
        script = Path(search.__file__).resolve()
        for name, group, private in [
            ("Collision.Cones.speed", "Collision", False),
            ("ContactHistory.same_members", "Renewal", True),
            ("Vacancy.orbit", "Renewal", False),
            ("SelectedContacts.seven_excludes_duplicates", "Formation", False),
            ("ShuffleWalk.gerhardt_watrous", "QuantumWalk", False),
            ("ShuffleWalk.best_time", "QuantumWalk", False),
            ("LongCycles.thousand_cards", "Literature", False),
            ("Lexicode.jorgensen_4_15", "Literature", False),
            ("UniformService.at_every_table", "Renewal", False),
            ("WitnessBit.last_bit", "Renewal", False),
            ("ExchangeResponse.FixedProbe.fixed_S", "Spacetime", False),
            ("OrderTest.unitary_classification", "Spacetime", False),
            ("Payload.difference_iff", "Spacetime", False),
            ("Workers.one_blocked", "Spacetime", False),
            ("Feedback.compressed_loss", "Spacetime", False),
            ("Turns.cubic_cover", "Spacetime", False),
            ("Turns.cover_of_bell", "Spacetime", False),
            ("Turns.Q4.sharp", "Spacetime", False),
            ("Turns.damaged_balls", "Spacetime", False),
            ("Fork.fork_dark", "Spacetime", False),
            ("G36.MovingPair.savings_from_local_test", "Spacetime", False),
            ("Continuations.Menus.triangleForced", "Spacetime", False),
            ("G36.MovingPair.exchange_or_savings", "Spacetime", False),
            ("G36.Exchange.certificate", "Spacetime", False),
            ("OneClock.noDeflection", "Spacetime", False),
            ("ReturnHome35.relay", "Spacetime", False),
            ("G31.from_shells", "Spacetime", False),
            ("G35.Reserve.path_bound", "Spacetime", False),
            ("G35.Flow.matched", "Spacetime", False),
            ("Obligation.dichotomy", "Spacetime", False),
            ("Distinctions.C29.Gas.Amplitudes.capacity", "Spacetime", False),
            ("ReturnHome34.tile", "Spacetime", False),
            ("Traffic.lower", "Spacetime", False),
            ("Traffic.upper", "Spacetime", False),
            ("Traffic.phase", "Spacetime", False),
            ("RankReader.Counts.decoded", "Spacetime", False),
            ("RankReader.Counts.frame", "Spacetime", False),
            ("G23.Transport.exact_length", "Spacetime", False),
            ("G23.Transport.realize", "Spacetime", False),
            ("G24.first_read", "Spacetime", False),
            ("Distinctions.JunctionMoment.excess", "Spacetime", False),
            ("Distinctions.JunctionMoment.minimum_iff", "Spacetime", False),
            ("Distinctions.JunctionMoment.square_error", "Spacetime", False),
            ("Distinctions.MovingSign.no_translation", "Spacetime", False),
            ("Distinctions.MovingSign.no_finite_menu", "Spacetime", False),
            ("Distinctions.C19.timing", "Spacetime", False),
            ("Distinctions.C19.Shape.seven_customers", "Spacetime", False),
            ("Collective19.snapshot", "Spacetime", False),
            ("ReturnHome22.Overlap.terminal", "Spacetime", False),
            ("ClassCost.floor_price", "Spacetime", False),
            ("ClassCost.graph", "Spacetime", False),
            ("ClassCost.contact_price", "Spacetime", False),
            ("ClassCost.volume_price", "Spacetime", False),
            ("ClassCost.offset", "Spacetime", False),
            ("ForestProbe.star_ten", "Spacetime", False),
            ("Switches.separate", "Spacetime", False),
            ("Switches.triangle", "Spacetime", False),
            ("ProgramOverlap.partial_cost", "Spacetime", False),
            ("ProgramOverlap.direct", "Spacetime", False),
            ("ForestProbe.codes", "Spacetime", False),
            ("ForestProbe.cost", "Spacetime", False),
            ("Distinctions.Recursion.C12.program_cost", "Spacetime", False),
            ("Distinctions.Recursion.C12.return_gram", "Spacetime", False),
            ("Distinctions.AssemblyCost.pooled_archive", "Spacetime", False),
            ("Distinctions.AssemblyCost.reversible_reserve", "Spacetime", False),
            ("Distinctions.Crossover.near_shift", "Spacetime", False),
            ("Distinctions.OneReturn.Branch.longWave", "Spacetime", False),
            ("Distinctions.OffsetVolume.Cycle.cubic_price", "Spacetime", False),
            ("Distinctions.AccessVolume.weak_phase", "Spacetime", False),
            ("Distinctions.AccessVolume.reciprocal_contacts", "Spacetime", False),
            ("Distinctions.AccessVolume.inverse_mean_eq_iff", "Spacetime", False),
            ("Workers.Price.threshold_iff", "Spacetime", False),
            ("Workers.Price.both_iff", "Spacetime", False),
            ("ReturnHome.Birth.four_iff_rankTwo", "Spacetime", False),
            ("ReturnHome.Polarization.grid_law", "Spacetime", False),
            ("Workers.possible_iff", "Spacetime", False),
            ("PhaseProbe.Active.four", "Spacetime", False),
            ("TriangleGain.Square.slow_control", "Spacetime", False),
            ("Coherent.law_iff", "Spacetime", False),
            ("LogSeparation.first_escape", "Spacetime", False),
            ("LoopBit.Example.carried_bit", "Spacetime", False),
            ("TwoCuts.Equilibrium.line_distance", "Spacetime", False),
        ]:
            data = json.loads(subprocess.check_output(
                [sys.executable, "-B", str(script), name, "--limit", "1", "--kind", "proof", "--json"],
                cwd=script.parent / group, encoding="utf-8"))
            self.assertEqual(len(data["results"]), 1)
            hit = data["results"][0]
            self.assertEqual((hit["title"], hit["private"]), (name, private))
            self.assertTrue(hit["path"].startswith(group + "/"))

    def test_core_forwarding(self):
        script = Path(search.__file__).resolve()
        data = json.loads(subprocess.check_output(
            [sys.executable, "-B", str(script), "--core", "--limit", "1", "--json",
             "--kind", "paper", "self-organization"],
            cwd=script.parent / "Collision", encoding="utf-8"))
        self.assertEqual(len(data["results"]), 1)
        self.assertEqual(data["results"][0]["kind"], "paper")
        self.assertTrue((script.parent / "distinctions-research" / data["results"][0]["path"]).is_file())

    def test_questions(self):
        for question, note in [
            ("One vacancy builds a surface", "Vacancy.md"),
            ("Can a repair clock repeat?", "Shared.md"),
            ("A single speed for both fields", "Cone.md"),
            ("How much waiting limits availability?", "Waiting.md"),
        ]:
            _, hits = search.search(search.ROOT, question, "guide", 6)
            self.assertIn("Renewal/" + note, [row["path"] for row in hits], question)


if __name__ == "__main__":
    unittest.main()
