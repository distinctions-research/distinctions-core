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
                             for r in csv.DictReader(f, delimiter="\t") if r["project"] in ("Literature", "QuantumWalk")})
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
