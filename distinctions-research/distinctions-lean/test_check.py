"""Regression tests for the verifier. Run with python3 -m unittest test_check."""
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check


class SourceChecks(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        patcher = patch.object(check, "ROOT", self.root)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.dir = self.root / "Distinctions"
        self.dir.mkdir()
        self.top = self.root / "Distinctions.lean"
        self.top.write_text("import Distinctions.B\n")
        (self.dir / "B.lean").write_text("import Distinctions.A\n")
        self.first = self.dir / "A.lean"
        self.first.write_text("theorem ok : True := True.intro\n")

    def verify(self, sync=False):
        with redirect_stdout(StringIO()):
            return check.check_sources(sync)

    def test_missing(self):
        self.first.unlink()
        with self.assertRaisesRegex(SystemExit, "Missing local module"):
            self.verify()

    def test_cycle(self):
        self.first.write_text("import Distinctions.B\n")
        with self.assertRaisesRegex(SystemExit, "Import cycle"):
            self.verify()

    def test_sync(self):
        (self.dir / "C.lean").write_text("import Distinctions.A\n")
        with self.assertRaisesRegex(SystemExit, "Unimported"):
            self.verify()
        self.assertEqual(self.verify(sync=True), 4)
        self.assertEqual(self.top.read_text(), "import Distinctions.B\nimport Distinctions.C\n")
        self.assertEqual(self.verify(), 4)

    def test_no_overwrite(self):
        text = "import Distinctions.B\n-- project notes\n"
        self.top.write_text(text)
        with self.assertRaisesRegex(SystemExit, "only project imports"):
            self.verify(sync=True)
        self.assertEqual(self.top.read_text(), text)

    def test_banned(self):
        for token in ["sorry", "admit", "sorryAx", "native_decide", "axiom", "unsafe"]:
            with self.subTest(token=token):
                self.first.write_text(f"theorem exampleA : True := by {token}\n")
                with self.assertRaisesRegex(SystemExit, "Review " + token):
                    self.verify()

    def test_report_rejects_false_success(self):
        with patch.object(check.subprocess, "run") as run:
            proc = run.return_value
            proc.returncode = 0
            proc.stdout = "PASS 1\n"
            proc.stderr = "PANIC\n"
            with redirect_stderr(StringIO()), redirect_stdout(StringIO()):
                with self.assertRaises(SystemExit):
                    check.report(["lake"], ["Audit.lean"], r"PASS (\d+)\n")
                proc.stderr = ""
                proc.stdout = "unexpected message\nPASS 1\n"
                with self.assertRaises(SystemExit):
                    check.report(["lake"], ["Audit.lean"], r"PASS (\d+)\n")
