"""Check regeneration and rejection of stale inputs using local Git objects."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import prepare


class PreparationTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.source = prepare.source_repository(
            (prepare.ROOT / "REVISION").read_text().strip(),
            prepare.ROOT.parent / "externals/lean4lean", False)
        for name in ("prepare.py", "lean-toolchain", "lakefile.toml", "REVISION"):
            shutil.copyfile(prepare.ROOT / name, self.root / name)
        shutil.copytree(prepare.ROOT / "Lean4Lean", self.root / "Lean4Lean")

    def run_prepare(self, *args, failure=None):
        result = subprocess.run([sys.executable, self.root / "prepare.py",
                                 "--repository", self.source, *args],
                                capture_output=True, text=True)
        if failure is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(failure, result.stderr)

    def test_pure_source_and_stale_header(self):
        src = self.root / "Lean4Lean/Theory/Inductive.lean"
        original = hashlib.sha256(src.read_bytes()).digest()
        self.run_prepare("--check", failure="refresh generated imports")
        self.run_prepare()
        generated = self.root / "upstream/Lean4Lean/Theory/Typing/Basic.lean"
        before = generated.read_bytes()
        stamp = generated.stat().st_mtime_ns
        self.run_prepare()
        self.assertEqual(stamp, generated.stat().st_mtime_ns)
        generated.write_text("-- stale\n")
        self.run_prepare("--check", failure="refresh generated imports")
        self.assertEqual(generated.read_text(), "-- stale\n")
        self.run_prepare()
        self.assertEqual(before, generated.read_bytes())
        self.assertEqual(original, hashlib.sha256(src.read_bytes()).digest())
        self.run_prepare("--check")

    def test_unknown_module_is_preserved(self):
        self.run_prepare()
        extra = self.root / "upstream/Lean4Lean/Unknown.lean"
        extra.write_text("module\n")
        self.run_prepare(failure="unexpected modules")
        self.assertEqual(extra.read_text(), "module\n")

    def test_pin_and_toolchain(self):
        pin = self.root / "REVISION"
        old = pin.read_bytes()
        pin.write_text("master\n")
        self.run_prepare(failure="expected a full upstream revision")
        pin.write_bytes(old)
        (self.root / "lean-toolchain").write_text("different\n")
        self.run_prepare(failure="toolchains differ")
        self.assertFalse((self.root / "upstream").exists())


if __name__ == "__main__":
    unittest.main()
