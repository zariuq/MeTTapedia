"""Receipt-bound module application in a repository with concurrent edits."""

import difflib
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from apply_checked_lean_modules import apply_wave, displaced_proposals


class ApplyTests(unittest.TestCase):
    def test_displaced_proposals_follow_the_checked_dependencies(self):
        a = self.package / "A.lean"
        original = a.read_bytes()
        a.write_bytes(original + b"-- concurrent edit\n")
        self.assertEqual(set(displaced_proposals(self.package, self.rows)), {"A"})
        self.rows["B"]["proposed_providers"] = {"A": self.rows["A"]["candidate_sha256"]}
        # A caller's ledger can list the consumer before its provider.
        rows = {"B": self.rows["B"], "A": self.rows["A"]}
        refused = displaced_proposals(self.package, rows)
        self.assertEqual(refused["B"]["providers"], ["A"])
        self.assertEqual(a.read_bytes(), original + b"-- concurrent edit\n")
        a.write_bytes(original)
        self.assertEqual(displaced_proposals(self.package, rows), {})
        self.rows["A"]["lake_dep_hash"] = "missing-trace"
        self.assertEqual(displaced_proposals(self.package, rows)["A"]["reason"], "build inputs changed after preflight")
        (self.package / ".lake/build/lib/lean/A.trace").write_text(json.dumps({"outputs": {"o": ["other.olean"]}}))
        self.assertEqual(displaced_proposals(self.package, rows)["B"]["providers"], ["A"])
        self.assertEqual(displaced_proposals(self.package, {"B": rows["B"]})["B"]["providers"], ["A"])

    def test_related_package_changes_share_the_git_application(self):
        dependency = self.root / "library"
        dependency.mkdir()
        (self.package / "B.lean").rename(dependency / "B.lean")
        marker = ".lake/build/lib/lean/B.olean.hash"
        (dependency / marker).parent.mkdir(parents=True)
        (self.package / marker).rename(dependency / marker)
        patch = self.report / "B.diff"
        patch.write_bytes(patch.read_bytes().replace(b"pkg/B.lean", b"library/B.lean"))
        self.rows["B"]["patch_sha256"] = sha256(patch.read_bytes()).hexdigest()
        self.rows["A"]["proposed_providers"] = {"B": self.rows["B"]["candidate_sha256"]}
        self.save()
        external = self.root / "separate"
        subprocess.run(["git", "init", "-q", external], check=True)
        with self.assertRaisesRegex(ValueError, "another Git repository"):
            apply_wave(self.package, [self.report], ["A", "B"], True, package_roots={"B": external})
        self.assertFalse((self.package / "A.lean").read_text().startswith("module"))
        result = apply_wave(self.package, [self.report], ["B", "A"], True, package_roots={"B": dependency})
        self.assertEqual(result["status"], "applied")
        self.assertTrue((dependency / "B.lean").read_text().startswith("module"))

    def test_split_is_displaced_as_a_unit_with_its_readers(self):
        for name in ("A", "B"):
            self.rows[name]["install_together"] = ["A", "B"]
        self.save()
        with self.assertRaisesRegex(ValueError, "joint installation members B"):
            apply_wave(self.package, [self.report], ["A"], True)
        self.assertEqual(displaced_proposals(self.package, {"A": self.rows["A"]})["A"]["members"], ["B"])

        (self.package / "C.lean").write_bytes((self.package / "B.lean").read_bytes())
        (self.package / ".lake/build/lib/lean/C.olean.hash").write_text("current\n")
        self.rows["C"] = {key: value for key, value in self.rows["B"].items() if key != "install_together"}
        self.rows["C"]["module"] = "C"
        self.rows["C"]["proposed_providers"] = {"A": self.rows["A"]["candidate_sha256"]}
        self.assertEqual(displaced_proposals(self.package, self.rows), {})
        (self.package / ".lake/build/lib/lean/B.olean.hash").write_text("rebuilt\n")
        displaced = displaced_proposals(self.package, self.rows)
        self.assertEqual(displaced["A"]["members"], ["B"])
        self.assertEqual(displaced["C"]["providers"], ["A"])
        self.assertFalse((self.package / "A.lean").read_text().startswith("module"))

    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        subprocess.run(["git", "init", "-q", self.root], check=True)
        self.package = self.root / "pkg"
        self.package.mkdir()
        self.report = self.root / "report"
        self.report.mkdir()
        self.rows = {}
        for name in ("A", "B"):
            path = self.package / f"{name}.lean"
            source = f"theorem {name} : True := trivial\n"
            candidate = "module\npublic section\n" + source
            path.write_text(source)
            marker = self.package / f".lake/build/lib/lean/{name}.olean.hash"
            marker.parent.mkdir(parents=True, exist_ok=True)
            marker.write_text("current\n")
            patch = "".join(difflib.unified_diff(source.splitlines(True), candidate.splitlines(True),
                            f"a/pkg/{name}.lean", f"b/pkg/{name}.lean")).encode()
            (self.report / (name + ".diff")).write_bytes(patch)
            self.rows[name] = dict(module=name, status="api_checked", olean_lake_hash="current",
                                   source_sha256=sha256(source.encode()).hexdigest(),
                                   candidate_sha256=sha256(candidate.encode()).hexdigest(),
                                   patch_sha256=sha256(patch).hexdigest())
        subprocess.run(["git", "add", "--", "pkg/A.lean"], cwd=self.root, check=True)
        self.save()

    def save(self):
        (self.report / "results.jsonl").write_text("".join(json.dumps(r) + "\n" for r in self.rows.values()))

    def test_preview_and_apply_preserve_real_index(self):
        index = self.root / ".git/index"
        initial = index.read_bytes()
        self.assertEqual(apply_wave(self.package, [self.report], ["A", "B"])["status"], "validated")
        self.assertFalse((self.package / "A.lean").read_text().startswith("module"))
        with self.assertRaisesRegex(ValueError, "prerequisite proposal is not installed"):
            apply_wave(self.package, [self.report], ["A", "B"], True, require_applied=["A"])
        self.assertFalse((self.package / "B.lean").read_text().startswith("module"))
        apply_wave(self.package, [self.report], ["A"], True)
        (self.package / ".lake/build/lib/lean/A.olean.hash").write_text("rebuilt\n")
        combined = apply_wave(self.package, [self.report], ["A", "B"], True, require_applied=["A"])
        self.assertEqual(combined["pending_at_start"], 1)
        self.assertEqual(apply_wave(self.package, [self.report], ["A", "B"], True)["pending_at_start"], 0)
        self.assertEqual(index.read_bytes(), initial)
        for n in self.rows:
            self.assertEqual(sha256((self.package / (n + ".lean")).read_bytes()).hexdigest(),
                             self.rows[n]["candidate_sha256"])

    def test_new_provider_and_its_reader_apply_as_one_wave(self):
        source = b"module\npublic def answer := 42\n"
        patch = b"--- /dev/null\n+++ b/pkg/C.lean\n@@ -0,0 +1,2 @@\n+module\n+public def answer := 42\n"
        (self.report / "C.diff").write_bytes(patch)
        digest = sha256(source).hexdigest()
        self.rows["C"] = dict(module="C", status="new_module_checked", source_sha256=None,
                              olean_lake_hash=None, candidate_sha256=digest, patch_sha256=sha256(patch).hexdigest())
        self.rows["A"]["proposed_providers"] = {"C": digest}
        self.save()
        real_index = (self.root / ".git/index").read_bytes()
        with self.assertRaisesRegex(ValueError, "provider C"):
            apply_wave(self.package, [self.report], ["A"], True)
        added = self.package / "C.lean"
        added.write_text("-- concurrent work\n")
        with self.assertRaisesRegex(ValueError, "source changed"):
            apply_wave(self.package, [self.report], ["A", "C"], True)
        added.unlink()
        self.assertEqual(apply_wave(self.package, [self.report], ["A", "C"], True)["pending_at_start"], 2)
        self.assertEqual(added.read_bytes(), source)
        self.assertEqual(apply_wave(self.package, [self.report], ["A", "C"], True)["pending_at_start"], 0)
        self.assertEqual((self.root / ".git/index").read_bytes(), real_index)

    def test_changed_source_and_changed_artifact_refuse_whole_batch(self):
        a, b = self.package / "A.lean", self.package / "B.lean"
        original = a.read_bytes()
        marker = self.package / ".lake/build/lib/lean/B.olean.hash"
        marker.write_text("new\n")
        with self.assertRaisesRegex(ValueError, "baseline artifact changed"):
            apply_wave(self.package, [self.report], ["A", "B"], True)
        marker.write_text("current\n")
        b.write_text(b.read_text() + "-- work in progress\n")
        with self.assertRaisesRegex(ValueError, "source changed"):
            apply_wave(self.package, [self.report], ["A", "B"], True)
        self.assertEqual(a.read_bytes(), original)
        self.assertIn("work in progress", b.read_text())

    def test_unchecked_postimage_and_extra_path_refused(self):
        self.rows["A"]["candidate_sha256"] = "0" * 64
        self.save()
        with self.assertRaisesRegex(ValueError, "candidate_sha256"):
            apply_wave(self.package, [self.report], ["A"], True)
        p = self.report / "A.diff"
        p.write_bytes(p.read_bytes() + b'--- /dev/null\n+++ b/unrequested\n@@ -0,0 +1 @@\n+extra\n')
        self.rows["A"]["patch_sha256"] = sha256(p.read_bytes()).hexdigest()
        self.save()
        with self.assertRaisesRegex(ValueError, "file set"):
            apply_wave(self.package, [self.report], ["A"], True)
        self.assertFalse((self.root / "unrequested").exists())
        self.assertFalse((self.package / "A.lean").read_text().startswith("module"))

    def test_axiom_reductions_are_selected_explicitly(self):
        self.rows["A"].update(status="axioms_reduced", removed_axioms={"proof": ["Classical.choice"]})
        self.save()
        with self.assertRaisesRegex(ValueError, "no checked proposal"):
            apply_wave(self.package, [self.report], ["A"], True)
        receipt = apply_wave(self.package, [self.report], ["A"], True, allow_fewer_axioms=True)
        self.assertEqual(receipt["removed_axioms"], {"A": {"proof": ["Classical.choice"]}})

    def test_equal_output_from_changed_inputs_requires_rechecking(self):
        self.rows["B"]["lake_dep_hash"] = "previous-inputs"
        self.save()
        trace = self.package / ".lake/build/lib/lean/B.trace"
        data = {"outputs": {"o": ["current.olean"]}, "depHash": "changed-inputs"}
        trace.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "build inputs changed"):
            apply_wave(self.package, [self.report], ["A", "B"], True)
        self.assertFalse((self.package / "A.lean").read_text().startswith("module"))
        data["depHash"] = "previous-inputs"
        trace.write_text(json.dumps(data))
        self.assertEqual(apply_wave(self.package, [self.report], ["A", "B"], True)["status"], "applied")

    def test_selected_provider_must_match_the_consumer_receipt(self):
        self.rows["B"]["proposed_providers"] = {"A": self.rows["A"]["source_sha256"]}
        self.save()
        with self.assertRaisesRegex(ValueError, "provider A"):
            apply_wave(self.package, [self.report], ["A", "B"], True)
        self.assertFalse((self.package / "A.lean").read_text().startswith("module"))
        self.rows["B"]["proposed_providers"]["A"] = self.rows["A"]["candidate_sha256"]
        self.save()
        self.assertEqual(apply_wave(self.package, [self.report], ["A", "B"], True)["status"], "applied")


if __name__ == "__main__":
    unittest.main()
