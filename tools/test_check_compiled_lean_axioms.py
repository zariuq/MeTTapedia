import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


CHECKER = Path(__file__).resolve().with_name("check_compiled_lean_axioms.lean")
MODULE = "Fixture.Axioms"


class CompiledAxiomTest(unittest.TestCase):
    def check_module(self, body, *names):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-compiled-axioms-") as temporary:
            directory = Path(temporary)
            source = directory / "Fixture" / "Axioms.lean"
            source.parent.mkdir()
            source.write_text("module\n\nimport Lean\n\n" + body)
            artifact = source.with_suffix(".olean")
            env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": ""}
            build = subprocess.run([lean, "--root", directory, source, "-o", artifact],
                                   env=env, text=True, capture_output=True)
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
            parts = [artifact, artifact.with_suffix(".olean.server"),
                     artifact.with_suffix(".olean.private")]
            self.assertTrue(all(path.is_file() for path in parts))
            # The artifact map resolves opaque paths, as it does when a replay
            # pins each compilation product in a separate file descriptor.
            mapped = []
            for index, part in enumerate(parts):
                path = directory / f"part-{index}"
                path.symlink_to(part)
                mapped.append(str(path))
            imports = directory / "imports.json"
            imports.write_text(json.dumps({MODULE: [mapped, []]}))
            scope = ["--report-names", MODULE, *names] if names else [MODULE]
            return subprocess.run([lean, "--run", CHECKER, imports, *scope],
                                  env=env, text=True, capture_output=True)

    def test_checks_public_and_private_theorems(self):
        result = self.check_module("""public theorem publicProof : (True ∧ True) = True :=
  propext (Iff.intro (fun _ => True.intro) (fun h => ⟨h, h⟩))

private theorem privateProof : 1 + 1 = 2 := rfl
""")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Fixture.Axioms: 2 compiled theorems use only standard axioms", result.stdout)

    def test_refuses_axiom_in_unused_private_proof(self):
        result = self.check_module("""public theorem publicProof : 1 + 1 = 2 := rfl

private theorem uncheckedByKernel : 1 + 1 = 2 := by native_decide
""")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("uncheckedByKernel uses _private.Fixture.Axioms.", result.stderr)
        self.assertIn("native_decide", result.stderr)

    def test_exact_walk_preserves_dependencies_across_a_mutual_cycle(self):
        result = self.check_module("""@[expose] public noncomputable def chosen : Nat :=
  Classical.choice (show Nonempty Nat from ⟨0⟩)

public section
mutual
  inductive Witness : Nat → Prop where
    | seed : Witness chosen
    | recur {n} : Companion n → Witness n
  inductive Companion : Nat → Prop where
    | recur {n} : Witness n → Companion n
end

theorem pure : True := True.intro
""", "Companion", "pure")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        companion, pure = map(json.loads, result.stdout.splitlines())
        self.assertEqual(companion["name"], "Companion")
        paths = companion["kernel"]["paths"]
        self.assertTrue(any(p[0] == "Companion" and p[-1] == "Classical.choice"
                            and "Witness" in p for p in paths), paths)
        self.assertEqual(pure["kernel"]["paths"], [])

    def test_exact_walk_refuses_a_name_from_an_import(self):
        result = self.check_module("public theorem localProof : True := True.intro\n",
                                   "True.intro")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("True.intro is not defined by Fixture.Axioms", result.stderr)
