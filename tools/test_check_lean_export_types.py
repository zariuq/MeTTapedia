import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


CHECKER = Path(__file__).resolve().with_name("check_lean_export_types.lean")
MODULE = "Fixture.PrivateData"
PRIVATE_DATA = """private def Payload : Type := Nat

private structure Row where
  field : Payload

private inductive Choice where
  | absent
  | recorded (row : Row)

def observe (choice : Choice) : Nat :=
  match choice with
  | .absent => 0
  | .recorded _ => 1

def projection (row : Row) : Payload := row.field
"""

MATCHING_PROOF = """theorem unchanged (value : List Nat) : value = value := by
  match value with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl
"""

REFLEXIVE_PROOF = "theorem unchanged (value : List Nat) : value = value := rfl\n"


class ExportTypesTest(unittest.TestCase):
    def test_batch_checks_each_export_in_its_own_module(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        right = "def otherToken : Nat := 7\n"
        left = "import Fixture.Right\ndef stableToken : Nat := 1\n"
        with TemporaryDirectory(prefix="lean-export-types-") as temporary:
            directory = Path(temporary)

            def build(label, sources):
                root = directory / label
                (root / "Fixture").mkdir(parents=True)
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}
                for name, source in zip(("Right", "Left"), sources, strict=True):
                    module = root / "Fixture" / f"{name}.lean"
                    module.write_text(source)
                    subprocess.run([lean, "--root", root, module, "-o", module.with_suffix(".olean")],
                                   env=env, check=True, capture_output=True)
                return env

            build("baseline", (right, left))
            entries = [
                {"module": f"Fixture.{name}", "baseline": str(directory / "baseline/Fixture" / f"{name}.olean")}
                for name in ("Left", "Right")
            ]
            plan = directory / "batch.json"
            plan.write_text(json.dumps(entries))
            mixed_plan = directory / "mixed-batch.json"
            mixed_plan.write_text(json.dumps([{**entries[0], "sameImports": True}, entries[1]]))
            cases = {
                "retained": ((right, left), None),
                "wrong-body": ((right, left.replace(":= 1", ":= 2")), "Changed definition stableToken"),
                "moved": ((right + "def stableToken : Nat := 1\n", "import Fixture.Right\n"),
                          "stableToken needs a separate visibility check"),
                "hidden-move": ((right + "def stableToken : Nat := 1\n", ""),
                                "changed module header"),
                "removed-import": ((right, "def stableToken : Nat := 1\n"), "changed module header"),
            }
            for label, (sources, reason) in cases.items():
                with self.subTest(label=label):
                    env = build(label, sources)
                    result = subprocess.run([lean, "--run", CHECKER, "--batch", plan],
                                            env=env, text=True, capture_output=True)
                    self.assertEqual(result.returncode, int(reason is not None), result.stdout + result.stderr)
                    if reason is None:
                        self.assertEqual(result.stdout.count("existing definition bodies agree"), 2)
                    else:
                        self.assertIn(reason, result.stderr)
                    imports = directory / "imports.json"
                    imports.write_text(json.dumps({
                        f"Fixture.{name}": [[str(directory / label / "Fixture" / f"{name}.olean")], []]
                        for name in ("Left", "Right")
                    }))
                    mapped = subprocess.run(
                        [lean, "--run", CHECKER, "--import-map", imports, "--batch", plan],
                        env={**env, "LEAN_PATH": ""}, text=True, capture_output=True,
                    )
                    self.assertEqual(mapped.returncode, result.returncode, mapped.stdout + mapped.stderr)
                    self.assertEqual(mapped.stdout, result.stdout)
                    if reason:
                        self.assertIn(reason, mapped.stderr)
                    if label == "moved":
                        local = subprocess.run(
                            [lean, "--run", CHECKER, "--import-map", imports, "Fixture.Left",
                             entries[0]["baseline"], "--exact-private", "--local-exports"],
                            env={**env, "LEAN_PATH": ""}, text=True, capture_output=True,
                        )
                        self.assertEqual(local.returncode, 1, local.stdout + local.stderr)
                        self.assertIn("Missing local export stableToken", local.stderr)
                    if label in ("moved", "hidden-move"):
                        isolated = subprocess.run(
                            [lean, "--run", CHECKER, "--import-map", imports, "--batch", plan,
                             "--binders", "--isolate"],
                            env={**env, "LEAN_PATH": ""}, text=True, capture_output=True,
                        )
                        self.assertIn("Fixture.Right: 1 existing definition bodies agree", isolated.stdout)
                        self.assertEqual(isolated.returncode, int(label == "hidden-move"),
                                         isolated.stdout + isolated.stderr)
                        if label == "moved":
                            self.assertIn("Fixture.Left: 1 existing definition bodies agree", isolated.stdout)
                        else:
                            self.assertIn("Missing export stableToken", isolated.stderr)
                    if label in ("retained", "wrong-body"):
                        mixed = subprocess.run(
                            [lean, "--run", CHECKER, "--import-map", imports, "--batch", mixed_plan],
                            env={**env, "LEAN_PATH": ""}, text=True, capture_output=True,
                        )
                        self.assertEqual(mixed.returncode, mapped.returncode, mixed.stdout + mixed.stderr)
                        if reason:
                            self.assertIn(reason, mixed.stderr)
                            self.assertNotIn("identical reachable declarations", mixed.stdout)
                        else:
                            self.assertIn("Fixture.Left: identical reachable declarations", mixed.stdout)
                            self.assertNotIn("Fixture.Right: identical reachable declarations", mixed.stdout)
                            self.assertEqual(
                                [line for line in mixed.stdout.splitlines() if "under shared imports" not in line],
                                mapped.stdout.splitlines(),
                            )

    def compare(self, original, candidate, *flags):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-export-types-") as temporary:
            directory = Path(temporary)

            def compile_source(name, source):
                root = directory / name
                file = root / "Fixture/PrivateData.lean"
                file.parent.mkdir(parents=True)
                file.write_text(source)
                olean = file.with_suffix(".olean")
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}
                compiled = subprocess.run(
                    [lean, "--root", root, file, "-o", olean], cwd=root, env=env,
                    capture_output=True, text=True,
                )
                self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
                return olean, env

            baseline, _ = compile_source("original", original)
            _, env = compile_source("candidate", candidate)
            return subprocess.run(
                [lean, "--run", CHECKER, MODULE, baseline, "--values", "--exact-private", *flags],
                cwd=directory, env=env, capture_output=True, text=True,
            )

    def test_private_datatype_and_local_dependencies(self):
        same = self.compare(PRIVATE_DATA, PRIVATE_DATA + "\ndef another : Nat := 3\n")
        self.assertEqual(same.returncode, 0, same.stdout + same.stderr)
        self.assertIn("existing definition bodies agree", same.stdout)

        changed_order = PRIVATE_DATA.replace("  | absent\n  | recorded (row : Row)",
                                             "  | recorded (row : Row)\n  | absent")
        order = self.compare(PRIVATE_DATA, changed_order)
        self.assertEqual(order.returncode, 1, order.stdout + order.stderr)
        self.assertIn("Changed local dependency", order.stderr)
        self.assertIn("Choice", order.stderr)

        changed_field = PRIVATE_DATA.replace("Payload : Type := Nat", "Payload : Type := Bool")
        field = self.compare(PRIVATE_DATA, changed_field)
        self.assertEqual(field.returncode, 1, field.stdout + field.stderr)
        self.assertIn("Changed local dependency", field.stderr)
        self.assertIn("Payload", field.stderr)

    def test_local_exports_resolve_equations_from_their_own_definition(self):
        cases = """def toggleFlag : Bool → Bool
  | false => true
  | true => false
"""
        baseline = cases + "theorem flipped : toggleFlag true = false := toggleFlag.eq_2\n"
        deferred = cases + "theorem flipped : toggleFlag true = false := rfl\n"
        kept = self.compare(baseline, deferred, "--local-exports", "--binders")
        self.assertEqual(kept.returncode, 0, kept.stdout + kept.stderr)
        self.assertIn("equation exports realized from local definitions", kept.stdout)

        unsplit = "set_option backward.eqns.nonrecursive false in\n" + deferred
        missing = self.compare(baseline, unsplit, "--local-exports", "--binders")
        self.assertEqual(missing.returncode, 1, missing.stdout + missing.stderr)
        self.assertIn("Missing export toggleFlag.eq_2", missing.stderr)

    def test_inherited_equation_retains_its_defining_module(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        producer = "def updateCount (value : Nat) : Nat := value + 1\n"
        wrapper = (
            "import Fixture.Primary\nimport Fixture.Secondary\n"
            "theorem observed : updateCount 0 = 1 := "
        )
        with TemporaryDirectory(prefix="lean-equation-origin-") as temporary:
            directory = Path(temporary)

            def build(label, primary, secondary, proof):
                root = directory / label
                (root / "Fixture").mkdir(parents=True)
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}
                sources = {"Primary": primary, "Secondary": secondary, "Reader": wrapper + proof + "\n"}
                files = {}
                for name, text in sources.items():
                    source = root / "Fixture" / f"{name}.lean"
                    source.write_text(text)
                    file = source.with_suffix(".olean")
                    subprocess.run([lean, "--root", root, source, "-o", file], env=env,
                                   check=True, capture_output=True)
                    files[f"Fixture.{name}"] = [[str(file)], []]
                mapping = root / "imports.json"
                mapping.write_text(json.dumps(files))
                return files["Fixture.Reader"][0][0], mapping

            stub = "def stableMarker : Nat := 7\n"
            baseline, old_map = build("baseline", producer, stub, "updateCount.eq_1 0")
            env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": ""}
            cases = {
                "retained": (producer, stub, None),
                "moved": ("", stub + producer, "Changed defining module of equation updateCount.eq_1"),
            }
            for label, (primary, secondary, failure) in cases.items():
                with self.subTest(label=label):
                    _, new_map = build(label, primary, secondary, "rfl")
                    args = [lean, "--run", CHECKER, "--import-map", new_map]
                    target = ["Fixture.Reader", baseline, "--exact-private", "--local-exports", "--binders"]
                    result = subprocess.run(
                        [*args, "--baseline-import-map", old_map, *target], env=env,
                        text=True, capture_output=True,
                    )
                    self.assertEqual(result.returncode, int(failure is not None), result.stdout + result.stderr)
                    if failure:
                        self.assertIn(failure, result.stderr)
                    else:
                        self.assertIn("equation exports checked through inherited definitions", result.stdout)
                        no_origin = subprocess.run([*args, *target], env=env, text=True, capture_output=True)
                        self.assertEqual(no_origin.returncode, 1, no_origin.stdout + no_origin.stderr)
                        self.assertIn("Requires original imports to check inherited equation", no_origin.stderr)

    def test_compares_export_types_through_ordinary_definitions(self):
        context = "def extend (tail : List Nat) : List Nat := 7 :: tail\n"
        before = context + (
            "theorem checkHead (i : Fin ((extend []).length + 1)) : i = i := rfl\n"
        )
        after = context + "theorem checkHead (i : Fin 2) : i = i := rfl\n"
        same = self.compare(before, after)
        self.assertEqual(same.returncode, 0, same.stdout + same.stderr)

        different = self.compare(before, after.replace("Fin 2", "Fin 3"))
        self.assertEqual(different.returncode, 1, different.stdout + different.stderr)
        self.assertIn("Changed type of checkHead", different.stderr)

    def test_omits_only_matchers_isolated_inside_proofs(self):
        strict = self.compare(MATCHING_PROOF, REFLEXIVE_PROOF)
        self.assertEqual(strict.returncode, 1, strict.stdout + strict.stderr)
        self.assertIn("Missing export unchanged.match_", strict.stderr)

        interface = self.compare(MATCHING_PROOF, REFLEXIVE_PROOF, "--omit-proof-matchers")
        self.assertEqual(interface.returncode, 0, interface.stdout + interface.stderr)
        self.assertIn("isolated theorem matchers", interface.stdout)

        published = """theorem unchanged (value : List Nat) : value = value := by
  let weight := match value with
    | [] => 0
    | [n] => n
    | first :: second :: _ => first + second
  exact (fun _ : weight = weight => rfl) rfl

def read (value : List Nat) : Nat :=
  unchanged.match_1_1 (fun _ => Nat) value (fun _ => 0) (fun n => n) (fun a b _ => a + b)
"""
        replacement = REFLEXIVE_PROOF + """
def read : List Nat → Nat
  | [] => 0
  | [n] => n
  | a :: b :: _ => a + b
"""
        used = self.compare(published, replacement, "--omit-proof-matchers")
        self.assertEqual(used.returncode, 1, used.stdout + used.stderr)
        self.assertIn("Missing export unchanged.match_", used.stderr)


    def test_identical_imports_check_reachable_local_declarations(self):
        flags = ("--binders", "--same-import-artifacts")
        source = """private def increment : Nat := 1
def add (value : Nat) : Nat := value + increment
theorem preserved (value : Nat) : add value = add value := rfl
"""
        revised = source.replace(":= rfl", ":= Eq.symm (rfl : add value = add value)")
        same = self.compare(source, revised, *flags)
        self.assertEqual(same.returncode, 0, same.stdout + same.stderr)
        self.assertIn("identical reachable declarations", same.stdout)

        results = (
            (source.replace(":= 1", ":= 2"), "Changed definition add"),
            (source.replace("preserved (value : Nat) : add value = add value",
                            "preserved (other : Nat) : add other = add other"),
             "Changed argument interface of preserved"),
        )
        for changed, expected in results:
            result = self.compare(source, changed, *flags)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn(expected, result.stderr)
            self.assertNotIn("identical reachable declarations", result.stdout)

        extra_import = self.compare(source, "import Init.Data.Nat.Lemmas\n\n" + source, *flags)
        self.assertEqual(extra_import.returncode, 0, extra_import.stdout + extra_import.stderr)
        self.assertNotIn("identical reachable declarations", extra_import.stdout)


if __name__ == "__main__":
    unittest.main()
