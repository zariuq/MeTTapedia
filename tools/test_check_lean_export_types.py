import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from lean_script_runner import script_command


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
    def test_scoped_sparse_reuse_preserves_cases_and_public_names(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory(prefix="lean-sparse-reuse-") as directory:
            root = Path(directory)
            original = """
inductive Cell where
  | symbol : Nat → Cell
  | text : Nat → Cell
  | number : Nat → Cell
  | boolean : Bool → Cell
  | row : List Cell → Cell
  | unknown : Cell

mutual
private def decode : Cell → Nat
  | .symbol n => n
  | .text n => n + 1
  | .row values => decodeList values
  | _ => 0
private def decodeList : List Cell → Nat
  | [] => 0
  | v :: vs => decode v + decodeList vs
end

mutual
private def observe : Cell → Nat
  | .symbol n => n + 2
  | .text n => n + 3
  | .row values => observeList values
  | _ => 9
private def observeList : List Cell → Nat
  | [] => 0
  | v :: vs => observe v + observeList vs
end

theorem first_branch (n : Nat) : decode (.symbol n) = n := by simp [decode]
theorem second_branch (n : Nat) : observe (.text n) = n + 3 := by simp [observe]
def readback (cell : Cell) : Nat := decode cell + observe cell
""".lstrip()
            seed = """
private def seed (cell : Cell) : Nat :=
  match cell with
  | .symbol n => n
  | .text n => n
  | .row _ => 0
  | _ => 0

""".lstrip()
            modular = "module\n@[expose] public section\n" + original.replace(
                "private def", "def").replace("mutual\ndef decode :", seed + "mutual\ndef decode :", 1)
            module = "Fixture.SparseCasePublication"

            def emit(label, text, is_module):
                obj = root / (label + ".olean")
                deck = root / (label + ".setup.json")
                deck.write_text(json.dumps(dict(name=module, isModule=is_module,
                    importArts={}, options={}, plugins=[], dynlibs=[])))
                subprocess.run([lean, "-j1", "--setup", deck, "-o", obj, "--stdin"],
                    input=text, text=True, capture_output=True, check=True)
                def parts(suffixes):
                    return [str(p) for suffix in suffixes if (p := obj.with_suffix(suffix)).exists()]
                mapping = root / (label + "-map.json")
                mapping.write_text(json.dumps({module: [parts((".olean", ".olean.server", ".olean.private")),
                                                         parts((".ir.sig", ".ir"))]}))
                return obj, mapping

            before, baseline = emit("before", original, False)
            cases = [
                ("positive", modular, True, "existing exported types agree"),
                ("changed-branch", modular.replace("n + 3", "n + 4"), False, "Changed local dependency"),
                ("hidden-export", modular.replace("def readback", "private def readback"),
                 False, "Missing local export readback"),
            ]
            flags = [module, before, "--values", "--binders", "--exact-private",
                     "--local-exports", "--exported-imports", "--all-findings",
                     *("--promote-private-value=" + name for name in
                       ("decode", "decodeList", "observe", "observeList"))]
            for label, candidate, accepted, diagnostic in cases:
                with self.subTest(candidate=label):
                    _, mapping = emit(label, candidate, True)
                    cmd = [lean, "-j1", "--run", CHECKER, "--import-map", mapping,
                           "--baseline-import-map", baseline, *flags]
                    if label == "positive":
                        stock = subprocess.run(cmd, text=True, capture_output=True)
                        self.assertNotEqual(stock.returncode, 0)
                        self.assertIn("Changed local dependency", stock.stdout + stock.stderr)
                    result = subprocess.run([*cmd, "--normalize-generated-sparse-cases"],
                                            text=True, capture_output=True)
                    log = result.stdout + result.stderr
                    self.assertEqual(result.returncode == 0, accepted, log)
                    self.assertIn(diagnostic, log)
                    if label != "hidden-export":
                        self.assertRegex(log, r"sparse normalization candidates [1-9]\d* baseline, [1-9]\d* candidate")

    def test_promoted_theorem_footprints_isolate_fallback_imports(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-theorem-footprints-") as temporary:
            root = Path(temporary)
            dependency = root / "FootprintDependency/Fact.lean"
            dependency.parent.mkdir()
            dependency.write_text("module\npublic theorem fact : 0 ≤ (17 : Nat) := Nat.zero_le _\n")
            env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}
            subprocess.run([lean, "--root", root, dependency, "-o", dependency.with_suffix(".olean")],
                           env=env, check=True, capture_output=True)

            def emit(label, proof, modular):
                obj = root / (label + ".olean")
                deck = root / (label + ".setup.json")
                deck.write_text(json.dumps(dict(name=MODULE, isModule=modular, importArts={},
                                                options={}, plugins=[], dynlibs=[])))
                header = ("module\npublic import FootprintDependency.Fact\n@[expose] public section\n"
                          if modular else "import FootprintDependency.Fact\nprivate ")
                source = header + f"theorem witness : 0 ≤ (17 : Nat) := {proof}\n"
                source += "def readout : {n : Nat // 0 ≤ n} := ⟨17, witness⟩\n"
                subprocess.run([lean, "--setup", deck, "-o", obj, "--stdin"], input=source,
                               env=env, check=True, capture_output=True, text=True)
                parts = [str(obj.with_suffix(part)) for part in (".olean", ".olean.server", ".olean.private")
                         if obj.with_suffix(part).is_file()]
                mapping = root / (label + ".json")
                # The dependency resolves through the ordinary search path, so
                # import resolution must not retain data from another process.
                mapping.write_text(json.dumps({MODULE: [parts, []]}))
                return obj, mapping

            original, before_map = emit("before", "fact", False)
            cases = [
                ("same", "fact", 0, "1 existing definition bodies agree"),
                ("more-axioms", "Classical.choice (show Nonempty (0 ≤ (17 : Nat)) from ⟨fact⟩)",
                 1, "Changed axiom footprint of theorem witness"),
            ]
            for label, proof, expected, message in cases:
                with self.subTest(candidate=label):
                    _, after_map = emit(label, proof, True)
                    options = ["--import-map", after_map, "--baseline-import-map", before_map,
                        MODULE, original, "--exact-private", "--local-exports", "--exported-imports",
                        "--values", "--binders", "--promote-private-theorem=witness"]
                    commands = [[lean, "--run", CHECKER]]
                    if label == "same":
                        runner = root / "runner"
                        runner.mkdir()
                        commands.append(script_command(lean, CHECKER, runner, cwd=root, env=env))
                    for command in commands:
                        result = subprocess.run([*command, *options], env=env, capture_output=True, text=True)
                        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
                        self.assertIn(message, result.stdout + result.stderr)

    def test_structural_migration_checks_binders_bodies_and_exposure(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-migration-surface-") as directory:
            root = Path(directory)

            def emit(label, text, is_module):
                artifact = root / (label + ".olean")
                setup = root / (label + ".setup.json")
                setup.write_text(json.dumps(dict(name="Fixture", isModule=is_module, importArts={},
                                                 options={}, plugins=[], dynlibs=[])))
                subprocess.run([lean, "--setup", setup, "-o", artifact, "--stdin"],
                               input=text, text=True, capture_output=True, check=True)
                return artifact

            old = "def checked (n : Nat) : Nat := n + 1\n"
            exposed = "module\n@[expose] public section\n"
            original = emit("legacy", old, False)
            command = [lean, "--run", CHECKER, "--migration-surface", original]
            tests = [
                ("same", exposed + old, True, "Checked migration surface"),
                ("changed", exposed + old.replace("n + 1", "n + 2"), False, "changed exposed computation"),
                ("opaque", "module\npublic section\n" + old, False, "changed exposed computation"),
                ("binder", exposed + old.replace("(n : Nat)", "(m : Nat)").replace("n + 1", "m + 1"),
                 False, "changed exposed computation"),
                ("private", exposed + "private " + old, False, "missing export"),
            ]
            for label, code, accepted, diagnostic in tests:
                with self.subTest(candidate=label):
                    candidate = emit(label, code, True)
                    result = subprocess.run([*command, candidate], text=True, capture_output=True)
                    self.assertEqual(result.returncode == 0, accepted, result.stdout + result.stderr)
                    self.assertIn(diagnostic, result.stdout + result.stderr)

    def test_reserved_congruence_requires_a_visible_unchanged_parent(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-congruence-exports-") as directory:
            root = Path(directory)

            def compile_module(label, code):
                folder = root / label
                folder.mkdir()
                path = folder / "Provider.lean"
                path.write_text(code)
                olean = path.with_suffix(".olean")
                subprocess.run([lean, "--root", folder, path, "-o", olean],
                               check=True, capture_output=True)
                return olean

            original = compile_module(
                "before", "def observed (n : Nat) : Nat := n\n"
                "theorem observation (a b : Nat) (eq : a = b) : observed a = observed b :=\n"
                "  observed.congr_simp a b eq\n"
            )
            header = "module\n@[expose] public section\n"
            candidates = {
                "public": header + "def observed (n : Nat) : Nat := n\n",
                "hidden": header + "private def observed (n : Nat) : Nat := n\n",
                "changed": header + "def observed (b : Bool) : Bool := b\n",
            }
            request = root / "imports.json"
            for label, code in candidates.items():
                with self.subTest(candidate=label):
                    target = compile_module(label, code)
                    parts = [str(path) for suffix in (".olean", ".olean.server", ".olean.private")
                             if (path := target.with_suffix(suffix)).is_file()]
                    request.write_text(json.dumps({"Provider": [parts, []]}))
                    result = subprocess.run(
                        [lean, "--run", CHECKER, "--import-map", request, "--observe-congruences",
                         "Provider", original, "observed.congr_simp"],
                        text=True, capture_output=True,
                    )
                    if label == "public":
                        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                        observation = json.loads(result.stdout)
                        self.assertEqual(observation["name"], "observed.congr_simp")
                        self.assertEqual(observation["visibility"], "public")
                        self.assertEqual(observation["axioms"], [])
                    else:
                        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                        diagnostic = ("Unavailable public congruence" if label == "hidden"
                                      else "Changed type of observed.congr_simp")
                        self.assertIn(diagnostic, result.stderr)

    def test_exported_imports_accept_public_facets_without_ignoring_changed_values(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-export-facets-") as temporary:
            root = Path(temporary)
            (root / "Fixture").mkdir()
            env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}

            def compile_module(name, code):
                path = root / "Fixture" / f"{name}.lean"
                path.write_text(code)
                olean = path.with_suffix(".olean")
                subprocess.run([lean, "--root", root, path, "-o", olean],
                               env=env, check=True, capture_output=True)
                return olean

            provider = compile_module(
                "Provider", "module\n@[expose] public section\ndef offset (n : Nat) := n + 1\n"
                "private def internalValue : Nat := 7\n"
            )
            header = "module\npublic import Fixture.Provider\n@[expose] public section\n"
            source = header + "def sample : Nat := offset 2\n"
            target = compile_module("Reader", source)
            baseline = root / "Original.olean"
            for suffix in (".olean", ".olean.server", ".olean.private"):
                artifact = target.with_suffix(suffix)
                if artifact.is_file():
                    baseline.with_suffix(suffix).write_bytes(artifact.read_bytes())
            request = root / "imports.json"

            def detach_parts(olean, label):
                parts = []
                for facet, suffix in (("public", ".olean"), ("server", ".olean.server"),
                                      ("private", ".olean.private")):
                    artifact = olean.with_suffix(suffix)
                    if artifact.is_file():
                        alias = root / f"{label}-{facet}"
                        if not alias.is_symlink():
                            alias.symlink_to(artifact)
                        parts.append(str(alias))
                self.assertEqual(len(parts), 3)
                return parts

            def check(*flags, detached=False, missing_facet=False):
                target_parts = [str(path) for suffix in (".olean", ".olean.server", ".olean.private")
                                if (path := target.with_suffix(suffix)).is_file()]
                baseline_path, baseline_args = baseline, []
                if detached:
                    target_parts = detach_parts(target, "candidate")
                    baseline_parts = detach_parts(baseline, "baseline")
                    baseline_path = baseline_parts[0]
                    baseline_request = root / "baseline-imports.json"
                    baseline_request.write_text(json.dumps({
                        "Fixture.Provider": [[str(provider)], []],
                        "Fixture.Reader": [baseline_parts, []],
                    }))
                    baseline_args = ["--baseline-import-map", baseline_request]
                if missing_facet:
                    target_parts = target_parts[:-1]
                request.write_text(json.dumps({
                    "Fixture.Provider": [[str(provider)], []],
                    "Fixture.Reader": [target_parts, []],
                }))
                return subprocess.run(
                    [lean, "--run", CHECKER, "--import-map", request, *baseline_args,
                     "Fixture.Reader", baseline_path,
                     "--exact-private", "--values", "--local-exports", *flags],
                    env=env, text=True, capture_output=True,
                )

            missing_private = check()
            self.assertNotEqual(missing_private.returncode, 0)
            self.assertIn("missing data file for module Fixture.Provider", missing_private.stderr)
            unchanged = check("--exported-imports")
            self.assertEqual(unchanged.returncode, 0, unchanged.stdout + unchanged.stderr)
            self.assertIn("1 existing definition bodies agree", unchanged.stdout)
            detached = check("--exported-imports", detached=True)
            self.assertEqual(detached.returncode, 0, detached.stdout + detached.stderr)
            self.assertIn("1 existing definition bodies agree", detached.stdout)
            incomplete = check("--exported-imports", detached=True, missing_facet=True)
            self.assertNotEqual(incomplete.returncode, 0)
            self.assertIn("missing mapped split olean parts", incomplete.stderr)
            compile_module("Reader", source.replace("offset 2", "offset 3"))
            changed = check("--exported-imports")
            self.assertNotEqual(changed.returncode, 0)
            self.assertIn("Changed definition sample", changed.stderr)
            changed_detached = check("--exported-imports", detached=True)
            self.assertNotEqual(changed_detached.returncode, 0)
            self.assertIn("Changed definition sample", changed_detached.stderr)

    def test_explicit_universes_are_positional(self):
        source = ("theorem samples.{u,v} (α : Type u) (β : Type v) (a : α) (b : β) : "
                  "(a,b) = (a,b) := rfl\n")
        flags = ("--binders", "--values", "--exact-private")
        renamed = source.replace("{u,v}", "{x,y}").replace("Type u", "Type x").replace("Type v", "Type y")
        yes = self.compare(source, renamed, *flags)
        self.assertEqual(yes.returncode, 0, yes.stdout + yes.stderr)
        changed = source.replace("{u,v}", "{v,u}")
        swapped = self.compare(source, changed, *flags)
        self.assertNotEqual(swapped.returncode, 0)
        self.assertIn("Changed type of samples", swapped.stderr)
        compiled = self.compare(source, changed, *flags, compile_checker=True)
        self.assertEqual((compiled.returncode, compiled.stderr), (swapped.returncode, swapped.stderr))
        one = "theorem held.{u} (_a : Type u) : True := trivial\n"
        two = "theorem held.{u,v} (_a : Type u) : (let _hidden := Type v; True) := trivial\n"
        arity = self.compare(one, two, *flags)
        self.assertNotEqual(arity.returncode, 0)
        self.assertIn("Changed universe parameter count of held", arity.stderr)

    def test_module_exposure_rejects_falling_through_to_an_opened_name(self):
        source = """namespace Fixture.Scope
open Nat

private def pred (n : Nat) : Nat := n + 3
def answer : Nat := pred 2

end Fixture.Scope
"""
        header = "module\n@[expose] public section\n"
        flags = ("--values", "--binders", "--exact-private", "--local-exports", "--exported-imports")
        # Both modules elaborate. Exposing answer can change which pred the
        # elaborator selects when the local declaration is still private.
        bad = self.compare(source, header + source, *flags)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("Changed definition Fixture.Scope.answer", bad.stderr)
        fixed = source.replace("private def pred", "def scopedPred").replace(":= pred 2", ":= scopedPred 2")
        good = self.compare(source, header + fixed, *flags)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        self.assertIn("1 existing definition bodies agree", good.stdout)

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

    def compare(self, original, candidate, *flags, compile_checker=False):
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
            command = script_command(lean, CHECKER, directory if compile_checker else None, cwd=directory, env=env)
            return subprocess.run(
                [*command, MODULE, baseline, "--values", "--exact-private", *flags],
                cwd=directory, env=env, capture_output=True, text=True,
            )

    def test_all_findings_reports_each_failure_and_rejects_the_module(self):
        before = "def first : Nat := 1\ndef second : Nat := 2\n"
        after = "def first : Bool := true\ndef second : String := \"two\"\n"
        result = self.compare(before, after, "--all-findings")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        findings = [json.loads(line) for line in result.stdout.splitlines() if line.startswith("{")]
        self.assertEqual({row["declaration"] for row in findings}, {"first", "second"})
        self.assertTrue(all("Changed type" in row["diagnostic"] for row in findings))

        mixed = "def first : Nat := 1\ndef second : String := \"two\"\n"
        selected = self.compare(before, mixed, "--only=first", "--same-import-artifacts")
        self.assertEqual(selected.returncode, 0, selected.stdout + selected.stderr)
        self.assertIn("1 existing exported types agree", selected.stdout)
        missing = self.compare(before, mixed, "--only=absent")
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("no public baseline declaration named absent", missing.stderr)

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

    def test_private_provider_scope_checks_the_provider_before_the_inherited_equation(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix/"bin/lean"
        with TemporaryDirectory() as work:
            root = Path(work)
            def build(label, impl, reader):
                lib = root/label
                lib.mkdir()
                env = {**os.environ, "LEAN_PATH": str(lib), "LEAN_SYSROOT": str(prefix)}
                files = {}
                for n, src in {"Provider": impl, "Unused": "def marker := 7",
                               "Consumer": "import Provider\ntheorem observed : operation 0 = 1 := " + reader}.items():
                    f = lib/(n+".lean")
                    f.write_text(src+"\n")
                    obj = f.with_suffix(".olean")
                    subprocess.run([lean, "--root", lib, "-o", obj, f], env=env, check=True, capture_output=True)
                    files[n] = [[str(obj)], []]
                mapping = lib/"map.json"
                mapping.write_text(json.dumps(files))
                return mapping
            old = build("old", "private def internal (n : Nat) := n+1\ndef operation (n : Nat) := internal n",
                        "operation.eq_1 0")
            baseline = json.loads(old.read_bytes())["Consumer"][0][0]
            flags = ["Consumer", baseline, "--only=operation.eq_1", "--exact-private", "--values", "--binders",
                     "--local-exports"]
            env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
            for label, rhs in [("same", "n+1"), ("changed", "if n == 0 then 1 else n+2")]:
                new = build(label, f"def checkedImpl (n : Nat) := {rhs}\ndef operation (n : Nat) := checkedImpl n", "rfl")
                args = [lean, "--run", CHECKER, "--import-map", new, "--baseline-import-map", old, *flags]
                raw = subprocess.run(args, env=env, text=True, capture_output=True)
                self.assertNotEqual(raw.returncode, 0)
                result = subprocess.run([*args, "--private-scope=Provider"], env=env, text=True, capture_output=True)
                self.assertEqual(result.returncode, int(label == "changed"), result.stdout + result.stderr)
                if label == "changed":
                    self.assertIn("Changed definition operation", result.stderr)
                else:
                    self.assertIn("existing definition bodies agree", result.stdout)
                    other = subprocess.run([*args, "--private-scope=Unused"], env=env, text=True, capture_output=True)
                    self.assertNotEqual(other.returncode, 0)
                    self.assertIn("outside the import closure", other.stderr)

    def test_relocated_exports_require_an_ordinary_reexport_and_preserve_values(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        owner, leaf = "Fixture.Owner", "Fixture.Leaf"
        with TemporaryDirectory(prefix="lean-relocated-public-") as temporary:
            root = Path(temporary)

            def emit(label, module, source, imports):
                setup = root / (label + ".setup.json")
                setup.write_text(json.dumps(dict(name=module, isModule=True, importArts=imports,
                                                 options={}, plugins=[], dynlibs=[])))
                obj = root / (label + ".olean")
                built = subprocess.run([lean, "-j1", "--setup", setup, "-o", obj, "--stdin"],
                                       input=source, text=True, capture_output=True)
                self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
                def parts(suffixes):
                    return [str(p) for suffix in suffixes if (p := obj.with_suffix(suffix)).exists()]
                return obj, [parts((".olean", ".olean.server", ".olean.private")), parts((".ir.sig", ".ir"))]

            header = "module\n@[expose] public section\n"
            old, old_parts = emit("before", owner, header + "def weight : Nat := 7\n", {})
            baseline = root / "baseline.json"
            baseline.write_text(json.dumps({owner: old_parts}))
            flags = ["--binders", "--values", "--exact-private", "--local-exports", "--exported-imports",
                     "--relocated-private-scope=" + leaf, "--relocated-export-owner=" + leaf]
            for label, relation, value, should_pass, message in [
                    ("ordinary", "public import", 7, True, "1 existing definition bodies agree"),
                    ("private", "import", 7, False, "is not directly re-exported"),
                    ("changed", "public import", 8, False, "Changed definition weight")]:
                with self.subTest(candidate=label):
                    _, leaf_parts = emit(label + "-leaf", leaf, header + f"def weight : Nat := {value}\n", {})
                    _, owner_parts = emit(label, owner, f"module\n{relation} {leaf}\n", {leaf: leaf_parts})
                    current = root / (label + ".json")
                    current.write_text(json.dumps({owner: owner_parts, leaf: leaf_parts}))
                    result = subprocess.run([lean, "--run", CHECKER, "--import-map", current,
                                             "--baseline-import-map", baseline, owner, old, *flags],
                                            cwd=root, text=True, capture_output=True)
                    log = result.stdout + result.stderr
                    self.assertEqual(result.returncode == 0, should_pass, log)
                    self.assertIn(message, log)

    def test_relocated_private_scope_must_be_imported_by_the_candidate(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        packet = "structure Packet where\n  size : Nat\n"
        receipt = ("structure Receipt where\n  packet : Packet\n#check Receipt.mk.sizeOf_spec\n"
                   "private structure Retained where\n  packet : Packet\n"
                   "def retain (packet : Packet) : Retained := ⟨packet⟩\n")
        with TemporaryDirectory(prefix="lean-relocated-scope-") as temporary:
            directory = Path(temporary)

            def build(label, sources):
                root = directory / label
                (root / "Fixture").mkdir(parents=True)
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}
                for name, source in sources.items():
                    path = root / "Fixture" / f"{name}.lean"
                    path.write_text(source)
                    subprocess.run([lean, "--root", root, path, "-o", path.with_suffix(".olean")],
                                   env=env, check=True, capture_output=True)
                return root / "Fixture/PrivateData.olean", env

            original, _ = build("original", {"PrivateData": packet + receipt})
            _, env = build("candidate", {
                "Surface": "module\n\n@[expose] public section\n\n" + packet,
                "Unused": "def unused : Nat := 7\n",
                "PrivateData": "import Fixture.Surface\n\n" + receipt,
            })
            args = [lean, "--run", CHECKER, MODULE, original, "--exact-private", "--binders",
                    "--only=Receipt.mk.sizeOf_spec"]
            accepted = subprocess.run([*args, "--relocated-private-scope=Fixture.Surface"],
                                      env=env, capture_output=True, text=True)
            self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
            self.assertIn("1 existing exported types agree", accepted.stdout)

            retained = subprocess.run([lean, "--run", CHECKER, MODULE, original, "--exact-private",
                                       "--binders", "--values", "--only=retain",
                                       "--relocated-private-scope=Fixture.Surface"],
                                      env=env, capture_output=True, text=True)
            self.assertEqual(retained.returncode, 0, retained.stdout + retained.stderr)
            self.assertIn("1 existing definition bodies agree", retained.stdout)

            rejected = subprocess.run([*args, "--relocated-private-scope=Fixture.Unused"],
                                      env=env, capture_output=True, text=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("outside the candidate's import closure", rejected.stderr)

    def test_promoted_private_inductive_keeps_its_constructor_schema(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-promoted-type-") as temporary:
            directory = Path(temporary)

            def build(label, code):
                root = directory / label
                (root / "Fixture").mkdir(parents=True)
                source = root / "Fixture/PrivateData.lean"
                source.write_text(code)
                artifact = source.with_suffix(".olean")
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}
                subprocess.run([lean, "--root", root, "-o", artifact, source], env=env,
                               check=True, capture_output=True)
                return artifact, env

            packet = "structure Packet where\n  amount : Nat\n"
            read = "def read (n : Nat) : Nat := (Packet.mk n).amount\n"
            original, _ = build("original", "namespace Fixture\nprivate " + packet + read + "end Fixture\n")
            prefix_text = "module\n\n@[expose] public section\nnamespace Fixture\n"
            for label, constructor, definition in (
                    ("same", packet, read),
                    ("changed", packet + "  tag : Bool\n", read.replace("Packet.mk n", "Packet.mk n true")),
            ):
                with self.subTest(label=label):
                    _, env = build(label, prefix_text + constructor + definition + "end Fixture\n")
                    args = [lean, "--run", CHECKER, MODULE, original, "--values", "--binders",
                            "--exact-private", "--local-exports", "--exported-imports"]
                    unapproved = subprocess.run(args, env=env, text=True, capture_output=True)
                    self.assertNotEqual(unapproved.returncode, 0)
                    checked = subprocess.run([*args, "--promote-private-type=Fixture.Packet"],
                                             env=env, text=True, capture_output=True)
                    self.assertEqual(checked.returncode, int(label == "changed"), checked.stdout + checked.stderr)
                    if label == "same":
                        self.assertIn("1 existing definition bodies agree", checked.stdout)
                    else:
                        self.assertIn("Changed local dependency", checked.stderr)

    def test_relocated_dependencies_preserve_bodies_and_binder_labels(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        fixture = """macro "helperType" : term => `(((value : Nat) → Nat) → Nat)

def helper : helperType := fun f => f 1

private partial def calculate (n : Nat) : Nat :=
  if n = 0 then helper id else calculate (n - 1)

def observe (n : Nat) : Nat := calculate n
"""
        with TemporaryDirectory(prefix="lean-relocated-binders-") as work:
            root = Path(work)

            def build(label, sources):
                lib = root / label
                (lib / "Fixture").mkdir(parents=True)
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(lib)}
                for module, content in sources.items():
                    source = lib / "Fixture" / f"{module}.lean"
                    source.write_text(content)
                    subprocess.run([lean, "--root", lib, source, "-o", source.with_suffix(".olean")],
                                   env=env, check=True, capture_output=True)
                return lib / "Fixture/PrivateData.olean", env

            baseline, _ = build("original", {"PrivateData": fixture})
            candidate = "module\n@[expose] public section\n" + fixture.replace("private partial ", "partial ")
            flags = ("--relocated-private-scope=Fixture.Surface", "--promote-private-value=calculate")
            for label, surface in (
                    ("same", candidate),
                    ("authored", candidate.replace("def helper : helperType", "def helper : ((value : Nat) → Nat) → Nat"))):
                with self.subTest(candidate=label):
                    _, env = build(label, {"Surface": surface,
                                           "PrivateData": "module\npublic import Fixture.Surface\n"})
                    result = subprocess.run(
                        [lean, "--run", CHECKER, MODULE, baseline, "--values", "--binders", "--exact-private", *flags],
                        env=env, capture_output=True, text=True,
                    )
                    self.assertEqual(result.returncode, int(label != "same"), result.stdout + result.stderr)
                    if label != "same":
                        self.assertIn("Changed local dependency helper", result.stderr)

            source = ("private def addOne (n : Nat) : Nat := n + 1\n"
                      "private def seed : Nat := addOne 6\n"
                      "def observed : Nat := seed\n")
            baseline, _ = build("private-dependency-base", {"PrivateData": source})
            candidate = source.replace("private def seed", "def seed")
            flags = ("--relocated-private-scope=Fixture.Surface", "--promote-private-value=seed")
            for label, surface in (
                    ("private-dependency-unchanged", candidate),
                    ("private-dependency-changed", candidate.replace("n + 1", "n + 2"))):
                with self.subTest(candidate=label):
                    _, env = build(label, {"Surface": surface, "PrivateData": "import Fixture.Surface\n"})
                    result = subprocess.run(
                        [lean, "--run", CHECKER, MODULE, baseline, "--values", "--binders", "--exact-private", *flags],
                        env=env, capture_output=True, text=True,
                    )
                    self.assertEqual(result.returncode, int(label.endswith("-changed")), result.stdout + result.stderr)
                    if label.endswith("-changed"):
                        self.assertIn("addOne", result.stderr)

    def test_promoted_datatype_transports_the_generated_eliminator(self):
        body = """namespace Fixture
private inductive Host where
  | ready
  | missing

private def supports : Unit × Host → Bool
  | (_, .ready) => true
  | (_, .missing) => false

def available : Bool := supports ((), .ready)
end Fixture
"""
        candidate = "module\n@[expose] public section\n" + body.replace("private ", "")
        flags = ("--binders", "--local-exports", "--exported-imports",
                 "--promote-private-type=Fixture.Host", "--promote-private-value=Fixture.supports")
        same = self.compare(body, candidate, *flags)
        self.assertEqual(same.returncode, 0, same.stdout + same.stderr)
        changed = self.compare(body, candidate.replace("| (_, .ready) => true", "| (_, .ready) => false"),
                               *flags)
        self.assertEqual(changed.returncode, 1, changed.stdout + changed.stderr)
        self.assertIn("Changed local dependency", changed.stderr)

    def test_promoted_regular_value_keeps_its_body_and_hint_kind_across_module_modes(self):
        body = """namespace Fixture

private def sanitizeName (s : String) : String :=
  let s := if s.front?.map Char.isDigit |>.getD false then "f_" ++ s else s
  s.map fun c => if c.isAlphanum || c == '_' then c else '_'

def exportedName (s : String) : String := sanitizeName s

end Fixture
"""
        candidate = "module\n@[expose] public section\n" + body.replace("private def", "def")
        flags = ("--binders", "--local-exports", "--promote-private-value=Fixture.sanitizeName")
        for label, code in (
                ("same", candidate),
                ("changed body", candidate.replace("Char.isDigit", "Char.isAlpha")),
                ("changed hint kind", candidate.replace("def sanitizeName", "abbrev sanitizeName"))):
            with self.subTest(candidate=label):
                result = self.compare(body, code, *flags)
                self.assertEqual(result.returncode, int(label != "same"), result.stdout + result.stderr)
                if label != "same":
                    self.assertIn("Changed local dependency", result.stderr)

    def test_promoted_value_distinguishes_generated_proofs_from_data(self):
        before = """private theorem query._simp_1 (n : Nat) : n = n := rfl
private def query (n : Nat) : Decidable (n = n) := isTrue (query._simp_1 n)
private def query._simp_2 : Nat := 7

def answer (n : Nat) : Nat := if @decide (n = n) (query n) then query._simp_2 else 3
"""
        after = """module

@[expose] public section

def query (n : Nat) : Decidable (n = n) := isTrue rfl
def query._simp_2 : Nat := 7

def answer (n : Nat) : Nat := if @decide (n = n) (query n) then query._simp_2 else 3
"""
        flags = ("--binders", "--local-exports", "--exported-imports", "--promote-private-value=query")
        same = self.compare(before, after, *flags)
        self.assertEqual(same.returncode, 0, same.stdout + same.stderr)
        self.assertIn("1 existing definition bodies agree", same.stdout)
        different = self.compare(before, after.replace("_simp_2 : Nat := 7", "_simp_2 : Nat := 8"), *flags)
        self.assertNotEqual(different.returncode, 0)
        self.assertIn("query._simp_2", different.stderr)

    def test_promoted_value_preserves_the_contents_of_hoisted_proofs(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-promoted-proof-") as directory:
            root = Path(directory)
            packet = "structure Packet where\n  amount : Nat\n  positive : 0 < amount\n"
            read = "def read : Nat := sample.amount\n"

            def build(label, code, *, modular):
                folder = root / label
                module = folder / "Fixture/PrivateData.lean"
                module.parent.mkdir(parents=True)
                header = "module\n@[expose] public section\n" if modular else ""
                module.write_text(header + "namespace Fixture\n" + packet + code + read + "end Fixture\n")
                artifact = module.with_suffix(".olean")
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(folder)}
                subprocess.run([lean, "--root", folder, module, "-o", artifact], env=env, check=True,
                               capture_output=True)
                return artifact, env

            baseline, _ = build("original", "private def sample : Packet := ⟨7, Nat.zero_lt_succ 6⟩\n",
                                modular=False)
            cases = (
                ("same", 7, "Nat.zero_lt_succ 6"),
                ("changed_value", 8, "Nat.zero_lt_succ 7"),
                ("changed_proof", 7, "Nat.succ_pos 6"),
            )
            for label, amount, proof in cases:
                with self.subTest(candidate=label):
                    code = (f"theorem sample._proof_1 : 0 < {amount} := {proof}\n"
                            f"def sample : Packet := ⟨{amount}, sample._proof_1⟩\n")
                    _, env = build(label, code, modular=True)
                    result = subprocess.run(
                        [lean, "--run", CHECKER, MODULE, baseline, "--values", "--binders", "--exact-private",
                         "--local-exports", "--exported-imports", "--promote-private-value=Fixture.sample"],
                        env=env, capture_output=True, text=True,
                    )
                    self.assertEqual(result.returncode, int(label != "same"), result.stdout + result.stderr)
                    if label != "same":
                        self.assertIn("Changed local dependency", result.stderr)

    def test_promoted_definition_recheck_preserves_the_kernel_computation(self):
        body = """namespace Fixture

private def advance (n : Nat) : Nat := n + 1
def observed (n : Nat) : Nat := advance n

end Fixture
"""
        candidate = "module\n@[expose] public section\n" + body.replace("private def", "def")
        flags = ("--binders", "--local-exports", "--promote-private-value=Fixture.advance")
        recheck = "--recheck-definition=_private.Fixture.PrivateData.0.Fixture.advance"
        equivalent = candidate.replace("n + 1", "Nat.succ n")

        strict = self.compare(body, equivalent, *flags)
        self.assertEqual(strict.returncode, 1, strict.stdout + strict.stderr)
        self.assertIn("Changed local dependency", strict.stderr)

        accepted = self.compare(body, equivalent, *flags, recheck)
        self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
        self.assertIn("1 existing definition bodies agree", accepted.stdout)

        changed = self.compare(body, candidate.replace("n + 1", "n + 2"), *flags, recheck)
        self.assertEqual(changed.returncode, 1, changed.stdout + changed.stderr)
        self.assertIn("Changed local definition", changed.stderr)

    def test_promoted_partial_value_checks_its_recursive_implementation(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-promoted-partial-") as directory:
            root = Path(directory)
            original = root / "original/Fixture/PrivateData.lean"
            original.parent.mkdir(parents=True)
            helpers = ("def seed (n : Nat) : Nat := n + 1\n"
                       "partial def count (n : Nat) : Nat :=\n"
                       "  let (value, rest) := (n, n - 1)\n"
                       "  if n = 0 then seed value else count rest\n")
            api = "def read (n : Nat) : Nat := count n\n"
            original.write_text("namespace Fixture\nprivate " +
                                helpers.replace("\npartial ", "\nprivate partial ") + api + "end Fixture\n")
            baseline = original.with_suffix(".olean")
            env = {**os.environ, "LEAN_SYSROOT": str(prefix)}
            subprocess.run([lean, "--root", root/"original", "-o", baseline, original],
                           env=env, check=True, capture_output=True)
            redirect = "def other (n : Nat) : Nat := n + 17\n@[implemented_by other]\n"
            for label, body in (("same", helpers),
                                ("changed", helpers.replace("then seed value", "then seed value + 1")),
                                ("redirect", helpers.replace("partial def count", redirect + "partial def count"))):
                with self.subTest(label=label):
                    folder = root / label
                    fixture = folder / "Fixture"
                    fixture.mkdir(parents=True)
                    candidate = fixture / "PrivateData.lean"
                    surface = fixture / "Surface.lean"
                    surface.write_text("module\n@[expose] public section\nnamespace Fixture\n" + body + "end Fixture\n")
                    candidate.write_text("module\npublic import Fixture.Surface\n@[expose] public section\n"
                                         "namespace Fixture\n" + api + "end Fixture\n")
                    search = {**env, "LEAN_PATH": str(folder)}
                    for source in (surface, candidate):
                        subprocess.run([lean, "--root", folder, "-o", source.with_suffix(".olean"), source],
                                       env=search, check=True, capture_output=True)
                    args = [lean, "--run", CHECKER, MODULE, baseline, "--values", "--binders", "--exact-private",
                            "--relocated-private-scope=Fixture.Surface"]
                    unapproved = subprocess.run(args, env=search, text=True, capture_output=True)
                    self.assertNotEqual(unapproved.returncode, 0)
                    result = subprocess.run([*args, "--promote-private-value=Fixture.seed",
                                             "--promote-private-value=Fixture.count"], env=search,
                                            text=True, capture_output=True)
                    self.assertEqual(result.returncode, int(label != "same"), result.stdout + result.stderr)
                    if label == "changed":
                        self.assertIn("count._unsafe_rec", result.stderr)
                    if label == "redirect":
                        self.assertIn("explicit compiled implementation override", result.stderr)

    def test_relocated_private_inductives_preserve_kernel_data(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        data = """private structure Row where
  field : Nat
  tag : Bool

private inductive Choice where
  | absent
  | recorded (row : Row)
"""
        api = """
noncomputable def observe (choice : Choice) : Nat :=
  Choice.rec (motive := fun _ => Nat) 0 (fun row => row.field) choice
def field (row : Row) : Nat := row.field
def recorded (row : Row) : Choice := .recorded row
def observedName : Lean.Name := ``Choice
def independentCount : Nat := 7
"""
        with TemporaryDirectory(prefix="lean-relocated-inductive-") as temporary:
            directory = Path(temporary)

            def build(label, sources):
                root = directory / label
                (root / "Fixture").mkdir(parents=True)
                env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(root)}
                for name, text in sources.items():
                    source = root / "Fixture" / f"{name}.lean"
                    source.write_text(text)
                    result = subprocess.run([lean, "--root", root, source, "-o", source.with_suffix(".olean")],
                                            env=env, capture_output=True, text=True)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return root / "Fixture/PrivateData.olean", env

            original, _ = build("original", {"PrivateData": data + api})
            command = [lean, "--run", CHECKER, MODULE, original, "--exact-private", "--values", "--binders"]
            flags = [*command, "--only=observe", "--only=field", "--only=recorded"]
            relocated = "--relocated-private-scope=Fixture.Surface"
            facade = "import Fixture.Surface\n"
            _, env = build("candidate", {"Surface": data + api, "PrivateData": facade})
            accepted = subprocess.run([*flags, relocated], env=env, capture_output=True, text=True)
            self.assertEqual(accepted.returncode, 0, accepted.stdout + accepted.stderr)
            self.assertIn("3 existing definition bodies agree", accepted.stdout)

            observed = subprocess.run([*command, relocated, "--only=observedName"],
                                      env=env, capture_output=True, text=True)
            self.assertNotEqual(observed.returncode, 0)
            self.assertIn("Changed definition observedName", observed.stderr)

            no_scope = subprocess.run(flags, env=env, capture_output=True, text=True)
            self.assertNotEqual(no_scope.returncode, 0)
            self.assertIn("Missing local dependency", no_scope.stderr)

            _, env = build("changed", {
                "Surface": data.replace("  field : Nat\n  tag : Bool", "  tag : Bool\n  field : Nat") + api,
                "PrivateData": facade,
            })
            changed = subprocess.run([*flags, relocated], env=env, capture_output=True, text=True)
            self.assertNotEqual(changed.returncode, 0)
            self.assertIn("Changed local dependency", changed.stderr)
            self.assertIn("Row", changed.stderr)

            _, env = build("ambiguous", {"Surface": data + api, "Other": data,
                                         "PrivateData": facade + "import Fixture.Other\n"})
            ambiguous = subprocess.run([*flags, relocated, "--relocated-private-scope=Fixture.Other"],
                                       env=env, capture_output=True, text=True)
            self.assertNotEqual(ambiguous.returncode, 0)
            self.assertIn("Ambiguous private relocation", ambiguous.stderr)
            unrelated = subprocess.run([*command, relocated, "--relocated-private-scope=Fixture.Other",
                                        "--only=independentCount"], env=env, capture_output=True, text=True)
            self.assertEqual(unrelated.returncode, 0, unrelated.stdout + unrelated.stderr)
            self.assertIn("1 existing definition bodies agree", unrelated.stdout)

            proof = "private theorem payloadNonnegative : 0 ≤ (17 : Nat) := Nat.zero_le 17\n"
            payload = proof + "def exposedPayload : {value : Nat // 0 ≤ value} := ⟨17, payloadNonnegative⟩\n"
            proof_baseline, _ = build("proof-original", {"PrivateData": payload})
            split_source = facade + "import Fixture.Other\n"
            _, env = build("proof-copies", {"Surface": payload, "Other": proof,
                                           "PrivateData": split_source})
            proof_flags = [lean, "--run", CHECKER, MODULE, proof_baseline, "--exact-private",
                           "--values", "--binders", relocated, "--relocated-private-scope=Fixture.Other"]
            checked = subprocess.run(proof_flags, env=env, capture_output=True, text=True)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertIn("1 existing definition bodies agree", checked.stdout)

            old_map = directory / "proof-original.json"
            old_map.write_text("{}")
            named = subprocess.run([*proof_flags[:3], "--baseline-import-map", old_map, *proof_flags[3:],
                                    "--recheck-theorem=_private.Fixture.PrivateData.0.payloadNonnegative"],
                                   env=env, capture_output=True, text=True)
            self.assertNotEqual(named.returncode, 0)
            self.assertIn("Ambiguous private relocation", named.stderr)

            _, env = build("proof-changed", {"Surface": payload.replace("17", "18"), "Other": proof,
                                             "PrivateData": split_source})
            changed_payload = subprocess.run(proof_flags, env=env, capture_output=True, text=True)
            self.assertNotEqual(changed_payload.returncode, 0)
            self.assertIn("Changed definition exposedPayload", changed_payload.stderr)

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



    def test_hoisted_matcher_omission_retains_observable_names(self):
        module = "Fixture.HoistedProofMatcher"
        original = """structure FixturePacket where
  number : Nat
  valid : ∀ value : List Nat, value = value

def fixturePacket : FixturePacket where
  number := 17
  valid := by
    intro value
    match value with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl
"""
        matcher = "fixturePacket.match_1"
        with TemporaryDirectory(prefix="lean-hoisted-matcher-") as directory:
            root = Path(directory)

            def emit(label, text, is_module=False):
                obj = root / (label + ".olean")
                deck = root / (label + ".setup.json")
                deck.write_text(json.dumps(dict(name=module, isModule=is_module,
                    importArts={}, options={}, plugins=[], dynlibs=[])))
                subprocess.run(["lean", "-j1", "--setup", deck, "-o", obj, "--stdin"],
                    input=text, text=True, capture_output=True, check=True)
                def parts(suffixes):
                    return [str(p) for s in suffixes if (p := obj.with_suffix(s)).exists()]
                imports = root / (label + "-imports.json")
                imports.write_text(json.dumps({module: [parts((".olean", ".olean.server", ".olean.private")),
                                                        parts((".ir.sig", ".ir"))]}))
                return obj, imports

            baseline = emit("legacy", original)
            modular_header = "module\n@[expose] public section\n"
            _, candidate = emit("modular", modular_header + original, True)
            def compare(old, new=candidate, *, allow=True):
                obj, imports = old
                command = ["lean", "--run", CHECKER, "--import-map", new, "--baseline-import-map",
                           imports, module, obj, "--exact-private", "--values", "--local-exports",
                           "--exported-imports", "--omit-proof-matchers", "--binders"]
                if allow:
                    command.append("--omit-hoisted-proof-matchers")
                return subprocess.run(command, cwd=root, text=True, capture_output=True)

            default = compare(baseline, allow=False)
            self.assertEqual(default.returncode, 1, default.stdout + default.stderr)
            self.assertIn("Missing local export " + matcher, default.stderr)
            proof_only = compare(baseline)
            self.assertEqual(proof_only.returncode, 0, proof_only.stdout + proof_only.stderr)
            self.assertIn('proof-only omitted: ["' + matcher + '"]', proof_only.stdout)
            self.assertIn("existing definition bodies agree", proof_only.stdout)

            for kind, observer in [
                ("type", f"theorem exposedMatcher : @{matcher} = @{matcher} := rfl"),
                ("body", f"def exposedMatcher := @{matcher}"),
            ]:
                with self.subTest(kind=kind):
                    still_public = compare(emit(kind, original + "\n" + observer + "\n"))
                    self.assertEqual(still_public.returncode, 1, still_public.stdout + still_public.stderr)
                    self.assertIn("proof-only omitted: []", still_public.stdout)
                    self.assertIn("Missing local export", still_public.stderr)

            _, changed = emit("changed", modular_header + original.replace("number := 17", "number := 18"), True)
            regression = compare(baseline, changed)
            self.assertEqual(regression.returncode, 1, regression.stdout + regression.stderr)
            self.assertIn("Changed definition fixturePacket", regression.stderr)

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
