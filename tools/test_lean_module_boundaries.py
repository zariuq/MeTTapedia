"""Measure public, meta and legacy imports on the checked Mettapedia pilots."""

import hashlib
import json
import os
from pathlib import Path
from statistics import median
from time import perf_counter
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest


PACKAGE = Path(__file__).resolve().parents[1] / "lean/mettapedia"
ORDINARY = "Mettapedia.GSLT.Core.NonFactorization"
META = "Mettapedia.Tools.KernelListChecks"
PILOTS = (ORDINARY, "Mettapedia.Tools.KernelReflexivity", META)
SCOPE = "Mettapedia.Languages.Lean.ModuleManifest."
SCOPE_MODULES = tuple(SCOPE + name for name in (
    "ImportScope", "ImportPhase", "ExportSupport", "PublicImportBasis", "LogicalClosure"
))


def source(root, module):
    return root / Path(*module.split(".")).with_suffix(".lean")


def run_lake(root, *args, check=True):
    result = subprocess.run(["lake", *args], cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check and result.returncode:
        raise AssertionError(result.stdout[-3500:])
    return result


def public_hash(root, module):
    path = root / ".lake/build/lib/lean" / Path(*module.split(".")).with_suffix(".olean")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fixture(root):
    """Use installed dependency directories and the primary checkout's exact manifest."""
    (root / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
    original = json.loads((PACKAGE / "lake-manifest.json").read_text())
    dependencies = PACKAGE / original["packagesDir"]
    mathlib = dependencies / "mathlib"
    needed = {p["name"] for p in json.loads((mathlib / "lake-manifest.json").read_text())["packages"]}
    needed.add("mathlib")
    entries = []
    for p in original["packages"]:
        name = p["name"]
        if name not in needed:
            continue
        path = (dependencies / name.strip("«»") if p["type"] == "git" else PACKAGE / p["dir"]).resolve(strict=True)
        if p.get("subDir"):
            path = path / p["subDir"]
        entries.append(dict(type="path", name=name, scope=p["scope"], dir=str(path), copy=False,
                            inherited=name != "mathlib", configFile=p["configFile"], manifestFile=p["manifestFile"]))
    if {p["name"] for p in entries} != needed:
        raise ValueError("the mathlib dependency closure is incomplete")
    manifest = dict(original, name="boundaryProbe", packages=entries, packagesDir=".lake/packages")
    (root / "lake-manifest.json").write_text(json.dumps(manifest))
    (root / "lakefile.toml").write_text(
        'name = "boundaryProbe"\n[[require]]\nname = "mathlib"\npath = ' + json.dumps(str(mathlib))
        + '\n[[lean_lib]]\nname = "Mettapedia"\n[[lean_lib]]\nname = "Probe"\n'
        + '[[lean_exe]]\nname = "boundaryContract"\nroot = "BoundaryMain"\n')
    for module in PILOTS:
        path = source(root, module)
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source(PACKAGE, module), path)
    # Downstream consumers use the real converted sources; this extra proof gives
    # us a stable pair of matched edits without touching the live provider.
    with source(root, ORDINARY).open("a") as out:
        out.write("\npublic theorem boundaryProbePos (n : Nat) : 0 < n+1 := Nat.succ_pos n\n")
    examples = {
        "Middle": f"""module
public import {ORDINARY}
public section
open Mettapedia.GSLT.Core.NonFactorization
theorem recoverIdentity : Factors id (id : Nat → Nat) := ⟨id, fun _ => rfl⟩
theorem positive (n : Nat) : 0 < n+1 := boundaryProbePos n
""",
        "End": """module
import Probe.Middle
public section
example : 0 < 5 := positive 4
example : Mettapedia.GSLT.Core.NonFactorization.Factors id (id : Nat → Nat) := recoverIdentity
example : (if True then 4 else 0) = 4 := by simp
example : [1,2].length = 2 := by decide
""",
        "Meta": f"""module
meta import {ORDINARY}
meta import {META}
example : ([1, 2] ++ [3]).all (· < 4) = true := by kernel_all_reflexivity
example : (2 : Nat) ≠ 3 := by
  fail_if_success have : (2 : Nat) = 3 := by kernel_reflexivity
  decide
""",
        "OrdinaryTacticClient": f"""module
public import {META}
public section
def applicationName (x : Lean.Expr) : Lean.Name := x.getAppFn.constName!
def buildAnExpression (n : Lean.Name) : Lean.Expr := Lean.mkConst n
""",
        "Legacy": "import Probe.Middle\nexample : 0 < 2 := positive 1\n",
    }
    for name, body in examples.items():
        path = source(root, "Probe." + name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body)
    (root / "BoundaryMain.lean").write_text("""module
import Probe.OrdinaryTacticClient
import Mettapedia.Tools.KernelListChecks
example : ([2] ++ [3]).all (· < 4) = true := by kernel_all_reflexivity
public def main : IO Unit := IO.println (applicationName (buildAnExpression `BoundaryVerified))
""")
    # A fixture must reuse the installed Mathlib before any build is permitted.
    preflight = run_lake(root, "--no-build", "build", "+Mathlib.Logic.Function.Basic:olean",
                         "+Mathlib.Logic.Equiv.Basic:olean", check=False)
    if preflight.returncode:
        raise RuntimeError(preflight.stdout[-1800:])


class BoundaryTests(unittest.TestCase):
    def test_import_phase_paths_survive_a_shared_provider(self):
        tools = Path(__file__).resolve().parent
        with TemporaryDirectory() as work:
            root = Path(work)
            (root / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text(
                'name = "phaseProbe"\n[[lean_lib]]\nname = "Mettapedia"\n[[lean_lib]]\nname = "Probe"\n')
            for name in SCOPE_MODULES:
                target = source(root, name)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source(PACKAGE, name), target)
            modules = {
                "Leaf": "public def phaseProbeToken : Nat := 8\n",
                "Shared": "import Probe.Leaf\n",
                "Ordinary": "public import Probe.Shared\n",
                "MetaRoute": "import all Probe.Shared\n",
                "OrdinaryRoute": "import all Probe.Shared\n",
            }
            hot = "meta import all Probe.MetaRoute\n"
            cold = "import all Probe.OrdinaryRoute\n"
            for name, routes in (("HotFirst", hot + cold), ("ColdFirst", cold + hot)):
                modules[name] = "public import Probe.Ordinary\n" + routes
                modules["Runtime" + name] = modules[name] + "\npublic def useLeaf := phaseProbeToken\n"
            modules["RuntimeExplicit"] = (modules["HotFirst"] + "import Probe.Leaf\n"
                                          + "\npublic def useLeaf := phaseProbeToken\n")
            (root / "Probe").mkdir()
            for name, body in modules.items():
                source(root, "Probe." + name).write_text("module\n\n" + body)
            roots = ["Probe.HotFirst", "Probe.ColdFirst"]
            run_lake(root, "build", *("+" + n + ":olean" for n in [*SCOPE_MODULES, *roots]))
            search_path = run_lake(root, "env", "printenv", "LEAN_PATH").stdout.strip()
            request = root / "request.json"
            request.write_text(json.dumps(dict(searchPath=search_path, sourceOnly=[], sources=[], roots=roots)))
            graph = root / "graph.json"
            graph.write_text(run_lake(
                root, "env", "lean", "--run", str(tools / "lean_import_graph.lean"),
                "--request", str(request)).stdout)
            results = {
                n: json.loads(run_lake(
                    root, "env", "lean", "--run", str(tools / "lean_module_scope.lean"), str(graph), n).stdout)
                for n in roots
            }
            for field in ("localModules", "reexported", "privateData"):
                self.assertEqual(results[roots[0]][field], results[roots[1]][field])
            incomplete = root / "incomplete.json"
            incomplete.write_text(json.dumps([
                row for row in json.loads(graph.read_text()) if row["name"] != "Probe.Shared"
            ]))
            missing = run_lake(root, "env", "lean", "--run", str(tools / "lean_module_scope.lean"),
                               str(incomplete), roots[0], check=False)
            self.assertNotEqual(missing.returncode, 0)
            self.assertIn("missing modular header Probe.Shared", missing.stdout)
            self.assertEqual(results["Probe.ColdFirst"]["phaseDifferences"], [])
            run_lake(root, "build", "+Probe.RuntimeColdFirst:olean")
            run_lake(root, "build", "+Probe.RuntimeExplicit:olean")
            hot_first = run_lake(root, "build", "+Probe.RuntimeHotFirst:olean", check=False)
            if hot_first.returncode:
                self.assertIn("imported as `meta`", hot_first.stdout)
                self.assertEqual(results["Probe.HotFirst"]["phaseDifferences"],
                                 [{"module": "Probe.Leaf", "paths": "all", "lean": "comptime"}])
            else:
                self.assertEqual(results["Probe.HotFirst"]["phaseDifferences"], [])

    def test_reexport_supports_preserve_occurrences(self):
        tools = Path(__file__).resolve().parent
        with TemporaryDirectory() as work:
            root = Path(work)
            (root / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text(
                'name = "exportProbe"\n[[lean_lib]]\nname = "Mettapedia"\n[[lean_lib]]\nname = "Probe"\n')
            for name in SCOPE_MODULES:
                target = source(root, name)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source(PACKAGE, name), target)
            modules = {
                "Provider": "public theorem witness : 1 = 1 := rfl\n",
                "Left": "public import Probe.Provider\n",
                "Right": "public import Probe.Provider\n",
                "Diamond": "public import Probe.Left\npublic import Probe.Right\n",
                "Both": "public import Probe.Provider\npublic meta import Probe.Provider\n",
                "Hidden": "import Probe.Provider\n",
                "Mixed": "public import Probe.Provider\npublic import Probe.Left\nimport Probe.Right\n",
                "Quoted": "public import Probe.«Public.Token»\n",
            }
            (root / "Probe").mkdir()
            for name, body in modules.items():
                source(root, "Probe." + name).write_text("module\n\n" + body)
            (root / "Probe/Public.Token.lean").write_text("module\npublic def quotedWitness : Nat := 7\n")
            roots = ["Probe.Diamond", "Probe.Both", "Probe.Hidden", "Probe.Quoted", "Probe.Mixed"]
            run_lake(root, "build", *("+" + n + ":olean" for n in [*SCOPE_MODULES, *roots]))
            search_path = run_lake(root, "env", "printenv", "LEAN_PATH").stdout.strip()
            request = root / "request.json"
            request.write_text(json.dumps(dict(searchPath=search_path, sourceOnly=[], sources=[], roots=roots)))
            graph = root / "graph.json"
            graph.write_text(run_lake(
                root, "env", "lean", "--run", str(tools / "lean_import_graph.lean"),
                "--request", str(request)).stdout)
            rows = {row["name"]: row for row in json.loads(graph.read_text())}
            runner = ("env", "lean", "--run", str(tools / "lean_module_scope.lean"))

            def explain(name, provider="Probe.Provider"):
                return json.loads(run_lake(root, *runner, "--why-export", str(graph), name, provider).stdout)

            def hide(name, *positions):
                return json.loads(run_lake(root, *runner, "--origins", str(graph), name,
                                           *map(str, positions)).stdout)

            def basis(name, *fixed):
                result = json.loads(run_lake(root, *runner, "--public-basis", str(graph), name,
                                             *map(str, fixed)).stdout)
                self.assertEqual(result["lostReexports"], 0)
                self.assertEqual(result["fixedPublic"], list(fixed))
                self.assertTrue(set(fixed).isdisjoint(result["hidden"]))
                return {group["provider"]: group for group in result["minimumPublicBasis"]}

            left, right = [row["order"] for row in rows["Probe.Diamond"]["importEdges"]
                           if row["module"] in ("Probe.Left", "Probe.Right")]
            diamond = explain("Probe.Diamond")["explanation"]["paths"]
            self.assertEqual([entry[0] for entry in diamond], [left, right])
            self.assertEqual([len(entry[1]) for entry in diamond], [2, 2])
            self.assertEqual(hide("Probe.Diamond", left)["lostExamples"], ["Probe.Left"])
            self.assertEqual(hide("Probe.Diamond", left, right)["lostExamples"],
                             ["Probe.Left", "Probe.Provider", "Probe.Right"])
            self.assertEqual({name: row["chosen"] for name, row in basis("Probe.Diamond").items()},
                             {"Probe.Left": left, "Probe.Right": right})
            self.assertEqual(set(basis("Probe.Mixed")), {"Probe.Left"})
            self.assertEqual(explain("Probe.Hidden")["explanation"]["paths"], [])

            first, second = [row["order"] for row in rows["Probe.Both"]["importEdges"]
                             if row["module"] == "Probe.Provider"]
            self.assertEqual(explain("Probe.Both")["explanation"]["paths"],
                             [[first, [first]], [second, [second]]])
            self.assertEqual(hide("Probe.Both", first)["lostReexports"], 0)
            self.assertEqual(hide("Probe.Both", second)["lostReexports"], 0)
            self.assertEqual(hide("Probe.Both", first, second)["lostExamples"], ["Probe.Provider"])
            self.assertEqual(basis("Probe.Both"), {"Probe.Provider": {
                "provider": "Probe.Provider", "positions": [first, second], "chosen": first}})
            self.assertEqual(basis("Probe.Both", second)["Probe.Provider"]["chosen"], second)
            unavailable = run_lake(root, *runner, "--public-basis", str(graph), "Probe.Both", "99", check=False)
            self.assertNotEqual(unavailable.returncode, 0)
            self.assertIn("no public import at fixed position 99", unavailable.stdout)

            quoted = explain("Probe.Quoted", "Probe.«Public.Token»")["explanation"]["paths"]
            self.assertEqual(len(quoted), 1)

            changed = next(row for row in rows["Probe.Left"]["importEdges"]
                           if row["module"] == "Probe.Provider")
            changed["isMeta"] = True
            graph.write_text(json.dumps(list(rows.values())))
            rejected = run_lake(root, *runner, "--origins", str(graph), "Probe.Diamond", check=False)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("compiled import header differs for Probe.Left", rejected.stdout)

    def test_scheduler_reduces_at_an_unknown_emission(self):
        provider = "Mettapedia.GSLT.Core.BranchingTemporal"
        with TemporaryDirectory() as work:
            root = Path(work)
            fixture(root)
            for name in ("Mettapedia.GSLT.Core.GSLT", "Mettapedia.Tools.ExposedRepr", provider):
                dst = source(root, name)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source(PACKAGE, name), dst)
            source(root, "Probe.Scheduler").write_text(f"""module
import {provider}
open {provider}
example {{Node Answer : Type}} (system : BranchingSystem Node Answer) (scheduler : Scheduler Node)
    (state : Snapshot Node Answer) (node : Node) (pending : List Node)
    (order : scheduler.reorder state.frontier = node :: pending)
    (accepts : List (Emission Node Answer) → Prop)
    (evidence : accepts (state.events ++
      match system.emit node with | none => [] | some answer => [⟨node, answer⟩])) :
    accepts (tick system scheduler state).events := by
  simp only [tick, order]
  fail_if_success change accepts state.events
  change accepts (state.events ++
    match system.emit node with | none => [] | some answer => [⟨node, answer⟩])
  exact evidence
""")
            run_lake(root, "build", "+Probe.Scheduler:olean")

    def test_artifact_text_from_an_ordinary_module(self):
        helper = "MeTTailCore.ArtifactText"
        with TemporaryDirectory() as work:
            root = Path(work)
            (root/"lean-toolchain").write_bytes((PACKAGE/"lean-toolchain").read_bytes())
            (root/"lakefile.toml").write_text('name = "wire"\n[[lean_lib]]\nname = "MeTTailCore"\n'
                                              '[[lean_exe]]\nname = "wirecheck"\nroot = "MeTTailCore.TextReader"\n')
            file = source(root, helper)
            file.parent.mkdir(parents=True)
            shutil.copyfile(source(PACKAGE.parent/"batteries/mettail-core", helper), file)
            reader = file.with_name("TextReader.lean")
            reader.write_text(r'''module
public import MeTTailCore.ArtifactText
open MeTTailCore.ArtifactText
example (s : String) : jsonStr s = "\"" ++ jsonEscape s ++ "\"" := rfl
example : jsonOptStr none = "null" := rfl
example : checksumText "空🙂" = 13747631523389746653 := by decide
example : checksumText "空🙂" ≠ 13463056848605109835 := by decide
example (a b : String) : checksumText (a ++ b) = updateChecksum (checksumText a) b :=
  updateChecksum_append _ _ _
public def main : IO Unit := do
  unless jsonStr "空\t\"\\\r\n" == "\"空\\t\\\"\\\\\\r\\n\"" && jsonOptStr (some "null") == "\"null\"" do
    throw (IO.userError "artifact escaping changed")
''')
            run_lake(root, "build", "MeTTailCore.TextReader")
            run_lake(root, "exe", "wirecheck")

    def measure_change(self, root, module, previous_hash, public_changed, targets, freshness):
        start = perf_counter()
        provider_log = run_lake(root, "build", "+" + module + ":olean").stdout
        provider_seconds = perf_counter() - start
        self.assertEqual(public_hash(root, module) != previous_hash, public_changed)
        # Probe individual readers before the build can fetch or update their artifacts.
        for name, expected in freshness.items():
            result = run_lake(root, "--no-build", "build", "+" + name + ":olean", check=False)
            self.assertEqual(result.returncode == 0, expected, f"{name}\n{result.stdout[-1500:]}")
        start = perf_counter()
        reader_log = run_lake(root, "build", *targets).stdout
        seconds = provider_seconds + perf_counter() - start
        run_lake(root, "--no-build", "build", *targets)
        return seconds, provider_log + reader_log

    def replace_one(self, path, before, after):
        text = path.read_text()
        self.assertEqual(text.count(before), 1)
        path.write_text(text.replace(before, after))

    def test_graph_representation_readers(self):
        provider = "Mettapedia.GraphTheory.Representation.Basic"
        with TemporaryDirectory() as work:
            root = Path(work)
            fixture(root)
            for name in ("Mettapedia.GSLT.Core.GSLT", "Mettapedia.Tools.ExposedRepr", provider):
                dst = source(root, name)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source(PACKAGE, name), dst)
            mid = "Probe.GraphMiddle"
            end = "Probe.GraphEnd"
            meta = "Probe.GraphMeta"
            legacy = "Probe.GraphLegacy"
            ns = "Mettapedia.GraphTheory.Representation"
            source(root, mid).write_text(f"module\npublic import {provider}\npublic section\n"
                f"open {ns}\n#check LinearProbe.instReprState.repr.match_1\n"
                "@[expose] def checkedWork : Nat := (Measured.mk true 3).work\n")
            source(root, end).write_text(f"module\nimport {mid}\nexample : checkedWork = 3 := rfl\n")
            source(root, meta).write_text(f"module\nmeta import {provider}\n"
                f"#eval reprStr ({ns}.LinearProbe.State.answer true : {ns}.LinearProbe.State Nat Nat)\n")
            source(root, legacy).write_text(f"import {mid}\nexample : checkedWork = 3 := by decide\n")
            readers = [mid, end, meta, legacy]
            targets = ["+" + n + ":olean" for n in readers]
            run_lake(root, "build", *targets)
            attrs = root / "Tags.lean"
            attrs.write_text(f"import {provider}\nimport Lean\nopen Lean\nrun_cmd do\n"
                f"  let name := `{ns}.Refinement.id_map\n  let env ← getEnv\n"
                '  logInfo m!"tags {defeqAttr.hasTag env name}, {backwardDefeqAttr.hasTag env name}"\n')
            self.assertIn("tags true, true", run_lake(root, "env", "lean", attrs).stdout)
            path = source(root, provider)
            form = "(id presentation).map graph = graph :=\n  "
            first, second = form + "rfl", form + "Eq.symm (Eq.refl graph)"
            proof1 = "  rintro ⟨target, step⟩\n  cases step"
            proof2 = "  intro reached\n  obtain ⟨_, step⟩ := reached\n  cases step"
            samples = {"proof": [], "interface": []}
            for i in range(3):
                previous = public_hash(root, provider)
                self.replace_one(path, proof1, proof2)
                seconds, _ = self.measure_change(root, provider, previous, False, targets,
                                                 {mid: True, end: True, meta: True, legacy: False})
                samples["proof"].append(seconds)
                # The statement of id_map stays identical. Its public defeq attributes change.
                self.replace_one(path, first, second)
                seconds, _ = self.measure_change(root, provider, previous, True, targets,
                                                 dict.fromkeys(readers, False))
                samples["interface"].append(seconds)
                if i == 0:
                    self.assertIn("tags false, false", run_lake(root, "env", "lean", attrs).stdout)
                proof1, proof2 = proof2, proof1
                first, second = second, first
            print("Graph representation provider and readers, median seconds:",
                  {key: round(median(values), 3) for key, values in samples.items()}, flush=True)

    def test_selective_repr_reduction_and_visibility(self):
        helper = "Mettapedia.Tools.ExposedRepr"
        with TemporaryDirectory() as work:
            root = Path(work)
            path = source(root, helper).with_suffix(".olean")
            path.parent.mkdir(parents=True)
            def lean(*args, check=True):
                return subprocess.run(["lean", *args], cwd=PACKAGE, env={**os.environ, "LEAN_PATH": str(root)},
                                      text=True, capture_output=True, check=check)
            lean("--root", PACKAGE, "-o", path, source(PACKAGE, helper))
            spec = root / "Spec.lean"
            body = "namespace Observer\ninductive Node where | leaf | branch (n : Nat)\n"
            spec.write_text("module\nmeta import " + helper + "\npublic section\n"
                            + body + "derive_exposed_repr Node\nend Observer\n")
            lean("--root", root, "-o", spec.with_suffix(".olean"), spec)
            client = root / "Client.lean"
            client.write_text("module\nimport Spec\nmeta import Spec\n"
                              "#check Observer.instReprNode.repr.match_1\n"
                              "example : Observer.instReprNode.repr .leaf 0 = Repr.addAppParen "
                              "(Std.Format.group (Std.Format.nest 2 (Std.Format.text \"Observer.Node.leaf\"))) 0 := rfl\n"
                              "#eval reprStr (Observer.Node.branch 7)\n")
            self.assertIn("Observer.Node.branch 7", lean(client).stdout)
            spec.write_text("module\npublic section\n" + body + "deriving @[expose] Repr\nend Observer\n")
            lean("--root", root, "-o", spec.with_suffix(".olean"), spec)
            sealed = lean(client, check=False)
            self.assertNotEqual(sealed.returncode, 0)
            self.assertIn("Observer.instReprNode.repr.match_1", sealed.stdout)
            for declaration, refused in [
                ("public structure Sealed where\n  private mk ::\n  n : Nat\nderive_exposed_repr Sealed",
                 "requires public constructors"),
                ("public inductive Tree where | nest (children : List Tree)\nderive_exposed_repr Tree",
                 "derived formatter is partial"),
            ]:
                spec.write_text("module\nmeta import " + helper + "\n" + declaration + "\n")
                result = lean(spec, check=False)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(refused, result.stdout)

    def test_detached_enum_index_remains_reducible(self):
        helper = "MeTTailCore.Tools.EnumIndex"
        with TemporaryDirectory() as work:
            root = Path(work)
            (root / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text(
                'name = "enumtest"\n[[lean_lib]]\nname = "MeTTailCore"\n[[lean_lib]]\nname = "Fixture"\n')
            helper_file = source(root, helper)
            helper_file.parent.mkdir(parents=True)
            shutil.copyfile(source(PACKAGE.parent / "batteries/mettail-core", helper), helper_file)
            spec = source(root, "Fixture.Spec")
            spec.parent.mkdir()
            spec.write_text("module\nmeta import " + helper + "\npublic section\n"
                            "inductive Side where | left | centre | right\nderive_enum_index Side\n"
                            "inductive Stock where | left | centre | right\n"
                            "deriving instance @[expose] DecidableEq for Stock\n")
            client = source(root, "Fixture.Reader")
            client.write_text("module\npublic import Fixture.Spec\n"
                              "public theorem middle : Side.ofNat 1 = Side.centre := rfl\n"
                              "example : Side.ofNat 4 = Side.right := rfl\n"
                              "example : Side.ofNat 1 ≠ Side.left := by decide\n")
            run_lake(root, "build", "Fixture.Reader")
            client.write_text("module\npublic import Fixture.Spec\n"
                              "public theorem middle : Stock.ofNat 1 = Stock.centre := rfl\n")
            result = run_lake(root, "build", "Fixture.Reader", check=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Stock.ofNat", result.stdout)
            self.assertIn("not exposed", result.stdout)
            spec.write_text("module\nmeta import " + helper + "\n"
                            "public inductive Tree where | leaf | node (l r : Tree)\nderive_enum_index Tree\n")
            result = run_lake(root, "build", "Fixture.Spec", check=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("expected a public enumeration", result.stdout)

    def test_build_cutoff(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            fixture(root)
            targets = ["+Probe.End:olean", "+Probe.Meta:olean", "+Probe.Legacy:olean", "+Probe.OrdinaryTacticClient:olean"]
            run_lake(root, "build", *targets)
            native = run_lake(root, "exe", "boundaryContract", check=False)
            self.assertEqual(native.returncode, 0, native.stdout[-3000:])
            self.assertEqual(native.stdout.splitlines()[-1], "BoundaryVerified")
            provider = source(root, ORDINARY)
            marker = " := Nat.succ_pos n\n"
            alternate = " := Nat.zero_lt_succ n\n"
            observations = {"proof": [], "interface": []}
            for repeat in range(3):
                previous = public_hash(root, ORDINARY)
                self.replace_one(provider, marker, alternate)
                seconds, private_run = self.measure_change(root, ORDINARY, previous, False, targets,
                    {"Probe.Middle": True, "Probe.End": True, "Probe.Meta": True, "Probe.Legacy": False})
                observations["proof"].append(seconds)
                self.assertIn("Built " + ORDINARY + " ", private_run)
                for name in ("Middle", "End"):
                    self.assertNotIn("Built Probe." + name + " ", private_run)
                provider.write_text(provider.read_text() + f"\npublic def boundaryExtra{repeat} : Nat := 8\n")
                seconds, public_run = self.measure_change(root, ORDINARY, previous, True, targets,
                    {"Probe.Middle": False, "Probe.End": False, "Probe.Meta": False, "Probe.Legacy": False})
                observations["interface"].append(seconds)
                self.assertIn("Built Probe.Middle ", public_run)
                marker, alternate = alternate, marker
                if repeat == 0:
                    for label, output in (("proof", private_run), ("interface", public_run)):
                        rebuilt = [m for m in (ORDINARY, "Probe.Middle", "Probe.End", "Probe.Meta", "Probe.Legacy")
                                   if f"Built {m} " in output]
                        print(label + " edit rebuilt " + ", ".join(rebuilt), flush=True)
            print("Median provider and consumer build seconds (three edits):",
                  {k: round(median(v), 3) for k, v in observations.items()}, flush=True)


if __name__ == "__main__":
    unittest.main()
