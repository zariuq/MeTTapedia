"""Header preservation and wave ranking controls for Lean's module conversion."""

from contextlib import contextmanager
import json
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from plan_lean_module_waves import (
    legacy_blocker_cut, legacy_provider_edges, rank, reader_groups, reader_replay_layers,
    reader_schedule_packet, retention_cut, select_stacked,
)
from check_lean_module_patch import SharedArtifactObserver, artifact_parts, comparison_failure, stacked_order, trial, write_source
from plan_lean_repr_observers import ENUM_HELPER, HELPER, plan_formatters, preserve_formatters
from apply_checked_lean_modules import apply_wave
from lean_setup_store import pack as pack_setups

TOOLS = Path(__file__).resolve().parent
PACKAGE = TOOLS.parent / "lean/mettapedia"


class Plans(unittest.TestCase):
    def test_wave_rejects_live_legacy_provider_despite_a_modular_artifact(self):
        headers = {
            "Provider": {"result": {"isModule": False}, "moduleSystem": True},
            "Legacy": {"result": {"isModule": False}},
            "Stable": {"result": {"isModule": True}},
        }
        proposed = {"Reader": ["Stable", "Provider", "External"], "Independent": ["Stable"]}
        self.assertEqual(legacy_provider_edges(headers, proposed), {"Reader": ["Provider"]})
        proposed["Provider"] = ["Legacy"]
        self.assertEqual(legacy_provider_edges(headers, proposed), {"Provider": ["Legacy"]})
        proposed["Legacy"] = []
        self.assertEqual(legacy_provider_edges(headers, proposed), {})

    def test_legacy_cut_tracks_transitive_consumers_and_opaque_providers(self):
        def header(modular, *imports):
            return {"errors": [], "result": {"isModule": modular,
                                             "imports": [{"module": item} for item in imports]}}
        headers = {
            "Bridge": header(True, "Legacy", "External"),
            "Legacy": header(False),
            "Root": header(False, "Bridge"),
            "Independent": header(True, "External"),
            "Unrelated": {"errors": ["not in the requested closure"]},
        }
        roots = ["Bridge", "Root", "Independent"]
        cut = legacy_blocker_cut(headers, roots)
        self.assertEqual(cut["legacyImports"], {"Bridge": ["Legacy"]})
        self.assertEqual(cut["blockedTargets"], ["Bridge", "Root"])
        self.assertEqual(cut["opaqueProviders"], ["External"])
        self.assertEqual(cut["certificate"]["ranks"], [0, None, None, None, 1])
        repaired = legacy_blocker_cut(headers, roots, {"Legacy": []})
        self.assertEqual(repaired["legacyImports"], {})
        self.assertEqual(repaired["blockedTargets"], [])
        self.assertEqual(repaired["opaqueProviders"], ["External"])
        with self.assertRaisesRegex(ValueError, "invalid source header"):
            legacy_blocker_cut(headers, ["Unrelated"])

    def test_artifact_batch_invalidates_only_consumers_of_changed_parts(self):
        with TemporaryDirectory() as work:
            library = Path(work)
            shared, independent = library / "Shared.olean", library / "Separate.olean"
            shared.write_bytes(b"shared")
            independent.write_bytes(b"separate")
            batch = SharedArtifactObserver()
            self.assertEqual(batch.observe("First", shared), artifact_parts(shared))
            self.assertEqual(batch.observe("Second", shared), artifact_parts(shared))
            self.assertEqual(batch.observe("Third", independent), artifact_parts(independent))
            shared.with_suffix(".olean.private").write_bytes(b"new part")
            self.assertEqual(batch.seal(), {"First", "Second"})
            with self.assertRaisesRegex(ValueError, "already been sealed"):
                batch.observe("Fourth", shared)

    def test_reader_groups_keep_shared_proof_inputs_together(self):
        graph = {
            "A": set(), "B": set(), "C": set(),
            "Bridge": {"A"}, "Observe": {"Bridge", "B"},
            "Aggregate": {"A", "C"},
        }
        proposals = {"A", "B", "C"}
        self.assertEqual(reader_groups(graph, proposals, {"Aggregate"}), [
            {"providers": ["A", "B"], "proof_readers": ["Bridge", "Observe"],
             "ordinary_aggregate_readers": ["Aggregate"]},
            {"providers": ["C"], "proof_readers": [],
             "ordinary_aggregate_readers": ["Aggregate"]},
        ])
        self.assertEqual(reader_groups(graph, proposals)[0]["providers"], ["A", "B", "C"])
        graph["Observe"].add("Aggregate")
        self.assertEqual(reader_groups(graph, proposals, {"Aggregate"})[0]["providers"], ["A", "B", "C"])

    def test_reader_groups_keep_stacked_providers_together(self):
        graph = {"A": set(), "B": {"A"}, "Aggregate": {"B"}}
        self.assertEqual(reader_groups(graph, {"A", "B"}, {"Aggregate"}), [
            {"providers": ["A", "B"], "proof_readers": [],
             "ordinary_aggregate_readers": ["Aggregate"]},
        ])

    def test_retention_cut_keeps_only_reader_closed_passing_providers(self):
        graph = {
            "A": set(), "B": set(), "C": {"Upstream"}, "D": set(),
            "Upstream": {"A"}, "Shared": {"A", "B"}, "Local": {"D", "External"},
        }
        gates = {"A": {"Shared"}, "B": {"Shared"}, "C": set(), "D": {"Local"}}
        receipt = retention_cut(graph, gates, {"A", "B", "C", "D", "Local"})
        self.assertEqual(receipt["retained"], ["D"])
        self.assertEqual(receipt["targets"], ["D", "Local"])
        self.assertEqual(receipt["not_checked"], ["Shared"])
        ranks = dict(zip(receipt["nodes"], receipt["certificate"]["ranks"], strict=True))
        self.assertEqual(ranks["Shared"], 0)
        self.assertEqual(ranks["A"], 1)
        self.assertEqual(ranks["B"], 1)
        self.assertEqual(ranks["C"], 3)
        self.assertIsNone(ranks["External"])
        self.assertEqual(retention_cut(graph, gates, set(graph))["retained"], ["A", "B", "C", "D"])
        with self.assertRaisesRegex(ValueError, "missing from the source graph"):
            retention_cut(graph, {"A": {"Unobserved"}}, set(graph))

    def test_retention_cut_can_require_a_rollback_only_reader(self):
        graph = {"Provider": set(), "OldReader": set(), "Independent": set()}
        checked = {"Provider", "Independent"}
        self.assertEqual(retention_cut(graph, {"Provider": set(), "Independent": set()}, checked)
                         ["retained"], ["Independent", "Provider"])
        self.assertEqual(retention_cut(graph, {"Provider": {"OldReader"}, "Independent": set()}, checked)
                         ["retained"], ["Independent"])

    def test_export_forwarders_keep_the_alias_gate_and_proof_dependencies(self):
        graph = {"A": set(), "B": set(), "Routes": {"Proof", "B"}, "Proof": {"A"}}
        proposals = {"A", "B"}
        self.assertEqual(reader_groups(graph, proposals, export_forwarders={"Routes"}), [
            {"providers": ["A"], "proof_readers": ["Proof"], "ordinary_aggregate_readers": [],
             "ordinary_export_forwarders": ["Routes"]},
            {"providers": ["B"], "proof_readers": [], "ordinary_aggregate_readers": [],
             "ordinary_export_forwarders": ["Routes"]},
        ])
        graph["CrossCheck"] = {"A", "Routes"}
        self.assertEqual(reader_groups(graph, proposals, export_forwarders={"Routes"}), [
            {"providers": ["A", "B"], "proof_readers": ["CrossCheck", "Proof"], "ordinary_aggregate_readers": [],
             "ordinary_export_forwarders": ["Routes"]},
        ])

    def test_reader_layers_separate_sources_from_their_indirect_readers(self):
        graph = {"A": {"Init"}, "Bridge": {"A"}, "B": {"Bridge"}, "C": {"Provider"}, "Top": {"B", "C"}}
        self.assertEqual(reader_replay_layers(graph, ["Top", "A", "B", "C"]), [["A", "C"], ["B"], ["Top"]])
        self.assertEqual(reader_schedule_packet(graph, ["Top", "A", "B", "C"]), {
            "readers": ["A", "B", "C", "Top"],
            "inputs": [[], [0], [], [0, 1, 2]],
            "waves": [0, 1, 0, 2],
        })
        with self.assertRaisesRegex(ValueError, "missing from the source graph"):
            reader_replay_layers(graph, ["Provider"])

    def test_local_prerequisite_outside_receipt_is_not_an_external_barrier(self):
        rows = [dict(name="Fixture.New", imports=[], moduleSystem=False, object="/fixture/New.olean"),
                dict(name="Fixture.Reader", imports=["Fixture.New"], moduleSystem=False,
                     object="/fixture/Reader.olean")]
        owned = {"Fixture.Reader"}
        ranking, barriers = rank(rows, owned, {}, local={"Fixture.New"})
        self.assertEqual(barriers["Fixture.Reader"], set())
        self.assertEqual(ranking["Fixture.Reader"]["wave"], 1)
        self.assertEqual(select_stacked(rows, ranking, {"Fixture.Reader": (1, 1)}, set(), wave=1, limit=2),
                         ([], 0))
        self.assertEqual(rank(rows, owned, {})[1]["Fixture.Reader"], {"Fixture"})

    def test_interrupted_comparison_is_reported_as_incomplete(self):
        difference = '{"declaration":"Test.example","kind":"comparison_failure"}\n'
        resource = '{"declaration":"Test.example","kind":"resource_limit"}\n'
        self.assertEqual(comparison_failure(difference), "interface_differences")
        self.assertEqual(comparison_failure(difference + resource), "checker_resource_limit")
        self.assertEqual(comparison_failure("excessive memory consumption detected at 'interpreter'"),
                         "checker_resource_limit")
        self.assertEqual(comparison_failure(""), "checker_failed")

    def test_source_copy_can_be_refused_before_writing(self):
        @contextmanager
        def reserve(data):
            if data.count(b"\n") > 1:
                raise ValueError("source allowance exhausted")
            yield

        with TemporaryDirectory() as work:
            path = Path(work) / "Candidate.lean"
            accepted = b"def answer := 7\n"
            write_source(path, accepted, reserve)
            with self.assertRaisesRegex(ValueError, "source allowance exhausted"):
                write_source(path, accepted + b"def another := 8\n", reserve)
            self.assertEqual(path.read_bytes(), accepted)

    def test_stack_keeps_an_added_dependency_for_transitive_readers(self):
        graph = {"Syntax": {"imports": []}, "Definitions": {"imports": []},
                 "Client": {"imports": ["Definitions"]}}
        for flag in ("--add-meta-import=Syntax", "--add-all-import=Syntax", "--add-meta-all-import=Syntax",
                     "--add-import=Syntax",
                     "--add-public-import=Syntax", "--add-public-meta-import=Syntax"):
            with self.subTest(flag=flag):
                order, needs, last = stacked_order(graph, ["Client", "Definitions", "Syntax"],
                                                   {"Definitions": [flag]})
                self.assertEqual(order, ["Syntax", "Definitions", "Client"])
                self.assertEqual(needs["Client"], ["Definitions", "Syntax"])
                self.assertEqual(last["Syntax"], order.index("Client"))

    def test_promoted_private_theorem_preserves_axioms_and_computational_data(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            name = "Fixture.Contract"
            proof_name = "Fixture.nonnegative"

            def compile_probe(label, proof, value, *, modular):
                header = "module\n@[expose] public section\n" if modular else ""
                access = "" if modular else "private "
                source = (f"{header}namespace Fixture\n"
                          f"{access}theorem nonnegative (n : Nat) : 0 ≤ n := {proof}\n"
                          f"def checkedValue : {{n : Nat // 0 ≤ n}} := ⟨{value}, nonnegative {value}⟩\n"
                          "end Fixture\n")
                setup = root / (label + ".setup.json")
                setup.write_text(json.dumps(dict(name=name, isModule=modular, importArts={},
                                                 options={}, plugins=[], dynlibs=[])))
                artifact = root / (label + ".olean")
                subprocess.run(["lean", "-j1", "--setup", setup, "-o", artifact, "--stdin"],
                               cwd=PACKAGE, input=source.encode(), check=True, capture_output=True)
                parts = [str(artifact.with_suffix(suffix)) for suffix in
                         (".olean", ".olean.server", ".olean.private") if artifact.with_suffix(suffix).is_file()]
                mapping = root / (label + ".json")
                mapping.write_text(json.dumps({name: [parts, []]}))
                return artifact, mapping

            baseline, original = compile_probe("original", "Nat.zero_le n", 7, modular=False)
            equivalent = "Nat.le_trans (Nat.zero_le 0) (Nat.zero_le n)"
            _, good = compile_probe("transported", equivalent, 7, modular=True)
            _, stronger = compile_probe("changedAxiom",
                                        "Classical.choice (show Nonempty (0 ≤ n) from ⟨Nat.zero_le n⟩)",
                                        7, modular=True)
            _, changed = compile_probe("changedData", equivalent, 8, modular=True)

            def compare(mapping):
                return subprocess.run(
                    ["lean", "-j1", "--run", TOOLS/"check_lean_export_types.lean", "--import-map", mapping,
                     "--baseline-import-map", original, name, baseline, "--values", "--binders", "--exact-private",
                     "--local-exports", "--exported-imports", "--promote-private-theorem="+proof_name],
                    cwd=PACKAGE, text=True, capture_output=True)

            result = compare(good)
            self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
            result = compare(stronger)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Changed axiom footprint", result.stdout+result.stderr)
            result = compare(changed)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Changed definition Fixture.checkedValue", result.stdout+result.stderr)

    def test_relocated_private_definition_requires_kernel_equality(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            module = "Fixture.Contract"
            core = module + ".Core"

            def compile_probe(label, name, source, imports):
                setup = root / (label + ".setup.json")
                setup.write_text(json.dumps(dict(name=name, isModule=source.startswith("module"),
                                                 importArts=imports, options={}, plugins=[], dynlibs=[])))
                artifact = root / (label + ".olean")
                subprocess.run(["lean", "-j1", "--setup", setup, "-o", artifact, "--stdin"],
                               cwd=PACKAGE, input=source.encode(), check=True, capture_output=True)
                parts = [str(artifact.with_suffix(suffix)) for suffix in
                         (".olean", ".olean.server", ".olean.private") if artifact.with_suffix(suffix).is_file()]
                return artifact, [parts, []]

            def source(body):
                return ("namespace Fixture\n"
                        f"private def count (n : Nat) : Nat := {body}\n"
                        "def computed (n : Nat) : Nat := count n\n"
                        "end Fixture\n")

            baseline, _ = compile_probe("original", module, source("n + 0"), {})
            for label, body, valid in (("equal", "n", True), ("different", "n + 1", False)):
                with self.subTest(label=label):
                    _, compiled_core = compile_probe(label + "-core", core, "module\npublic section\n" +
                                                     source(body), {})
                    imports = {core: compiled_core}
                    _, compiled_facade = compile_probe(label + "-facade", module,
                                                       f"module\npublic import {core}\n", imports)
                    mapping = root / (label + ".json")
                    mapping.write_text(json.dumps({**imports, module: compiled_facade}))
                    result = subprocess.run(
                        ["lean", "-j1", "--run", TOOLS/"check_lean_export_types.lean", "--import-map", mapping,
                         module, baseline, "--values", "--binders", "--exact-private",
                         "--relocated-private-scope="+core, "--recheck-definition=_private.Fixture.Contract.0.Fixture.count"],
                        cwd=PACKAGE, text=True, capture_output=True)
                    if valid:
                        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    else:
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("Changed local definition", result.stdout+result.stderr)

    def test_stacked_readers_use_the_checked_provider_bytes(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            subprocess.run(["git", "init", "-q", root], check=True)
            (root / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text('name = "stack"\n[[lean_lib]]\nname = "Fixture"\n')
            directory = root / "Fixture"
            directory.mkdir()
            sources = {"Provider": "def answer : Nat := 7\n",
                       "SecondProvider": "def alternate : Nat := 8\n",
                       "Reader": ("import Fixture.Provider\nimport Fixture.SecondProvider\n"
                                  "theorem read_answer : answer = 7 ∧ alternate = 8 := ⟨rfl, rfl⟩\n"),
                       "End": "import Fixture.Reader\ntheorem end_answer : answer = 7 := read_answer.1\n"}
            for name, body in sources.items():
                (directory / (name + ".lean")).write_text(body)
            subprocess.run(["lake", "build", "Fixture.End"], cwd=root, check=True, capture_output=True)
            names = ["Fixture." + k for k in sources]
            namefile = root / "selection"
            namefile.write_text("\n".join(reversed(names)) + "\n")
            req = root / "graph-request"
            path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True).strip()
            req.write_text(json.dumps(dict(roots=[names[-1]], searchPath=path, sources=[], sourceOnly=[])))
            graph = root / "graph"
            graph.write_bytes(subprocess.check_output(
                ["lake", "env", "lean", "--run", TOOLS/"lean_import_graph.lean", "--request", req], cwd=root))
            compiled = {r["name"]: Path(r["object"]) for r in json.loads(graph.read_bytes())}
            baseline = root / "baseline"
            rows = [[n, sha256((directory/(k+".lean")).read_bytes()).hexdigest(),
                     compiled[n].with_suffix(".olean.hash").read_text().strip(),
                     json.loads(compiled[n].with_suffix(".trace").read_bytes())["depHash"]]
                    for n, k in zip(names, sources, strict=True)]
            baseline.write_text(json.dumps(dict(fields=["module", "source_sha256", "olean_lake_hash", "depHash"],
                                                modules=rows)))
            command = ["lake", "env", "python3", TOOLS/"check_lean_module_patch.py", "--package", root,
                       "--baseline", baseline, "--graph", graph, "--names", namefile, "--stacked", "--survey"]
            rejected = root / "rejected"
            policy = root / "policy"
            policy.write_text(json.dumps({names[0]: []}))
            subprocess.run([*command, "--output", rejected, "--policy", policy], cwd=root, check=True, capture_output=True)
            bad = {r["module"]: r["status"] for row in (rejected/"results.jsonl").read_text().splitlines()
                   if (r := json.loads(row))}
            self.assertEqual([bad[name] for name in names],
                             ["footprint_or_visibility_changed", "api_checked",
                              "unavailable_proposed_provider", "unavailable_proposed_provider"])
            report = root / "accepted"
            subprocess.run([*command, "--output", report, "--retain-artifacts", "--stream-proposals", "--jobs", "2"],
                           cwd=root, check=True, capture_output=True)
            by_name = {r["module"]: r for row in (report/"results.jsonl").read_text().splitlines()
                       if (r := json.loads(row))}
            self.assertEqual(by_name.keys(), set(names))
            checked = [by_name[name] for name in names]
            self.assertEqual([r["status"] for r in checked], ["api_checked"] * len(names))
            for row in checked:
                artifacts = row["checked_artifacts"]
                self.assertTrue(any(name.endswith(".olean") for name in artifacts))
                self.assertTrue(all(sha256((report/name).read_bytes()).hexdigest() == digest
                                    for name, digest in artifacts.items()))
            self.assertEqual(checked[-1]["proposed_providers"],
                             {r["module"]: r["candidate_sha256"] for r in checked[:-1]})
            with self.assertRaisesRegex(ValueError, "select the checked proposal"):
                apply_wave(root, [report], [names[-1]], True)
            apply_wave(root, [report], names, True)
            installed = json.loads(subprocess.check_output(
                ["lake", "env", "lean", "--deps-json", *(directory / (name + ".lean") for name in sources)],
                cwd=root,
            ))["imports"]
            for row, header in zip(checked, installed, strict=True):
                self.assertEqual(row["candidate_imports"],
                                 [edge["module"] for edge in header["result"]["imports"]])
            subprocess.run(["lake", "build", "Fixture.End"], cwd=root, check=True, capture_output=True)
            subprocess.run(["lake", "--no-build", "build", "Fixture.End"], cwd=root, check=True, capture_output=True)

    def test_only_the_indexed_formatter_changes_and_class_order_is_preserved(self):
        source = ("namespace Demo\r\ninductive Node where | leaf\r\n"
                  "  deriving Inhabited, Repr, DecidableEq\r\nend Demo\r\n")
        column = source.splitlines()[2].index("Repr")
        rows = [dict(decl_kind="induct", decl_name="Demo.Node", start_line=2, end_line=3, sel_start_line=2),
                dict(decl_kind="def", decl_name="Demo.instReprNode.repr", is_exposed=True,
                     sel_start_line=3, sel_end_line=3, sel_start_col=column, sel_end_col=column + 4)]
        proposal = preserve_formatters(source, rows, ["Demo.Node"])
        self.assertIn("  deriving Inhabited\r\nderive_exposed_repr _root_.Demo.Node\r\n"
                      "deriving instance DecidableEq for _root_.Demo.Node\r\n", proposal)
        with self.assertRaisesRegex(ValueError, "no source-local formatter"):
            preserve_formatters(source, rows, ["Demo.Other"])
        with self.assertRaisesRegex(ValueError, "no source-local formatter"):
            preserve_formatters(source.replace("Repr,", "BEq,"), rows, ["Demo.Node"])
        table = dict(decl_name="Demo.Node.ofNat", decl_kind="def", is_exposed=True, sel_start_line=None)
        inverse = dict(decl_name="Demo.Node.ofNat_ctorIdx", decl_kind="theorem", sel_start_line=None)
        public_table, imports = plan_formatters(source, [*rows, table, inverse])
        self.assertIn("derive_exposed_repr _root_.Demo.Node\r\nderive_enum_index _root_.Demo.Node", public_table)
        self.assertIn(ENUM_HELPER, imports)
        self.assertEqual(preserve_formatters(source, [*rows, table]), proposal)

    def test_partial_formatter_exposes_only_its_observed_matcher(self):
        source = "inductive Tree where\n  | branch : List Tree → Tree\nderiving Repr\n"
        rows = [dict(decl_kind="induct", decl_name="Tree", start_line=1, end_line=3, sel_start_line=1),
                dict(decl_kind="opaque", decl_name="instReprTree.repr", is_exposed=False,
                     sel_start_line=3, sel_end_line=3, sel_start_col=9, sel_end_col=13)]
        matcher = dict(decl_kind="def", decl_name="instReprTree.repr.match_1",
                       is_exposed=True, sel_start_line=None)
        proposal, imports = plan_formatters(source, [*rows, matcher], ["Tree"])
        self.assertIn("\nderive_repr_matchers _root_.Tree\n", proposal)
        self.assertEqual(imports, [HELPER])
        with self.assertRaisesRegex(ValueError, "no source-local formatter"):
            plan_formatters(source, [*rows, {**matcher, "is_exposed": False}], ["Tree"])

    def test_trial_provider_uses_original_world_for_axiom_comparison(self):
        with TemporaryDirectory() as directory:
            package = Path(directory)
            (package / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (package / "lakefile.toml").write_text('name = "probe"\n[[lean_lib]]\nname = "Fixture"\n')
            sources = package / "Fixture"
            sources.mkdir()
            provider = "Fixture.Provider"
            client = "Fixture.Client"
            (sources / "Provider.lean").write_text("theorem support : True = True := rfl\n")
            source = sources / "Client.lean"
            source.write_text("import Fixture.Provider\ntheorem claim : True = True := support\n"
                              "theorem direct (n : Nat) : n = n := rfl\n"
                              "theorem fewer : True := Classical.choice ⟨True.intro⟩\n")
            subprocess.run(["lake", "build", "+" + client + ":olean"], cwd=package, capture_output=True, check=True)
            path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=package, text=True).strip()
            request = package / "request.json"
            request.write_text(json.dumps(dict(searchPath=path, roots=[client], sourceOnly=[], sources=[])))
            raw = subprocess.check_output(["lake", "env", "lean", "--run", TOOLS/"lean_import_graph.lean",
                                           "--request", request], cwd=package)
            graph = {r["name"]: r for r in json.loads(raw)}
            marker = Path(graph[client]["object"]).with_suffix(".olean.hash")
            trace = Path(graph[client]["object"]).with_suffix(".trace")
            dep_hash = json.loads(trace.read_bytes())["depHash"]
            release = [client, sha256(source.read_bytes()).hexdigest(), marker.read_text().strip(), dep_hash]
            old_marker = Path(graph[provider]["object"]).with_suffix(".olean.hash")
            providers = {provider: [provider, "", old_marker.read_text().strip()]}

            snapshot = package / "setups.sqlite"
            built = package / ".lake/build"
            live = built / "ir/Fixture/Client.setup.json"
            pack_setups(built, snapshot)
            for label, proof, expected in [("same", "rfl", "api_checked"),
                                           ("changed", "propext Iff.rfl", "footprint_or_visibility_changed")]:
                with self.subTest(label=label):
                    root = package / label
                    location = root / "Fixture/Provider.lean"
                    location.parent.mkdir(parents=True)
                    location.write_text(f"module\npublic theorem support : True = True := {proof}\n")
                    obj = location.with_suffix(".olean")
                    subprocess.run(["lean", "--root", root, "-o", obj, location], cwd=package, check=True)
                    proposed = dict(graph)
                    proposed[provider] = dict(graph[provider], object=str(obj), moduleSystem=True)
                    result = trial(package, package, graph, client, release, root, TOOLS, ["--expose"], proposed,
                                   providers)
                    self.assertEqual(result["status"], expected, (root / (client + ".log")).read_text())
                    self.assertEqual(result["lake_dep_hash"], dep_hash)
                    saved = live.rename(package / "client.json")
                    try:
                        args = (package, package, graph, client, release, root, TOOLS, ["--expose"], proposed, providers)
                        self.assertEqual(trial(*args)["status"], "missing_lake_setup")
                        packed = trial(*args, setup_store=snapshot)
                        self.assertEqual(packed.pop("archived_setup_sha256"), sha256(saved.read_bytes()).hexdigest())
                        self.assertEqual(packed, result)
                        self.assertFalse(live.exists())
                    finally:
                        saved.rename(live)
                    if label == "same":
                        stale = [*release[:3], "old-inputs"]
                        self.assertEqual(trial(package, package, graph, client, stale, root, TOOLS, ["--expose"],
                                               proposed, providers), {"status": "baseline_inputs_changed"})
                        proposals = root / "proposals"
                        edited = proposals / "Fixture/Client.lean"
                        edited.parent.mkdir(parents=True)
                        code = ("module\npublic import Fixture.Provider\npublic theorem claim : True = True := support\n"
                                "public theorem direct (n : Nat) : n = n := rfl\n"
                                "public theorem fewer : True := Classical.choice ⟨True.intro⟩\n")
                        for text, status in [(code, "api_checked"),
                                             (code.replace("public import", "import"), "changed_proposal_header"),
                                             (code + "private axiom extra : False\n", "new_axiom_or_placeholder"),
                                             (code.replace("n = n := rfl", "n = n := Eq.symm (Eq.refl n)"),
                                              "footprint_or_visibility_changed"),
                                             (code.replace("Classical.choice ⟨True.intro⟩", "True.intro"),
                                              "axioms_reduced")]:
                            if status in {"api_checked", "changed_proposal_header"}:
                                source_options = {"proposal_source": text.encode(), "stream_proposals": True}
                            else:
                                edited.write_text(text)
                                source_options = {"proposal_dir": proposals}
                            audited = trial(package, package, graph, client, release, root, TOOLS, ["--expose"],
                                            proposed, providers, **source_options)
                            self.assertEqual(audited["status"], status, (root / (client + ".log")).read_text())
                            if status == "axioms_reduced":
                                self.assertEqual(audited["removed_axioms"], {"fewer": ["Classical.choice"]})
            old_marker.write_text("0000000000000000\n")
            refused = trial(package, package, graph, client, release, root, TOOLS, ["--expose"], proposed, providers)
            self.assertEqual(refused, {"status": "baseline_artifact_displaced", "provider": provider})

    def test_relocated_definition_requires_a_public_import(self):
        with TemporaryDirectory() as directory:
            package = Path(directory)
            (package / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (package / "lakefile.toml").write_text('name = "probe"\n[[lean_lib]]\nname = "Fixture"\n')
            modules = package / "Fixture"
            modules.mkdir()
            client, provider = "Fixture.Client", "Fixture.Provider"
            source = modules / "Client.lean"
            source.write_text("def identity (n : Nat) : Nat := n\n")
            (modules / "Provider.lean").write_text("module\n@[expose] public def identity (n : Nat) : Nat := n\n")
            subprocess.run(["lake", "build", f"+{client}:olean", f"+{provider}:olean"],
                           cwd=package, capture_output=True, check=True)
            search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=package, text=True)
            request = package / "request.json"
            request.write_text(json.dumps(dict(searchPath=search.strip(), roots=[client, provider],
                                               sourceOnly=[], sources=[])))
            graph = {row["name"]: row for row in json.loads(subprocess.check_output(
                ["lake", "env", "lean", "--run", TOOLS/"lean_import_graph.lean", "--request", request],
                cwd=package))}
            marker = Path(graph[client]["object"]).with_suffix(".olean.hash")
            release = [client, sha256(source.read_bytes()).hexdigest(), marker.read_text().strip()]
            proposed = package / "proposals"
            edited = proposed / "Fixture/Client.lean"
            edited.parent.mkdir(parents=True)
            for mode, option, status in (
                ("public import", "--add-public-import=", "api_checked"),
                ("import", "--add-import=", "footprint_or_visibility_changed"),
                ("import all", "--add-all-import=", "footprint_or_visibility_changed"),
            ):
                with self.subTest(mode=mode):
                    edited.write_text(f"module\n{mode} {provider}\n")
                    result = trial(package, package, graph, client, release, package, TOOLS,
                                   [option + provider], proposal_dir=proposed)
                    self.assertEqual(result["status"], status, (package/(client + ".log")).read_text())
                    if status == "api_checked":
                        self.assertEqual(result["observed_reexports"], {"identity": provider})

    def test_parser_preserves_comments_order_and_import_modifiers(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", root], check=True)
            p = root / "Sources" / "Example.lean"
            p.parent.mkdir()
            p.write_text("/- δοκιμή -/\nimport Init.Core -- critical notation\nimport Lean\n"
                         "/-! # Example -/\ndef αβ := 1\n")
            def generate(*args):
                return subprocess.run(["lake", "env", "lean", "--run", TOOLS/"plan_lean_module.lean",
                                       *args, p], cwd=PACKAGE, capture_output=True, text=True)
            generated = generate("--meta-import=Lean", "--internal-import=Init.Core", "--all-import=Lean")
            self.assertEqual(generated.returncode, 0, generated.stderr)
            self.assertEqual(generated.stdout, "/- δοκιμή -/\nmodule\n\nimport Init.Core -- critical notation\n"
                             "public import Lean\npublic meta import Lean\nimport all Lean\n/-! # Example -/\n\npublic section\ndef αβ := 1\n")
            self.assertNotEqual(generate("--meta-import=Missing").returncode, 0)
            extra = generate("--add-meta-import=Lean.Elab.Command")
            self.assertEqual(extra.returncode, 0, extra.stderr)
            self.assertIn("module\n\nmeta import Lean.Elab.Command\npublic import Init.Core", extra.stdout)
            self.assertNotEqual(generate("--add-meta-import=Lean").returncode, 0)
            self.assertNotEqual(generate("--add-meta-import=Foo\nopen Bar").returncode, 0)
            batched = generate("--json", "--expose", p)
            self.assertEqual(batched.returncode, 0, batched.stderr)
            self.assertEqual([json.loads(line) for line in batched.stdout.splitlines()],
                             [{"path": str(p), "source": generate("--expose").stdout}] * 2)
            self.assertNotEqual(generate("--json", "--patch").returncode, 0)
            private = generate("--add-all-import=Lean.Level")
            self.assertEqual(private.returncode, 0, private.stderr)
            self.assertIn("module\n\nimport all Lean.Level\npublic import Init.Core", private.stdout)
            self.assertNotEqual(generate("--add-all-import=Lean").returncode, 0)
            self.assertNotEqual(generate("--add-all-import=Foo\nimport Bar").returncode, 0)
            private_meta = generate("--add-meta-all-import=Lean.Level")
            self.assertEqual(private_meta.returncode, 0, private_meta.stderr)
            self.assertIn("module\n\nmeta import all Lean.Level\npublic import Init.Core", private_meta.stdout)
            self.assertNotEqual(generate("--add-meta-all-import=Lean").returncode, 0)
            internal = generate("--add-import=Lean.Level")
            self.assertEqual(internal.returncode, 0, internal.stderr)
            self.assertIn("module\n\nimport Lean.Level\npublic import Init.Core", internal.stdout)
            self.assertNotEqual(generate("--add-import=Lean").returncode, 0)
            self.assertNotEqual(generate("--add-import=Foo\nimport Bar").returncode, 0)
            public = generate("--add-public-import=Lean.Level")
            self.assertEqual(public.returncode, 0, public.stderr)
            self.assertIn("module\n\npublic import Lean.Level\npublic import Init.Core", public.stdout)
            self.assertNotEqual(generate("--add-public-import=Lean").returncode, 0)
            self.assertNotEqual(generate("--add-public-import=Foo\nimport Bar").returncode, 0)
            both_phases = generate("--add-public-import=Lean.Level", "--add-public-meta-import=Lean.Level")
            self.assertEqual(both_phases.returncode, 0, both_phases.stderr)
            self.assertIn("public import Lean.Level\npublic meta import Lean.Level\n", both_phases.stdout)
            self.assertNotEqual(generate("--add-public-meta-import=Lean").returncode, 0)
            self.assertNotEqual(generate("--add-public-meta-import=Foo\nimport Bar").returncode, 0)
            patch = generate("--patch", "--expose")
            self.assertEqual(patch.returncode, 0, patch.stderr)
            self.assertTrue(patch.stdout.startswith("--- a/Sources/Example.lean\n+++ b/Sources/Example.lean\n"))
            self.assertNotIn(str(p.parent), patch.stdout)
            self.assertIn("+module", patch.stdout)
            self.assertIn("+@[expose] public section", patch.stdout)
            self.assertFalse(p.read_text().startswith("module"))

            p.write_text(generated.stdout)
            self.assertEqual(generate().stdout, generated.stdout)
            hdr = subprocess.check_output(["lake", "env", "lean", "--deps-json", p], cwd=PACKAGE)
            row = json.loads(hdr)["imports"][0]
            self.assertFalse(row["errors"])
            a, reexport, meta, b = row["result"]["imports"][-4:]
            self.assertTrue(meta["isMeta"] and meta["isExported"])
            self.assertTrue(reexport["isExported"])
            self.assertFalse(a["isExported"])
            self.assertEqual((b["isMeta"], b["importAll"], b["isExported"]), (False, True, False))
            p.write_text("import Init.Core\n/-! Public imports only. -/\n")
            aggregate = generate("--expose")
            self.assertEqual(aggregate.returncode, 0, aggregate.stderr)
            self.assertNotIn("section", aggregate.stdout)
            self.assertIn("public import Init.Core", aggregate.stdout)

            p.write_text("-- Empty module marker.\n")
            empty = generate("--expose")
            self.assertEqual(empty.returncode, 0, empty.stderr)
            self.assertEqual(empty.stdout, "-- Empty module marker.\nmodule\n")

    def test_diamond_and_external_legacy_barrier(self):
        def row(n, imports, modular):
            return dict(name=n, imports=imports, moduleSystem=modular, object=f"/p/{n.split('.')[0]}/.lake/{n}.olean")
        rows = [row("Math", [], True), row("Port", [], False), row("A", ["Math", "Math"], False),
                row("B", ["A"], False), row("C", ["A"], False), row("D", ["B", "C"], False),
                row("E", ["A", "Port"], False)]
        ranked, blocked = rank(rows, set("ABCDE"), {"A": 1, "B": 4, "D": 3})
        self.assertEqual(ranked["A"]["direct_unlocks"], 2)
        self.assertEqual(ranked["A"]["measured_path_seconds"], 8)
        self.assertEqual(ranked["D"]["wave"], 2)
        self.assertEqual(blocked["E"], {"Port"})
        with self.assertRaisesRegex(ValueError, "incomplete"):
            rank(rows[1:], set("ABCDE"), {})
        with self.assertRaisesRegex(ValueError, "duplicate"):
            rank(rows + [rows[0]], set("ABCDE"), {})

    def test_stacked_selection_charges_shared_providers_once(self):
        graph = [{"name": n, "imports": deps, "moduleSystem": n == "Init", "object": n + ".olean"}
                 for n, deps in [("Init", []), ("A", ["Init"]), ("B", ["A"]), ("C", ["A"]), ("D", ["B", "C"])]]
        ranking, _ = rank(graph, set("ABCD"), {"D": 10})
        sizes = {n: (100, weight) for n, weight in zip("ABCD", [4, 3, 2, 1])}
        def choose(excluded=(), **options):
            rows, cost = select_stacked(graph, ranking, sizes, set(excluded), wave=2, limit=4, **options)
            return [r["module"] for r in rows], cost
        self.assertEqual(choose(max_object_bytes=10), (list("ABCD"), 10))
        self.assertEqual(choose(max_object_bytes=9), (list("ABC"), 9))
        self.assertEqual(choose(["B"]), (["A", "C"], 6))
        self.assertEqual(choose(max_prerequisites=0), (["A"], 4))
        self.assertEqual(choose(max_source_bytes=99), ([], 0))


if __name__ == "__main__":
    unittest.main()
