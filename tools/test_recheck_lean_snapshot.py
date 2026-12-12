from contextlib import contextmanager, redirect_stderr
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from freeze_lean_imports import (compiled_export_interfaces, export_forwarder_fingerprints,
                                 import_graph, import_only_fingerprints, literal_elaboration_inputs,
                                 main as capture_snapshot, repair_source_inputs, stamp)
from lean_lake_trace import (_lake_target_outputs, fresh_module_dependencies, fresh_olean_paths,
                             lake_dependency_statuses)
from recheck_lean_snapshot import (check_streamed_header, equivalent_reference_imports, hold_reference_imports,
                                   load_reader_checkpoint, plan, plan_unchanged_sources, recheck as check_snapshot,
                                   seal_displaced_reference_imports)


TOOLS = Path(__file__).resolve().parent


class SnapshotRecheckTest(unittest.TestCase):
    def test_reader_checkpoint_verifies_all_artifact_facets(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            objects = root / "objects"
            objects.mkdir()
            artifact = objects / "Reader.olean"
            artifact.write_bytes(b"checked product")
            capture = json.dumps({"source_only_modules": ["Reader"]}).encode()
            capture_hash = sha256(capture).hexdigest()
            receipt = json.dumps({"snapshotSha256": capture_hash, "providers": {},
                                  "readerStatus": {"Reader": {"status": "passed"}}}).encode()
            (root / "manifest.json").write_bytes(capture)
            (root / "result.json").write_bytes(receipt)
            (root / "verified.json").write_text(json.dumps({
                "manifestSha256": capture_hash, "receiptSha256": sha256(receipt).hexdigest(),
                "parts": {"Reader": {artifact.name: sha256(artifact.read_bytes()).hexdigest()}},
            }))
            self.assertEqual(load_reader_checkpoint(root)[2], {"Reader": artifact})
            extra = artifact.with_suffix(".ir")
            extra.write_bytes(b"unexpected runtime artifact")
            with self.assertRaisesRegex(ValueError, "facets differ"):
                load_reader_checkpoint(root)
            extra.unlink()
            artifact.write_bytes(b"modified product")
            with self.assertRaisesRegex(ValueError, "artifact changed"):
                load_reader_checkpoint(root)

    def test_import_only_gate_distinguishes_comments_commands_and_source_changes(self):
        with TemporaryDirectory() as work:
            path = Path(work) / "Aggregate.lean"
            original = b"module\npublic import Init\n/-! Notes /- nested -/ -/\n-- end\n"
            path.write_bytes(original)
            self.assertEqual(import_only_fingerprints([path]), {path: sha256(original).hexdigest()})
            path.write_bytes(original + b"example : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "commands after the import header"):
                import_only_fingerprints([path])
            other = path.with_name("OtherAggregate.lean")
            other.write_bytes(original)
            self.assertEqual(import_only_fingerprints([path, other], require_all=False),
                             {other: sha256(original).hexdigest()})
            path.write_bytes(original)

            def changed(_):
                path.write_bytes(original + b"example : True := trivial\n")
                return "[0]"

            with patch("freeze_lean_imports.run_text", side_effect=changed):
                with self.assertRaisesRegex(ValueError, "source changed during aggregate classification"):
                    import_only_fingerprints([path], require_all=False)

    def test_export_forwarder_gate_detects_alias_changes_and_stale_artifacts(self):
        toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean, lake = toolchain / "bin/lean", toolchain / "bin/lake"
        with TemporaryDirectory() as work, patch.dict(os.environ, {"LEAN_PATH": ""}):
            root = Path(work)
            (root / "lakefile.toml").write_text('name = "exports"\n[[lean_lib]]\nname = "Forwarder"\n')
            source = root / "Forwarder.lean"
            obj = root / ".lake/build/lib/lean/Forwarder.olean"
            program = "import Init\n/-! Fixture. -/\nnamespace Forwarded\nexport Nat ({})\nend Forwarded\n"
            source.write_text(program.format("succ"))
            expected_source_hash = sha256(source.read_bytes()).hexdigest()
            self.assertEqual(export_forwarder_fingerprints([source], lean), {source: expected_source_hash})
            subprocess.check_output([lake, "build", "Forwarder"], cwd=root, stderr=subprocess.STDOUT)
            old = compiled_export_interfaces({source: obj}, lean)[source]["aliases"]
            self.assertEqual(old, [[{"str": [{"str": [None, "Forwarded"]}, "succ"]},
                                    {"str": [{"str": [None, "Nat"]}, "succ"]}]])
            source.write_text(program.format("zero"))
            with self.assertRaisesRegex(ValueError, "no matching Lake source input"):
                compiled_export_interfaces({source: obj}, lean)
            subprocess.check_output([lake, "build", "Forwarder"], cwd=root, stderr=subprocess.STDOUT)
            self.assertNotEqual(compiled_export_interfaces({source: obj}, lean)[source]["aliases"], old)
            source.write_text(program.format("zero") + "theorem extra : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "outside the export-forwarder scope"):
                export_forwarder_fingerprints([source], lean)
            other = root / "Other.lean"
            other.write_text(program.format("zero"))
            self.assertEqual(export_forwarder_fingerprints([source, other], lean, require_all=False),
                             {other: sha256(other.read_bytes()).hexdigest()})

    def test_batch_freshness_retains_siblings_of_a_stale_target(self):
        with TemporaryDirectory() as work, patch.dict(os.environ, {"LEAN_PATH": ""}):
            root = Path(work)
            (root / "lean-toolchain").write_bytes((TOOLS.parent / "lean/mettapedia/lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text('name = "batch"\n[[lean_lib]]\nname = "Fixture"\n')
            package = root / "Fixture"
            package.mkdir()
            names = ["Fixture.A", "Fixture.B", "Fixture.C"]
            for character in "ABC":
                (package / f"{character}.lean").write_text(f"def value{character} : Nat := 1\n")
            subprocess.check_output(["lake", "build", *[f"+{name}:olean" for name in names]],
                                    cwd=root, stderr=subprocess.STDOUT)
            expected = {name: root / ".lake/build/lib/lean/Fixture" / f"{name[-1]}.olean" for name in names}
            self.assertEqual(fresh_olean_paths(root, names), expected)
            (package / "B.lean").write_text("def valueB : Nat := 2\n")
            selected = [names[0], "Fixture.Missing", names[1], names[2]]
            self.assertEqual(fresh_olean_paths(root, selected), {name: expected[name] for name in names[::2]})
            prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip())
            if (prefix / "lib/lean/libLake_shared.so").is_file():
                outputs = _lake_target_outputs(root, selected, "olean")
                self.assertIsNotNone(outputs)
                self.assertEqual([(root / json.loads(value)).resolve() if value is not None else None
                                  for value in outputs], [expected[names[0]], None, None, expected[names[2]]])

    def test_dependency_freshness_allows_unbuilt_readers_and_checks_changed_imports(self):
        with TemporaryDirectory() as work, patch.dict(os.environ, {"LEAN_PATH": ""}):
            root = Path(work)
            (root / "lean-toolchain").write_bytes((TOOLS.parent / "lean/mettapedia/lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text('name = "inputs"\n[[lean_lib]]\nname = "Fixture"\n')
            package = root / "Fixture"
            package.mkdir()
            provider = package / "Provider.lean"
            reader = package / "Reader.lean"
            provider.write_text("module\npublic def value : Nat := 1\n")
            reader.write_text("module\nimport Fixture.Provider\ndef copy : Nat := value\n")
            name = "Fixture.Reader"
            subprocess.check_output(["lake", "build", "+Fixture.Provider:olean"],
                                    cwd=root, stderr=subprocess.STDOUT)
            self.assertEqual(fresh_olean_paths(root, [name]), {})
            self.assertEqual(fresh_module_dependencies(root, [name]), {name})
            self.assertFalse((root / ".lake/build/lib/lean/Fixture/Reader.olean").exists())
            provider.write_text("module\npublic def value : Nat := 2\n")
            sibling = "Fixture.Sibling"
            (package / "Sibling.lean").write_text("module\nexample : True := trivial\n")
            self.assertEqual(fresh_module_dependencies(root, [name, sibling]), {sibling})
            prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip())
            if (prefix / "lib/lean/libLake_shared.so").is_file():
                self.assertEqual(lake_dependency_statuses(root, [name, sibling]), [False, True])

            provider.write_text("module\npublic meta def value : Nat := 7\n")
            reader.write_text("module\nmeta import Fixture.Provider\n#eval value\n")
            subprocess.check_output(["lake", "build", "+Fixture.Provider:leanArts"],
                                    cwd=root, stderr=subprocess.STDOUT)
            self.assertEqual(fresh_module_dependencies(root, [name]), {name})
            (root / ".lake/build/lib/lean/Fixture/Provider.ir").unlink()
            self.assertEqual(fresh_module_dependencies(root, [name]), set())

    def test_launcher_refusal_preserves_completed_checks_and_stops_queue(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory() as temporary, patch.dict(os.environ, {"LEAN_PATH": ""}):
            root = Path(temporary)
            names = ("Completed", "Refused", "Waiting")
            paths = [root / f"{name}.lean" for name in names]
            for path in paths:
                path.write_text("example : 1 = 1 := rfl\n")
            snapshot, out = root / "snapshot", root / "replay"
            self.assertEqual(capture_snapshot([
                str(snapshot), *map(str, paths), "--lean", str(lean), "--source-root", str(root),
                "--reference-sources", "--reference-imports"]), 0)
            attempted = []

            def refuse(command, **options):
                name = Path(command[command.index("-o") + 1]).stem
                attempted.append(name)
                if name == "Refused":
                    return subprocess.CompletedProcess(command, 75)
                return subprocess.run(command, **options)

            self.assertEqual(check_snapshot(snapshot, out, set(names), None, measure=True,
                                            run_command=refuse, stop_on_returncode=(75,)), 75)
            self.assertEqual(attempted, ["Completed", "Refused"])
            receipt = json.loads((out / "receipt.json").read_bytes())
            self.assertEqual(receipt["stopped"], {"module": "Refused", "returncode": 75})
            self.assertEqual({name: row["status"] for name, row in receipt["results"].items()},
                             dict(zip(names, ("passed", "stopped", "not_run"))))

    def test_source_change_after_compilation_keeps_independent_snapshot_results(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            provider, reader, other = (root / f"{n}.lean" for n in ("Provider", "Reader", "Other"))
            provider.write_text("def witness : Nat := 7\n")
            reader.write_text("import Provider\nexample : witness = 7 := rfl\n")
            other.write_text("example : (3 : Nat) + 4 = 7 := rfl\n")
            snapshot, out = root / "snapshot", root / "replay"
            names = {"Provider", "Reader", "Other"}
            with patch.dict(os.environ, {"LEAN_PATH": ""}):
                self.assertEqual(capture_snapshot([
                    str(snapshot), *map(str, (provider, reader, other)), "--lean", str(lean),
                    "--source-root", str(root), "--repair-source-closure", "--reference-sources",
                    "--reference-imports"]), 0)
                run = subprocess.run
                limits = {"Provider": 1700, "Reader": 1800, "Other": 1900}
                used_limits = {}

                def edit_after_reader(args, **kwargs):
                    if "-o" in args:
                        module = Path(args[args.index("-o") + 1]).stem
                        used_limits[module] = int(args[args.index("-M") + 1])
                    result = run(args, **kwargs)
                    if reader in args and "-o" in args and result.returncode == 0:
                        provider.write_text("def witness : Nat := 8\n")
                    return result

                with patch("recheck_lean_snapshot.subprocess.run", side_effect=edit_after_reader):
                    with self.assertRaisesRegex(ValueError, "referenced source changed during replay: Provider"):
                        check_snapshot(snapshot, out, names, limits.__getitem__, project_imports=True)
            self.assertEqual(used_limits, limits)
            self.assertFalse((out / "receipt.json").exists())
            partial = json.loads((out / "partial-receipt.json").read_bytes())
            self.assertEqual(partial["changed_referenced_sources"], ["Provider"])
            self.assertEqual(partial["results"]["Other"]["status"], "passed")
            for name in ("Provider", "Reader"):
                self.assertEqual(partial["results"][name]["status"], "invalidated")
                self.assertEqual(partial["results"][name]["observed_status"], "passed")

    def test_source_edit_before_dispatch_skips_its_reader_branch(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory() as temporary, patch.dict(os.environ, {"LEAN_PATH": ""}):
            root = Path(temporary)
            provider, reader, consumer, other = (root / f"{n}.lean" for n in
                                                  ("Provider", "Reader", "Consumer", "Other"))
            provider.write_text("def witness : Nat := 7\n")
            reader.write_text("import Provider\ndef copy : Nat := witness\n")
            consumer.write_text("import Reader\nexample : copy = 7 := rfl\n")
            other.write_text("example : (3 : Nat) + 4 = 7 := rfl\n")
            snapshot, out = root / "snapshot", root / "replay"
            paths = [provider, reader, consumer, other]
            self.assertEqual(capture_snapshot([
                str(snapshot), *map(str, paths), "--lean", str(lean), "--source-root", str(root),
                "--repair-source-closure", "--reference-sources", "--reference-imports"]), 0)
            attempted = set()

            def edit_reader_after_provider(command, **options):
                name = Path(command[command.index("-o") + 1]).stem
                attempted.add(name)
                result = subprocess.run(command, **options)
                if name == "Provider" and result.returncode == 0:
                    reader.write_text("import NewProvider\ndef copy : Nat := witness\n")
                return result

            with self.assertRaisesRegex(ValueError, "referenced source changed during replay: Reader"):
                check_snapshot(snapshot, out, {path.stem for path in paths}, None,
                               project_imports=True, run_command=edit_reader_after_provider)
            self.assertEqual(attempted, {"Provider", "Other"})
            receipt = json.loads((out / "partial-receipt.json").read_bytes())
            self.assertEqual(receipt["changed_referenced_sources"], ["Reader"])
            self.assertEqual(receipt["results"]["Reader"]["observed_status"], "not_run")
            self.assertEqual(receipt["results"]["Consumer"]["observed_status"], "blocked")
            self.assertEqual(receipt["results"]["Other"]["status"], "passed")

    def test_streamed_reexport_edit_binds_the_exact_header_position(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "Reader.lean"
            original = "module\nprelude\npublic import A\npublic meta import A\n"
            src.write_text(original)
            header, = json.loads(subprocess.check_output([lean, "--deps-json", src]))["imports"]

            def edit(text, positions):
                return check_streamed_header(lean, "Reader", src, text.encode(), header,
                                             os.environ, private_positions=positions)["result"]["imports"]

            candidate = original.replace("public meta", "meta")
            self.assertEqual([(edge["isExported"], edge["isMeta"]) for edge in edit(candidate, [1])],
                             [(True, False), (False, True)])
            for bad in [original.replace("public import", "import"), candidate.replace("meta ", ""),
                        candidate.replace("meta import A", "meta import B")]:
                with self.assertRaisesRegex(ValueError, "changed its import header"):
                    edit(bad, [1])
            with self.assertRaisesRegex(ValueError, "no public import at position"):
                edit(candidate, [1, 1])

    def test_repair_rechecks_intermediate_on_missing_quoted_provider(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Graph").mkdir()
            objects = root / "lib"
            (objects / "Graph").mkdir(parents=True)
            provider = root / "Graph/Public.Token.lean"
            bridge = root / "Graph/Bridge.lean"
            reader = root / "Graph/Reader.lean"
            provider.write_text("module\n@[expose] public def value := 1\n")
            bridge.write_text("module\npublic import Graph.«Public.Token»\n@[expose] public def result := value + 1\n")
            reader.write_text("module\nimport Graph.Bridge\nexample : result = 4 := rfl\n")
            with patch.dict(os.environ, {"LEAN_PATH": str(objects)}):
                for src in (provider, bridge):
                    obj = objects / src.relative_to(root).with_suffix(".olean")
                    subprocess.run([lean, "--root", root, "-o", obj, src], check=True)
                (objects / "Graph/Public.Token.olean").unlink()
                provider.write_text("module\n@[expose] public def value := 3\n")
                options = [str(reader), "--lean", str(lean), "--source-root", str(root),
                           "--reference-sources", "--reference-imports", "--repair-source-closure"]
                snapshot = root / "captured"
                self.assertEqual(capture_snapshot([str(snapshot), *options]), 0)
                manifest = json.loads((snapshot / "snapshot.json").read_bytes())
                names = {"Graph.Reader", "Graph.Bridge", "Graph.«Public.Token»"}
                self.assertEqual(set(manifest["source_only_modules"]), names)
                self.assertEqual(check_snapshot(snapshot, root / "checked", names, 1800, project_imports=True), 0)
                provider.unlink()
                with redirect_stderr(StringIO()) as errors:
                    self.assertEqual(capture_snapshot([str(root / "absent"), *options]), 1)
                self.assertIn("Graph.«Public.Token» in the supplied source root", errors.getvalue())
                self.assertFalse((root / "absent").exists())

    def test_repair_rejects_an_override_that_disappears_during_capture(self):
        observed = {"modules": [], "missing": ["Provider"]}
        with patch("freeze_lean_imports.read_import_graph", return_value=observed):
            with self.assertRaisesRegex(ValueError, "unavailable compiled inputs: Provider"):
                repair_source_inputs("lean", TOOLS / "lean_import_graph.lean",
                                     {"Reader": Path("Reader.lean")}, Path("."), {},
                                     object_overrides={"Provider": Path("Provider.olean")})

    def test_source_repair_can_cross_package_roots_and_refuses_duplicate_providers(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory() as work, patch.dict(os.environ, {"LEAN_PATH": ""}):
            root = Path(work)
            primary, dependency = root / "primary", root / "dependency"
            reader = primary / "Client/Reader.lean"
            provider = dependency / "Owned/Provider.lean"
            reader.parent.mkdir(parents=True)
            provider.parent.mkdir(parents=True)
            reader.write_text("import Owned.Provider\nexample : witness = 7 := rfl\n")
            provider.write_text("def witness : Nat := 7\n")
            options = [str(reader), "--lean", str(lean), "--source-root", str(primary),
                       "--additional-source-root", str(dependency), "--workspace-root", str(root),
                       "--reference-sources", "--reference-imports", "--repair-source-closure"]
            snapshot = root / "snapshot"
            self.assertEqual(capture_snapshot([str(snapshot), *options]), 0)
            manifest = json.loads((snapshot / "snapshot.json").read_bytes())
            captured = {row["module"]: row["reference"]["root"] for row in manifest["sources"]}
            self.assertEqual(captured, {"Client.Reader": str(primary), "Owned.Provider": str(dependency)})
            self.assertEqual(check_snapshot(snapshot, root / "replay", set(captured), 1800,
                                            project_imports=True), 0)
            duplicate = primary / "Owned/Provider.lean"
            duplicate.parent.mkdir()
            duplicate.write_text(provider.read_text())
            with redirect_stderr(StringIO()) as errors:
                self.assertEqual(capture_snapshot([str(root / "ambiguous"), *options]), 1)
            self.assertIn("multiple source providers for Owned.Provider", errors.getvalue())
            self.assertFalse((root / "ambiguous").exists())

    def test_capture_guard_refuses_before_copying_lean_source(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        with TemporaryDirectory(prefix="lean-snapshot-guard-") as directory:
            root = Path(directory)
            source = root / "Provider.lean"
            source.write_text("def witness : Nat := 7\n")
            output = root / "captured"

            @contextmanager
            def refuse(data):
                self.assertEqual(data, source.read_bytes())
                self.assertFalse(any(output.glob("sources/**/*.lean")))
                if data:
                    raise ValueError("source copy denied")
                yield

            with redirect_stderr(StringIO()) as errors, patch.dict(os.environ, {"LEAN_PATH": ""}):
                status = capture_snapshot([str(output), str(source), "--lean", str(prefix / "bin/lean"),
                                           "--source-root", str(root), "--reference-imports"],
                                          guard_source_copy=refuse)
            self.assertEqual(status, 1)
            self.assertIn("source copy denied", errors.getvalue())
            self.assertFalse(any(output.glob("sources/**/*.lean")))

    def test_repair_rechecks_intermediate_on_replaced_compiled_import(self):
        lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            alternate = root / "alternate"
            alternate.mkdir()
            provider = root / "Provider.lean"
            bridge = root / "Bridge.lean"
            reader = root / "Reader.lean"
            replacement = alternate / "Provider.lean"
            provider.write_text("module\n@[expose] public def payload : Nat := 1\n")
            bridge.write_text("module\npublic import Provider\npublic theorem accepted : payload = 1 := rfl\n")
            reader.write_text("module\nimport Bridge\nexample : payload = 1 := accepted\n")
            replacement.write_text("module\n@[expose] public def payload : Nat := 3\n")
            replacement_object = replacement.with_suffix(".olean")
            with patch.dict(os.environ, {"LEAN_PATH": str(root)}):
                for source in (provider, bridge, replacement):
                    subprocess.run([lean, "--root", source.parent, "-o", source.with_suffix(".olean"), source],
                                   check=True)
                options = [str(reader), "--lean", str(lean), "--source-root", str(root),
                           "--reference-sources", "--reference-imports", "--repair-source-closure"]
                for label, obj, expected in (("matching", provider.with_suffix(".olean"), 0),
                                             ("replaced", replacement_object, 1)):
                    with self.subTest(label=label):
                        snapshot = root / f"snapshot-{label}"
                        checked = root / f"checked-{label}"
                        self.assertEqual(capture_snapshot([
                            str(snapshot), *options, "--object-override", "Provider", str(obj),
                        ]), 0)
                        manifest = json.loads((snapshot / "snapshot.json").read_bytes())
                        self.assertEqual(set(manifest["source_only_modules"]), {"Bridge", "Reader"})
                        self.assertEqual(check_snapshot(snapshot, checked, {"Bridge", "Reader"},
                                                        1800, project_imports=True), expected)
                        results = json.loads((checked / "receipt.json").read_bytes())["results"]
                        self.assertEqual(results["Bridge"]["status"], "failed" if expected else "passed")
                        self.assertEqual(results["Reader"]["status"], "blocked" if expected else "passed")

    def test_plan_keeps_independent_sources_when_a_live_branch_changes(self):
        with TemporaryDirectory(prefix="lean-source-freshness-") as temporary:
            root = Path(temporary)
            live = root / "live"
            live.mkdir()
            dependencies = {"Edited": [], "Direct": ["Edited"], "Indirect": ["CachedBridge"],
                            "Copied": [], "CopyReader": ["Copied"], "Stable": []}
            sources = []
            for name, imports in dependencies.items():
                source = live / f"{name}.lean"
                source.write_text("prelude\n" + "".join(f"import {module}\n" for module in imports))
                sources.append({"root": "sources", "copy": f"sources/{name}.lean", "source": str(source),
                                "sha256": sha256(source.read_bytes()).hexdigest(),
                                "reference": {"root": str(live), "identity": list(stamp(source))}})
            manifest = {"lean": "lean", "sources": sources, "files": [], "reference_imports": {},
                        "modules": [{"name": "Edited", "imports": []},
                                    {"name": "CachedBridge", "imports": ["Edited"]}]}
            copied = next(row for row in sources if row["copy"] == "sources/Copied.lean")
            del copied["reference"]
            (root / "sources").mkdir()
            (root / copied["copy"]).write_bytes(Path(copied["source"]).read_bytes())
            captured = set(dependencies)
            edited = live / "Edited.lean"
            edited.write_text("prelude\n-- changed since capture\n")
            Path(copied["source"]).write_text("prelude\n-- copied source changed\n")
            (planned, graph, _, _, _), excluded = plan_unchanged_sources(
                root, manifest, captured, os.environ, dependencies)
            self.assertEqual(excluded, {"Edited", "Direct", "Indirect", "Copied", "CopyReader"})
            self.assertEqual(set(planned), {"Stable"})
            self.assertEqual(graph, {"Stable": []})
            with self.assertRaisesRegex(ValueError, "requires source-only module Edited"):
                plan(root, manifest, {"Direct"}, os.environ, excluded_sources={"Edited"})
            with self.assertRaisesRegex(ValueError, "captured objects depend on Edited"):
                plan(root, manifest, {"Indirect"}, os.environ, excluded_sources={"Edited"})

    @unittest.skipUnless(Path("/proc/self/fd").is_dir(), "requires Linux descriptor paths")
    def test_displaced_import_rebinding_requires_original_bytes_and_manifest(self):
        with TemporaryDirectory(prefix="lean-displaced-input-") as temporary:
            root = Path(temporary)
            live = root / "Provider.olean"
            data = b"original captured compiled import"
            live.write_bytes(data)
            baseline_identity = stamp(live)
            manifest = {
                "lean": sys.executable,
                "reference_imports": {"lean_identity": stamp(Path(sys.executable))},
                "files": [{"path": live.name, "root": str(root), "identity": baseline_identity}],
                "source_only_modules": [],
            }
            captured = json.dumps(manifest).encode()
            replacement = root / "replacement.olean"
            with hold_reference_imports(manifest) as retained:
                self.assertEqual(seal_displaced_reference_imports(captured, retained)["artifacts"], {})
                replacement.write_bytes(data)
                replacement.replace(live)
                seal = seal_displaced_reference_imports(captured, retained)

            with self.assertRaisesRegex(ValueError, "referenced compiled import changed"):
                with hold_reference_imports(manifest):
                    self.fail("The original snapshot cannot accept an unverified pathname replacement")
            matches = equivalent_reference_imports(captured, {live}, seal)
            self.assertEqual(matches, {live: {"from": list(baseline_identity), "to": list(stamp(live)),
                                              "sha256": sha256(data).hexdigest()}})
            checkpoint = root / "checkpoint"
            (checkpoint / "objects").mkdir(parents=True)
            (checkpoint / "manifest.json").write_bytes(captured)
            capture_digest = sha256(captured).hexdigest()
            receipt = json.dumps({"snapshotSha256": capture_digest, "providers": {},
                                  "readerStatus": {}, "displacedImportSeal": seal}).encode()
            (checkpoint / "result.json").write_bytes(receipt)
            (checkpoint / "verified.json").write_text(json.dumps({
                "manifestSha256": capture_digest, "receiptSha256": sha256(receipt).hexdigest(),
                "parts": {},
            }))
            rebound, _, _ = load_reader_checkpoint(checkpoint)
            self.assertEqual(rebound["files"][0]["identity"], matches[live]["to"])
            with hold_reference_imports(rebound) as retained:
                self.assertEqual(retained[live].read_bytes(), data)
            with self.assertRaisesRegex(ValueError, "different snapshot"):
                equivalent_reference_imports(captured + b"\n", {live}, seal)
            changed = b"x" + data[1:]
            self.assertEqual(len(changed), len(data))
            live.write_bytes(changed)
            self.assertEqual(equivalent_reference_imports(captured, {live}, seal), {})
            displaced, _, _ = load_reader_checkpoint(checkpoint)
            self.assertEqual(displaced["files"][0]["identity"], list(baseline_identity))
            live.unlink()
            self.assertEqual(equivalent_reference_imports(captured, {live}, seal), {})

    def test_export_comparison_preserves_callable_arguments(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin/lean"
        checker = TOOLS / "check_lean_export_types.lean"
        with TemporaryDirectory(prefix="lean-export-arguments-") as temporary:
            root = Path(temporary)
            before, after = root / "before", root / "after"
            before.mkdir()
            after.mkdir()
            env = {**os.environ, "LEAN_PATH": str(after), "LEAN_SYSROOT": str(prefix),
                   "PATH": str(lean.parent) + os.pathsep + os.environ["PATH"]}

            def compile_module(directory, contents):
                source = directory / "Arguments.lean"
                source.write_text(contents)
                artifact = source.with_suffix(".olean")
                subprocess.run([lean, "--root", directory, "-o", artifact, source],
                               cwd=root, env=env, check=True, capture_output=True)
                return artifact

            baseline = compile_module(before, "def readKey (key : Nat) : Nat := key\n")
            batch = root / "batch.json"
            batch.write_text(json.dumps([{"module": "Arguments", "baseline": str(baseline)}]))
            single = [lean, "--run", checker, "Arguments", baseline, "--values"]
            multi = [lean, "--run", checker, "--batch", batch]
            compile_module(after, "abbrev KeyReader := (key : Nat) → Nat\n"
                           "def readKey : KeyReader := fun key => key\n"
                           "example : readKey (key := 3) = 3 := rfl\n")
            for command in (single, multi):
                subprocess.run([*command, "--binders"], cwd=root, env=env, check=True, capture_output=True)

            for contents in ("def readKey (renamed : Nat) : Nat := renamed\n",
                             "def readKey {key : Nat} : Nat := key\n"):
                with self.subTest(contents=contents):
                    compile_module(after, contents)
                    subprocess.run(single, cwd=root, env=env, check=True, capture_output=True)
                    for command in (single, multi):
                        result = subprocess.run([*command, "--binders"], cwd=root, env=env,
                                                capture_output=True, text=True)
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn("Changed argument interface of readKey", result.stderr + result.stdout)

    def test_referenced_source_keeps_its_location_and_refuses_a_concurrent_edit(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-source-reference-") as temporary:
            root = Path(temporary)
            source, snapshot = root / "Example.lean", root / "captured"
            source.write_text("def recorded : Nat := 3\nexample : recorded = 3 := rfl\n")
            env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", snapshot, source,
                            "--lean", lean, "--source-root", root, "--reference-imports", "--reference-sources",
                            "--from-source", "Example"], cwd=root, env=env, check=True, capture_output=True)
            self.assertFalse(list(snapshot.glob("sources/**/*.lean")))
            output = root / "checked"
            self.assertEqual(check_snapshot(snapshot, output, {"Example"}, None), 0)
            self.assertEqual(json.loads((output / "receipt.json").read_text())["referenced_source_files"], 1)

            run = subprocess.run

            def edit_after_check(command, *args, **kwargs):
                result = run(command, *args, **kwargs)
                if source in command and "-o" in command:
                    self.assertEqual(result.returncode, 0)
                    source.write_text("def recorded : Nat := 4\n")
                return result

            output = root / "interrupted"
            with patch("recheck_lean_snapshot.subprocess.run", side_effect=edit_after_check):
                with self.assertRaisesRegex(ValueError, "referenced source changed during replay: Example.lean"):
                    check_snapshot(snapshot, output, {"Example"}, None)
            self.assertFalse((output / "receipt.json").exists())
            with self.assertRaisesRegex(ValueError, "referenced source changed: Example"):
                check_snapshot(snapshot, root / "changed", {"Example"}, None)

    def test_shared_consumer_rechecks_against_the_candidate_provider(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-shared-source-") as temporary:
            root = Path(temporary)
            provider, consumer = root / "Provider.lean", root / "Consumer.lean"
            before, after = root / "before", root / "after"
            env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
            provider.write_text("def supplied : Nat := 1\n")
            consumer.write_text("import Provider\ntheorem positive : 0 < supplied := by decide\n")
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", before, provider, consumer,
                            "--lean", lean, "--source-root", root, "--reference-imports",
                            "--from-source", "Provider", "--from-source", "Consumer"],
                           cwd=root, env=env, check=True, capture_output=True)
            manifest = json.loads((before / "snapshot.json").read_text())
            entries = {Path(entry["source"]).stem: entry for entry in manifest["sources"]}
            revised = after / entries["Provider"]["copy"]
            revised.parent.mkdir(parents=True)
            revised.write_text("def supplied : Nat := 2\n")
            entries["Provider"]["sha256"] = sha256(revised.read_bytes()).hexdigest()
            snapshot = after / "snapshot.json"
            snapshot.write_text(json.dumps(manifest))
            output = root / "products"
            modules = {"Consumer", "Provider"}
            self.assertEqual(check_snapshot(after, output, modules, None, shared_sources_from=before), 0)
            receipt = json.loads((output / "receipt.json").read_text())
            self.assertEqual(receipt["shared_source_files"], 1)
            self.assertFalse((after / entries["Consumer"]["copy"]).exists())
            reader = root / "Check.lean"
            reader.write_text("import Consumer\nexample : supplied = 2 := rfl\n")
            subprocess.run([lean, reader], cwd=root,
                           env={**env, "LEAN_PATH": str(output / "objects")}, check=True, capture_output=True)

            original_digest = entries["Consumer"]["sha256"]
            entries["Consumer"]["sha256"] = "0" * 64
            snapshot.write_text(json.dumps(manifest))
            with self.assertRaisesRegex(ValueError, "no matching shared captured source: Consumer"):
                check_snapshot(after, root / "wrong-digest", modules, None, shared_sources_from=before)
            entries["Consumer"]["sha256"] = original_digest
            snapshot.write_text(json.dumps(manifest))
            (before / entries["Consumer"]["copy"]).write_text("def altered : Nat := 3\n")
            with self.assertRaisesRegex(ValueError, "captured source changed: Consumer"):
                check_snapshot(after, root / "altered-source", modules, None, shared_sources_from=before)

    @unittest.skipUnless(Path(f"/proc/{os.getpid()}/fd").is_dir(), "requires process descriptors")
    def test_pinned_import_survives_replacement_and_rejects_in_place_modification(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-pinned-import-") as temporary:
            root = Path(temporary)
            live = root / "live"
            live.mkdir()
            original = live / "Provider.olean"
            provider = root / "Provider.lean"
            consumer = root / "Consumer.lean"
            frozen = root / "frozen"
            env = {**os.environ, "LEAN_PATH": str(live), "LEAN_SYSROOT": str(prefix)}

            def compile_provider(value, output):
                provider.write_text(f"def supplied : Nat := {value}\n")
                subprocess.run([lean, "--root", root, "-o", output, provider], cwd=root,
                               env=env, check=True, capture_output=True)

            compile_provider(1, original)
            consumer.write_text("import Provider\nexample : supplied = 1 := rfl\n")
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", frozen,
                            consumer, "--lean", lean, "--reference-imports", "--from-source", "Consumer"],
                           cwd=root, env=env, check=True, capture_output=True)
            manifest = json.loads((frozen / "snapshot.json").read_text())

            with self.assertRaisesRegex(ValueError, "retained compiled import changed: Provider.olean"):
                with hold_reference_imports(manifest) as pinned:
                    optional = original.with_suffix(".ir")
                    self.assertFalse(optional.exists())
                    optional.write_bytes(b"unrecorded optional cache output")
                    with self.assertRaisesRegex(ValueError, "referenced compiled import changed: Provider.ir"):
                        check_snapshot(frozen, root / "new-optional", {"Consumer"}, None)
                    optional.unlink()
                    replacement = root / "replacement.olean"
                    compile_provider(2, replacement)
                    replacement.replace(original)
                    with self.assertRaisesRegex(ValueError, "referenced compiled import changed: Provider.olean"):
                        check_snapshot(frozen, root / "unretained", {"Consumer"}, None)
                    optional.write_bytes(b"unrecorded optional cache output")
                    output = root / "retained"
                    self.assertEqual(check_snapshot(frozen, output, {"Consumer"}, None,
                                                    pinned_imports=pinned), 0)
                    receipt = json.loads((output / "receipt.json").read_text())
                    self.assertGreater(receipt["pinned_retained_imports"], 0)
                    with hold_reference_imports(manifest, from_pins=pinned) as handoff:
                        self.assertNotEqual(handoff[original], pinned[original])
                        self.assertEqual(stamp(handoff[original])[:4], stamp(pinned[original])[:4])
                        self.assertEqual(check_snapshot(frozen, root / "handoff", {"Consumer"}, None,
                                                        pinned_imports=handoff), 0)
                    with self.assertRaisesRegex(ValueError, "retained compiled import changed: Provider.olean"):
                        with hold_reference_imports(manifest, from_pins={**pinned, original: original}):
                            self.fail("The new cache file replaced the retained provider")
                    self.assertFalse((output / "objects/Provider.olean").exists())
                    with pinned[original].open("ab") as altered:
                        altered.write(b"changed in place")

    @unittest.skipUnless(Path("/proc/self/fd").is_dir(), "requires Linux descriptor paths")
    def test_retention_closes_opened_descriptors_on_partial_failure(self):
        with TemporaryDirectory(prefix="lean-retained-cleanup-") as temporary:
            root = Path(temporary)
            first, second = root / "First.olean", root / "Second.olean"
            for path in (first, second):
                path.write_bytes(path.name.encode())
            manifest = {
                "lean": sys.executable,
                "reference_imports": {"lean_identity": stamp(Path(sys.executable))},
                "files": [
                    {"path": path.name, "root": str(root), "identity": stamp(path)}
                    for path in (first, second)
                ],
            }
            opened = []
            real_open = os.open

            def fail_on_second(path, flags):
                if Path(path) == second:
                    raise PermissionError("second open denied")
                descriptor = real_open(path, flags)
                opened.append(descriptor)
                return descriptor

            with patch("recheck_lean_snapshot.os.open", side_effect=fail_on_second):
                with self.assertRaisesRegex(PermissionError, "second open denied"):
                    with hold_reference_imports(manifest):
                        self.fail("incomplete input retention was accepted")
            self.assertEqual(len(opened), 1)
            with self.assertRaises(OSError):
                os.fstat(opened[0])

    def test_explicit_lean_bypasses_the_ambient_executable(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-snapshot-toolchain-") as temporary:
            root = Path(temporary)
            source = root / "Sample.lean"
            source.write_text("prelude\n")
            ambient = root / "lean"
            ambient.write_text("#!/bin/sh\nexit 97\n")
            ambient.chmod(0o700)
            env = {**os.environ, "LEAN_PATH": "", "PATH": str(root) + os.pathsep + os.environ["PATH"]}
            command = [sys.executable, "-B", TOOLS / "freeze_lean_imports.py", "frozen", source]
            default = subprocess.run(command, cwd=root, env=env, text=True, capture_output=True)
            self.assertEqual(default.returncode, 1)
            self.assertIn("lean exited with status 97", default.stderr)
            selected = subprocess.run([*command, "--lean", lean], cwd=root, env=env,
                                      text=True, capture_output=True)
            self.assertEqual(selected.returncode, 0, selected.stdout + selected.stderr)
            manifest = json.loads((root / "frozen" / "snapshot.json").read_text())
            self.assertEqual(Path(manifest["lean"]), lean.resolve())

    def test_import_policy_larger_than_one_command_line_argument(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
        excluded = {"Batch.Provider"}
        excluded.update(f"Batch.Provider{index}." + "Nested" * 12 for index in range(1600))
        self.assertGreater(len(json.dumps(sorted(excluded))), 131072)
        with TemporaryDirectory(prefix="lean-import-request-") as temporary:
            source = Path(temporary) / "Consumer 🍃.lean"
            source.write_text("prelude\nimport Batch.Provider\n")
            self.assertEqual(import_graph(prefix / "bin" / "lean", TOOLS / "lean_import_graph.lean",
                                          [source], env, excluded), [])

    def test_compiled_override_preserves_sibling_resolution(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-object-override-") as temporary:
            root = Path(temporary)
            base, alternate = root / "base", root / "alternate"
            env = {**os.environ, "LEAN_PATH": str(base), "LEAN_SYSROOT": str(prefix)}
            for directory, name, imports in ((base, "A", ""), (base, "B", ""),
                                              (alternate, "A", "import Batch.B\n")):
                source = directory / "Batch" / (name + ".lean")
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("prelude\n" + imports)
                subprocess.run([lean, "--root", directory, "-o", source.with_suffix(".olean"), source],
                               env=env, capture_output=True, check=True)
            consumer = root / "Consumer.lean"
            consumer.write_text("prelude\nimport Batch.A\n")
            result = import_graph(lean, TOOLS / "lean_import_graph.lean", [consumer], env,
                                  object_overrides={"Batch.A": alternate / "Batch/A.olean"})
            self.assertEqual([(row["name"], row["object"], row["imports"]) for row in result],
                             [("Batch.A", str(alternate / "Batch/A.olean"), ["Batch.B"]),
                              ("Batch.B", str(base / "Batch/B.olean"), [])])
            prior_request = root / "request.json"
            prior_request.write_text(json.dumps({"searchPath": str(base), "sourceOnly": [],
                                                 "sources": [str(consumer)]}))
            unchanged = json.loads(subprocess.check_output(
                [lean, "--run", TOOLS / "lean_import_graph.lean", "--request", prior_request],
                env={**env, "LEAN_PATH": ""}, text=True))
            self.assertEqual([(row["name"], row["object"]) for row in unchanged],
                             [("Batch.A", str(base / "Batch/A.olean"))])

            with patch.dict(os.environ, {"LEAN_PATH": str(base)}):
                for referenced in (False, True):
                    with self.subTest(referenced=referenced):
                        snapshot = root / f"capture-{referenced}"
                        args = [str(snapshot), str(consumer), "--source-root", str(root), "--lean", str(lean),
                                "--from-source", "Consumer", "--object-override", "Batch.A",
                                str(alternate / "Batch/A.olean")]
                        if referenced:
                            args.extend(["--reference-imports", "--reference-sources"])
                        self.assertEqual(capture_snapshot(args), 0)
                        manifest = json.loads((snapshot / "snapshot.json").read_bytes())
                        self.assertEqual(manifest["modules"], result)
                        self.assertEqual(check_snapshot(snapshot, root / f"replayed-{referenced}",
                                                        {"Consumer"}, 1800, project_imports=referenced), 0)

    def test_compiled_header_keeps_escaped_name_components_and_repeated_occurrences(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix/"bin/lean"
        with TemporaryDirectory() as work:
            root = Path(work)
            directory = root/"Batch"
            directory.mkdir()
            env = {**os.environ, "LEAN_PATH": str(root), "LEAN_SYSROOT": str(prefix)}
            leaf = directory/"空.色.lean"
            leaf.write_text("module\nprelude\n")
            middle = directory/"Middle.lean"
            middle.write_text("module\nprelude\npublic import Batch.«空.色»\nmeta import Batch.«空.色»\n")
            for f in [leaf, middle]:
                subprocess.run([lean, "--root", root, "-o", f.with_suffix(".olean"), f], check=True,
                               env=env, capture_output=True)
            reader = root/"Top.lean"
            reader.write_text("module\nprelude\nimport Batch.Middle\n")
            graph = {r["name"]: r for r in import_graph(lean, TOOLS/"lean_import_graph.lean", [reader], env)}
            self.assertEqual(graph["Batch.«空.色»"]["object"], str(leaf.with_suffix(".olean")))
            edges = graph["Batch.Middle"]["importEdges"]
            self.assertEqual([(r["module"], r["order"], r["isExported"], r["isMeta"]) for r in edges],
                             [("Batch.«空.色»", 0, True, False), ("Batch.«空.色»", 1, False, True)])

    def test_elaboration_input_keeps_relative_path_and_original_bytes(self):
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        env = {**os.environ, "PATH": str(Path(prefix) / "bin") + os.pathsep + os.environ["PATH"],
               "LEAN_PATH": "", "LEAN_SYSROOT": prefix}
        with TemporaryDirectory(prefix="lean-snapshot-") as temporary:
            root = Path(temporary)
            project = root / "project"
            project.mkdir()
            data = root / "data.txt"
            data.write_text("original")
            (project / "alias.txt").symlink_to("../data.txt")
            source = project / "Reading.lean"
            source.write_text(
                'def reading : String := include_str "alias.txt"\n'
                '#guard reading == "original"\n'
            )
            capture = [sys.executable, "-B", TOOLS / "freeze_lean_imports.py", "frozen", source,
                       "--source-root", project, "--workspace-root", root]
            subprocess.run(capture, cwd=root, env=env, check=True, capture_output=True)
            data.write_text("edited in the live tree")
            command = [sys.executable, "-B", TOOLS / "recheck_lean_snapshot.py", "frozen",
                       "checked", "Reading"]
            result = subprocess.run(command, cwd=root, env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

            frozen_data = root / "frozen" / "sources" / "data.txt"
            self.assertEqual(frozen_data.read_text(), "original")
            frozen_alias = root / "frozen" / "sources" / "project" / "alias.txt"
            self.assertEqual(os.readlink(frozen_alias), "../data.txt")
            frozen_alias.unlink()
            frozen_alias.write_text("original")
            command[-2] = "rejected-link"
            result = subprocess.run(command, cwd=root, env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("captured elaboration input changed: sources/project/alias.txt", result.stderr)
            frozen_alias.unlink()
            frozen_alias.symlink_to("../data.txt")
            frozen_data.write_text("altered snapshot")
            command[-2] = "rejected"
            result = subprocess.run(command, cwd=root, env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("captured elaboration input changed: sources/data.txt", result.stderr)
            self.assertFalse((root / "rejected").exists())

    def test_mixed_capture_keeps_file_reads_in_the_snapshot(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
        with TemporaryDirectory(prefix="lean-snapshot-mixed-") as temporary:
            root = Path(temporary)
            project = root / "project"
            project.mkdir()
            plain, reader = project / "Plain.lean", project / "Reader.lean"
            data = root / "data.txt"
            plain.write_text("def expected : String := \"original\"\n")
            reader.write_text('import Plain\nexample : (include_str "../data.txt") = expected := rfl\n')
            data.write_text("original")
            snapshot = root / "snapshot"
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", snapshot, plain, reader,
                            "--lean", lean, "--source-root", project, "--workspace-root", root,
                            "--reference-sources", "--reference-imports", "--from-source", "Plain",
                            "--from-source", "Reader"], cwd=project, env=env, check=True, capture_output=True)

            manifest_path = snapshot / "snapshot.json"
            manifest = json.loads(manifest_path.read_text())
            self.assertEqual([path.name for path in snapshot.glob("sources/**/*.lean")], ["Reader.lean"])
            data.write_text("changed live input")
            output = root / "checked"
            status = check_snapshot(snapshot, output, {"Reader", "Plain"}, None)
            receipt = json.loads((output / "receipt.json").read_text())
            self.assertEqual(status, 0, (output / receipt["results"]["Reader"]["log"]).read_text())
            self.assertEqual(receipt["referenced_source_files"], 1)

            entry = next(row for row in manifest["sources"] if row["source"] == str(reader))
            entry["reference"] = {"root": str(project), "identity": stamp(reader)}
            manifest_path.write_text(json.dumps(manifest))
            with self.assertRaisesRegex(ValueError, "source with elaboration file inputs must be copied: Reader"):
                check_snapshot(snapshot, root / "unsupported-reference", {"Reader", "Plain"}, None)

    def test_deferred_file_readers_use_captured_inputs_and_release_source_copies(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
        with TemporaryDirectory(prefix="lean-snapshot-deferred-reader-") as temporary:
            root = Path(temporary)
            project = root / "project"
            project.mkdir()
            reader, failing = project / "Reader.lean", project / "Failing.lean"
            data = root / "data.txt"
            data.write_text("original")
            text = 'example : (include_str "../data.txt") = "original" := rfl\n'
            reader.write_text(text)
            failing.write_text(text.replace('"original"', '"different"'))
            snapshot = root / "snapshot"
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", snapshot, reader, failing,
                            "--lean", lean, "--source-root", project, "--workspace-root", root,
                            "--reference-sources", "--reference-imports", "--defer-file-reader-sources",
                            "--from-source", "Reader", "--from-source", "Failing"],
                           cwd=project, env=env, check=True, capture_output=True)
            manifest = json.loads((snapshot / "snapshot.json").read_text())
            self.assertTrue(all(row["deferred_copy"] for row in manifest["sources"]))
            self.assertEqual(list(snapshot.glob("sources/**/*.lean")), [])
            self.assertEqual((snapshot / "sources/data.txt").read_text(), "original")

            data.write_text("changed live input")
            output = root / "checked"
            native_run = subprocess.run
            observed = []
            guarded = []

            @contextmanager
            def note_source_copy(payload):
                self.assertEqual(list(snapshot.glob("sources/**/*.lean")), [])
                guarded.append(payload)
                yield

            def check_reader_copy(command, *args, **kwargs):
                if "--root" in command and "-o" in command:
                    live = list(snapshot.glob("sources/**/*.lean"))
                    supplied = [Path(arg) for arg in command if os.fspath(arg).endswith(".lean")]
                    self.assertEqual(live, supplied)
                    observed.append(live[0].stem)
                return native_run(command, *args, **kwargs)

            with patch("recheck_lean_snapshot.subprocess.run", side_effect=check_reader_copy):
                status = check_snapshot(snapshot, output, {"Reader", "Failing"}, None, jobs=2,
                                        guard_source_copy=note_source_copy)
                self.assertEqual(status, 1)
            self.assertCountEqual(observed, ["Reader", "Failing"])
            self.assertCountEqual(guarded, [reader.read_bytes(), failing.read_bytes()])
            receipts = json.loads((output / "receipt.json").read_text())["results"]
            self.assertEqual(receipts["Reader"]["status"], "passed")
            self.assertEqual(receipts["Failing"]["status"], "failed")
            self.assertEqual(list(snapshot.glob("sources/**/*.lean")), [])

            revised = root / "revised"
            self.assertEqual(check_snapshot(snapshot, revised, {"Failing"}, None,
                                            source_overrides={"Failing": text.encode()}), 0)
            receipt = json.loads((revised / "receipt.json").read_text())
            self.assertEqual(receipt["streamed_source_sha256"], {"Failing": sha256(text.encode()).hexdigest()})
            self.assertEqual(failing.read_text(), text.replace('"original"', '"different"'))
            self.assertEqual(list(snapshot.glob("sources/**/*.lean")), [])
            with self.assertRaisesRegex(ValueError, "variant changed its elaboration file requests"):
                check_snapshot(snapshot, root / "different-input", {"Failing"}, None,
                               source_overrides={"Failing": text.replace("data.txt", "other.txt").encode()})

            interrupted = snapshot / "sources/project/Reader.lean"
            interrupted.write_text(text)
            self.assertEqual(check_snapshot(snapshot, root / "resumed", {"Reader"}, None), 0)
            self.assertFalse(interrupted.exists())
            interrupted.write_text("unexpected contents")
            with self.assertRaisesRegex(ValueError, "unexpected interrupted source copy"):
                check_snapshot(snapshot, root / "conflict", {"Reader"}, None)
            self.assertEqual(interrupted.read_text(), "unexpected contents")

            reader.write_text(text + "\n")
            with self.assertRaisesRegex(ValueError, "referenced source changed: Reader"):
                check_snapshot(snapshot, root / "stale", {"Reader"}, None)

    @unittest.skipUnless(Path("/dev/shm").is_dir(), "requires temporary memory-backed files")
    def test_streamed_provider_reaches_consumer_and_rejects_header_changes(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
        with TemporaryDirectory(prefix="lean-snapshot-streamed-") as temporary:
            root = Path(temporary)
            provider, reader = root / "Provider.lean", root / "Reader.lean"
            provider.write_text("def value : Nat := 1\n")
            reader.write_text("import Provider\nexample : value = 2 := rfl\n")
            snapshot = root / "snapshot"
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", snapshot, provider, reader,
                            "--lean", lean, "--source-root", root, "--reference-sources", "--reference-imports",
                            "--from-source", "Provider", "--from-source", "Reader"],
                           cwd=root, env=env, check=True, capture_output=True)
            modules = {"Provider", "Reader"}
            revised = b"def value : Nat := 2\n"
            output = root / "checked"
            run_command = subprocess.run

            def observe_streamed_source(command, **kwargs):
                if "--stdin" in command and "-o" in command:
                    self.assertNotIn("input", kwargs)
                    self.assertEqual(os.pread(kwargs["stdin"].fileno(), len(revised) + 1, 0), revised)
                return run_command(command, **kwargs)

            with patch("recheck_lean_snapshot.subprocess.run", side_effect=observe_streamed_source):
                status = check_snapshot(snapshot, output, modules, None, measure=True,
                                        source_overrides={"Provider": revised})
            receipt = json.loads((output / "receipt.json").read_text())
            self.assertEqual(status, 0, receipt["results"])
            self.assertEqual(receipt["streamed_source_sha256"], {"Provider": sha256(revised).hexdigest()})
            self.assertEqual(provider.read_text(), "def value : Nat := 1\n")

            with self.assertRaisesRegex(ValueError, "streamed source changed its import header: Provider"):
                check_snapshot(snapshot, root / "rejected-import", modules, None,
                               source_overrides={"Provider": b"import Init.Data.List.Basic\n" + revised})
            with self.assertRaisesRegex(ValueError, "source with location-dependent elaboration cannot be streamed"):
                check_snapshot(snapshot, root / "rejected-file-read", modules, None,
                               source_overrides={"Provider": b'def raw := include_str "data.txt"\n' + revised})

    @unittest.skipUnless(Path("/dev/shm").is_dir(), "requires temporary memory-backed files")
    def test_streamed_reader_can_add_an_approved_source_dependency(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        env = {**os.environ, "LEAN_PATH": "", "LEAN_SYSROOT": str(prefix)}
        with TemporaryDirectory(prefix="lean-snapshot-added-source-") as temporary:
            root = Path(temporary)
            base, other = root / "Base.lean", root / "Other.lean"
            provider, reader = root / "Provider.lean", root / "Reader.lean"
            base.write_text("def baseValue : Nat := 3\n")
            other.write_text("def otherValue : Nat := 4\n")
            provider.write_text("def supplied : Nat := 7\n")
            header = "import Base\nimport Other\n"
            original = header + "theorem recorded : baseValue + otherValue = 7 := rfl\n"
            reader.write_text(original)
            snapshot = root / "snapshot"
            modules = {"Base", "Other", "Provider", "Reader"}
            from_source = [flag for name in sorted(modules) for flag in ("--from-source", name)]
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", snapshot,
                            base, other, provider, reader,
                            "--lean", lean, "--source-root", root, "--reference-sources", "--reference-imports",
                            *from_source],
                           cwd=root, env=env, check=True, capture_output=True)
            manifest_path = snapshot / "snapshot.json"
            manifest = json.loads(manifest_path.read_text())
            baseline = {"Reader": original.encode()}
            self.assertEqual(check_snapshot(snapshot, root / "baseline", modules, None,
                                            source_overrides=baseline, project_imports=True), 0)
            manifest["streamed_source_import_additions"] = {"Reader": ["Provider"]}
            manifest_path.write_text(json.dumps(manifest))
            with self.assertRaisesRegex(ValueError, "streamed source changed its import header: Reader"):
                check_snapshot(snapshot, root / "baseline-with-proposal-policy", modules, None,
                               source_overrides=baseline)
            conclusion = "theorem recorded : baseValue + otherValue = supplied := rfl\n"
            revised = ("import Provider\n" + header + conclusion).encode()
            overrides = {"Reader": revised}
            output = root / "checked"
            self.assertEqual(check_snapshot(snapshot, output, modules, None,
                                            source_overrides=overrides, project_imports=True), 0)
            receipt = json.loads((output / "receipt.json").read_text())
            self.assertEqual(set(receipt["results"]), modules)
            self.assertEqual(list(receipt["results"])[-1], "Reader")
            self.assertEqual(receipt["streamed_source_sha256"], {"Reader": sha256(revised).hexdigest()})
            self.assertEqual(reader.read_text(), original)
            self.assertEqual(check_snapshot(snapshot, root / "appended", modules, None,
                source_overrides={"Reader": (header + "import Provider\n" + conclusion).encode()}), 0)
            with self.assertRaisesRegex(ValueError, "new streamed import must be a captured source"):
                check_snapshot(snapshot, root / "missing-provider", modules - {"Provider"}, None,
                               source_overrides=overrides)
            wrong_headers = {
                "unexpected": "import Init.Data.List.Basic\nimport Provider\n" + header,
                "reordered": "import Provider\nimport Other\nimport Base\n",
                "duplicate": "import Provider\n" + header + "import Provider\n",
            }
            for label, wrong_header in wrong_headers.items():
                with self.subTest(label=label), self.assertRaisesRegex(
                        ValueError, "streamed source changed its import header"):
                    check_snapshot(snapshot, root / label, modules, None,
                                   source_overrides={"Reader": (wrong_header + conclusion).encode()})

    @unittest.skipUnless(Path("/dev/shm").is_dir(), "requires temporary memory-backed files")
    def test_streamed_reader_can_add_approved_retained_compiled_dependency(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-snapshot-retained-provider-") as temporary:
            root = Path(temporary)
            env = {**os.environ, "LEAN_PATH": str(root), "LEAN_SYSROOT": str(prefix)}
            provider, anchor, reader = (root / f"{name}.lean" for name in ("Provider", "Anchor", "Reader"))
            provider.write_text("def supplied : Nat := 7\n")
            anchor.write_text("import Provider\nexample : supplied = 7 := rfl\n")
            reader.write_text("theorem recorded : 7 = 7 := rfl\n")
            subprocess.run([lean, "-o", root / "Provider.olean", provider],
                           cwd=root, env=env, check=True, capture_output=True)
            snapshot = root / "snapshot"
            subprocess.run([sys.executable, "-B", TOOLS / "freeze_lean_imports.py", snapshot, anchor, reader,
                            "--lean", lean, "--source-root", root, "--reference-sources", "--reference-imports",
                            "--from-source", "Anchor", "--from-source", "Reader"],
                           cwd=root, env=env, check=True, capture_output=True)
            manifest_path = snapshot / "snapshot.json"
            manifest = json.loads(manifest_path.read_text())
            manifest["streamed_source_import_additions"] = {"Reader": ["Provider"]}
            manifest_path.write_text(json.dumps(manifest))
            revised = {"Reader": b"import Provider\nexample : supplied = 7 := rfl\n"}
            output = root / "checked"
            self.assertEqual(check_snapshot(snapshot, output, {"Anchor", "Reader"}, None,
                                            source_overrides=revised, project_imports=True), 0)
            receipt = json.loads((output / "receipt.json").read_text())
            self.assertEqual(set(receipt["results"]), {"Anchor", "Reader"})
            self.assertFalse((output / "objects/Provider.olean").exists())

            manifest["modules"] = [row for row in manifest["modules"] if row["name"] != "Provider"]
            manifest_path.write_text(json.dumps(manifest))
            with self.assertRaisesRegex(ValueError, "new streamed import must be a captured source or retained compiled import"):
                check_snapshot(snapshot, root / "unrecorded-provider", {"Reader"}, None, source_overrides=revised)

    def test_file_reader_recognition_skips_comment_and_string_text(self):
        with TemporaryDirectory(prefix="lean-literal-inputs-") as temporary:
            root = Path(temporary)
            for name in ("example.module", "rules.metta", "decoy.txt"):
                (root / name).write_text("")
            source = root / "Reader.lean"
            source.write_text(
                '-- #module_file "decoy.txt"\n'
                '/- include_str "decoy.txt" /- nested -/ -/\n'
                'def message := r#"petta_source_file% "decoy.txt""#\n'
                '#module_file "example.module"\n'
                'def source := petta_source_file%\n  "rules.metta"\n'
            )
            self.assertEqual(list(literal_elaboration_inputs(source)),
                             [root / "example.module", root / "rules.metta"])

    def test_module_tree_and_dialect_quotation_inputs(self):
        with TemporaryDirectory(prefix="lean-tree-inputs-") as temporary:
            root = Path(temporary)
            for name in ("data.metta", "program.metta", "pinned.metta", "commands.metta",
                         "chunks.metta", "lines.metta",
                         "parser.abi", "grammar.bin", "decoy.module"):
                (root / name).write_text("")
            modules = root / "modules"
            modules.mkdir()
            parent = modules / "Parent.module"
            child = modules / "Child.module"
            parent.write_text(
                '/- import "../decoy.module" as decoy -/\n'
                'import "Child.module" as child\nModule Parent {}\n'
            )
            child.write_text('Module Child {}\n')
            alias = root / "Alias.module"
            alias.symlink_to("modules/Parent.module")
            source = root / "Reader.lean"
            source.write_text(
                '#module_tree "Alias.module" as Bundle\n'
                'def code := metta_sexpr_file% petta "data.metta"\n'
                'def program := metta_sexpr_program_file%\n  he "program.metta"\n'
                'def pinned := metta_sexpr_pinned_file% petta "pinned.metta" sha256 "pin"\n'
                'def commands := metta_sexpr_commands_file% petta "commands.metta"\n'
                'def chunks := metta_sexpr_command_chunks_file%\n  petta "chunks.metta"\n'
                'def lines := metta_sexpr_lines_file% he "lines.metta"\n'
                'def pack := parser_pack_text_file% "parser.abi"\n'
                'def grammar := parser_snapshot_grammar_file% "grammar.bin"\n'
            )
            self.assertEqual(list(literal_elaboration_inputs(source, root)),
                             [alias, parent, child, root / "data.metta", root / "program.metta",
                              root / "pinned.metta", root / "commands.metta", root / "chunks.metta",
                              root / "lines.metta", root / "parser.abi", root / "grammar.bin"])

    def test_module_tree_inputs_follow_using_roots_and_refuse_ambiguity(self):
        with TemporaryDirectory(prefix="lean-tree-roots-") as temporary:
            root = Path(temporary)
            first, second = root / "first", root / "second"
            first.mkdir()
            second.mkdir()
            parent = root / "Root.module"
            parent.write_text('import "Child.module" as child\nModule Root {}\n')
            child, grandchild = first / "Child.module", second / "Leaf.module"
            child.write_text('import "Leaf.module" as leaf\nModule Child {}\n')
            grandchild.write_text('Module Leaf {}\n')
            source = root / "Reader.lean"
            source.write_text('#module_tree "Root.module" /- comment -/ as A.«Tree Alias»\n'
                              '  using ["first", -- fallback\n "second"]\n')
            self.assertEqual(list(literal_elaboration_inputs(source, root)),
                             [parent, child, grandchild])
            same = second / "Child.module"
            same.symlink_to(child)
            self.assertEqual(list(literal_elaboration_inputs(source, root)),
                             [parent, child, grandchild, same])
            same.unlink()
            same.write_text('Module Other {}\n')
            with self.assertRaisesRegex(ValueError, "ambiguous module import.*Child.module"):
                list(literal_elaboration_inputs(source, root))
            local = root / "Child.module"
            local.write_text('Module Local {}\n')
            self.assertEqual(list(literal_elaboration_inputs(source, root)), [parent, local])

    def test_rebuilt_chain_uses_frozen_siblings_and_blocks_dependents(self):
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lean = prefix / "bin" / "lean"
        with TemporaryDirectory(prefix="lean-snapshot-") as temporary:
            root = Path(temporary)
            live = root / "live"
            (root / "Batch").mkdir()
            (live / "Batch").mkdir(parents=True)
            env = {**os.environ, "LEAN_SYSROOT": str(prefix), "LEAN_PATH": str(live),
                   "PATH": str(lean.parent) + os.pathsep + os.environ["PATH"]}

            def run(*args, expected=0):
                result = subprocess.run(args, cwd=root, env=env, text=True, capture_output=True)
                self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
                return result

            fixture_header = "module\nprelude\npublic import Init.Notation\n"

            def write_source(name, body):
                path = Path("Batch") / f"{name}.lean"
                (root / path).write_text(fixture_header + body)
                return path

            def publish(name):
                run(lean, "-o", live / "Batch" / f"{name}.olean", f"Batch/{name}.lean")

            def reading(value):
                return write_source("Provider", f"@[expose] public def reading : Nat := {value}\n")

            provider = reading("1")
            publish("Provider")
            bridge = write_source("Bridge",
                "public import Batch.Provider\n@[expose] public def doubled := reading * 2\n")
            publish("Bridge")
            write_source("Sibling", "@[expose] public def offset := (1 : Nat)\n")
            publish("Sibling")
            check = write_source("Check",
                "import Batch.Bridge\nimport Batch.Sibling\nexample : doubled + offset = 5 := rfl\n")
            independent = write_source("Independent", "example : (2 : Nat) + 3 = 5 := rfl\n")

            def capture(output, *extra_sources, seal_imports=False, reference_imports=False):
                options = ["--seal-imports"] if seal_imports else []
                if reference_imports:
                    options.append("--reference-imports")
                run(sys.executable, "-B", TOOLS / "freeze_lean_imports.py",
                    output, check, bridge, provider, independent, *extra_sources, *options)

            def recheck(snapshot, output, *modules, expected=0, measure=False, jobs=1,
                        link_imports=False, map_imports=False):
                options = ["--jobs", str(jobs)]
                if link_imports:
                    options.append("--link-imports")
                if map_imports:
                    options.append("--map-imports")
                if measure:
                    options.append("--measure")
                return run(sys.executable, "-B", TOOLS / "recheck_lean_snapshot.py", snapshot, output,
                           *(f"Batch.{name}" for name in modules), *options, expected=expected)

            def results(output):
                receipt = json.loads((root / output / "receipt.json").read_text())
                return receipt["results"]

            def statuses(output):
                return {name: entry["status"] for name, entry in results(output).items()}

            reading("2")
            capture("frozen")
            reading("3")
            publish("Provider")
            write_source("Sibling", "@[expose] public def offset := (7 : Nat)\n")
            publish("Sibling")
            modules = ("Provider", "Bridge", "Check", "Independent")
            recheck("frozen", "complete", *modules)
            self.assertEqual(statuses("complete"), {f"Batch.{name}": "passed" for name in modules})
            self.assertTrue(all("measurement" not in item for item in results("complete").values()))
            recheck("frozen", "parallel", *modules, jobs=2)
            self.assertEqual(statuses("parallel"), statuses("complete"))

            rejected = recheck("frozen", "writable", *modules, expected=1, link_imports=True)
            self.assertIn("shared compiled import must be read-only", rejected.stderr)
            self.assertFalse((root / "writable").exists())

            write_source("Sibling", "@[expose] public def offset := (1 : Nat)\n")
            publish("Sibling")
            reading("2")
            capture("sealed", seal_imports=True)
            frozen_provider = root / "sealed/objects/Batch/Provider.olean"
            frozen_sibling = root / "sealed/objects/Batch/Sibling.olean"
            provider_before = frozen_provider.read_bytes()
            recheck("sealed", "linked", *modules, link_imports=True)
            self.assertEqual(statuses("linked"), statuses("complete"))
            self.assertTrue(frozen_sibling.samefile(root / "linked/objects/Batch/Sibling.olean"))
            self.assertFalse(frozen_provider.samefile(root / "linked/objects/Batch/Provider.olean"))
            self.assertEqual(frozen_provider.read_bytes(), provider_before)
            self.assertEqual(
                (root / "linked/objects/Batch/Check.olean").read_bytes(),
                (root / "complete/objects/Batch/Check.olean").read_bytes(),
            )
            recheck("sealed", "mapped", *modules, jobs=2, map_imports=True)
            self.assertEqual(statuses("mapped"), statuses("complete"))
            self.assertFalse((root / "mapped/objects/Batch/Sibling.olean").exists())
            self.assertEqual(
                (root / "mapped/objects/Batch/Check.olean").read_bytes(),
                (root / "complete/objects/Batch/Check.olean").read_bytes(),
            )

            rebuilt_names = {f"Batch.{name}" for name in modules}
            supplied = {}
            run_command = subprocess.run

            def observe_setup(command, *args, **kwargs):
                if "-o" in command:
                    option, = (arg for arg in command if isinstance(arg, str) and arg.startswith("--setup="))
                    settings = Path(option.removeprefix("--setup="))
                    self.assertTrue(settings.is_file())
                    if settings.parent == Path("/proc/self/fd"):
                        self.assertIn(int(settings.name), kwargs["pass_fds"])
                    self.assertNotIn("input", kwargs)
                    setup = json.loads(settings.read_bytes())
                    supplied[setup["name"]] = set(setup["importArts"])
                return run_command(command, *args, **kwargs)

            with patch("recheck_lean_snapshot.subprocess.run", side_effect=observe_setup):
                self.assertEqual(check_snapshot(root / "sealed", root / "sliced",
                                                rebuilt_names, None, map_imports=True), 0)
            expected_providers = {
                "Batch.Provider": set(),
                "Batch.Independent": set(),
                "Batch.Bridge": {"Batch.Provider"},
                "Batch.Check": {"Batch.Provider", "Batch.Bridge"},
            }
            self.assertEqual({name: imports & rebuilt_names for name, imports in supplied.items()},
                             expected_providers)
            self.assertEqual(
                (root / "sliced/objects/Batch/Check.olean").read_bytes(),
                (root / "mapped/objects/Batch/Check.olean").read_bytes(),
            )

            supplied.clear()
            tracked = {"Batch.Provider", "Batch.Sibling"}
            with patch("recheck_lean_snapshot.subprocess.run", side_effect=observe_setup):
                self.assertEqual(check_snapshot(root / "sealed", root / "projected",
                                                rebuilt_names, None, project_imports=True,
                                                tracked_imports=tracked), 0)
            self.assertEqual({name: imports & rebuilt_names for name, imports in supplied.items()},
                             expected_providers)
            self.assertEqual({name for name, imports in supplied.items() if "Batch.Sibling" in imports},
                             {"Batch.Check"})
            self.assertIn("Init.Prelude", supplied["Batch.Check"])
            projected_receipt = json.loads((root / "projected/receipt.json").read_text())
            self.assertEqual(projected_receipt["projected_import_modules"],
                             {name: len(imports - rebuilt_names) for name, imports in supplied.items()})
            self.assertEqual(projected_receipt["projected_tracked_imports"],
                             {name: sorted(imports & tracked) for name, imports in supplied.items()})
            self.assertEqual(projected_receipt["projected_tracked_imports"]["Batch.Independent"], [])
            for name in modules:
                for suffix in (".olean", ".olean.private", ".olean.server"):
                    relative = Path("objects/Batch") / f"{name}{suffix}"
                    self.assertEqual((root / "projected" / relative).read_bytes(),
                                     (root / "mapped" / relative).read_bytes())

            from_sealed = {**env, "LEAN_PATH": str(root / "sealed/objects")}
            command = [sys.executable, "-B", TOOLS / "freeze_lean_imports.py",
                       "recaptured", check, "--reuse-imports", "sealed"]
            result = subprocess.run(command, cwd=root, env=from_sealed, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            reused = root / "recaptured/objects/Batch"
            self.assertTrue(frozen_sibling.samefile(reused / "Sibling.olean"))
            self.assertTrue(frozen_provider.samefile(reused / "Provider.olean"))

            reading("4")
            publish("Provider")
            latest = write_source("Latest",
                "import Batch.Provider\nimport Batch.Sibling\nexample : reading + offset = 5 := rfl\n")
            run(sys.executable, "-B", TOOLS / "freeze_lean_imports.py",
                "retained", latest, "--reuse-imports", "sealed")
            current = root / "retained/objects/Batch"
            self.assertTrue(frozen_sibling.samefile(current / "Sibling.olean"))
            self.assertFalse(frozen_provider.samefile(current / "Provider.olean"))
            self.assertFalse((current / "Provider.olean").stat().st_mode & 0o222)
            recheck("retained", "retained-result", "Latest", link_imports=True)

            frozen_sibling.touch()
            rejected = recheck("sealed", "changed", *modules, expected=1, map_imports=True)
            self.assertIn("captured import changed: Batch/Sibling.olean", rejected.stderr)
            self.assertFalse((root / "changed").exists())
            run(sys.executable, "-B", TOOLS / "freeze_lean_imports.py",
                "refreshed", latest, "--reuse-imports", "sealed")
            self.assertFalse(frozen_sibling.samefile(root / "refreshed/objects/Batch/Sibling.olean"))
            recheck("refreshed", "refreshed-result", "Latest", link_imports=True)

            invalid = recheck("frozen", "invalid", *modules, expected=1, jobs=0)
            self.assertIn("jobs must be positive", invalid.stderr)
            self.assertFalse((root / "invalid").exists())

            rejected = recheck("frozen", "incomplete", "Provider", "Check", expected=1)
            self.assertIn("Include Batch.Bridge in the recheck", rejected.stderr)
            self.assertFalse((root / "incomplete").exists())

            extra = write_source("Extra", "@[expose] public def input := (2 : Nat)\n")
            write_source("Sibling", "@[expose] public def offset := (1 : Nat)\n")
            publish("Sibling")
            capture("variant", extra)
            manifest_path = root / "variant" / "snapshot.json"
            manifest = json.loads(manifest_path.read_text())
            bridge_entry = next(entry for entry in manifest["sources"]
                                if entry["source"].endswith("/Batch/Bridge.lean"))
            variant_bridge = root / "variant" / bridge_entry["copy"]
            variant_bridge.write_text(
                fixture_header + "public import Batch.Extra\n@[expose] public def doubled := input * 2\n"
            )
            bridge_entry["sha256"] = sha256(variant_bridge.read_bytes()).hexdigest()
            manifest_path.write_text(json.dumps(manifest))
            self.assertFalse((root / "variant/objects/Batch/Extra.olean").exists())
            rejected = recheck("variant", "absent-provider", *modules, expected=1, jobs=2)
            self.assertIn("Batch.Bridge has an unrecorded import: Batch.Extra", rejected.stderr)
            recheck("variant", "new-provider", *modules, "Extra", jobs=2)
            self.assertTrue(all(status == "passed" for status in statuses("new-provider").values()))

            consumer = write_source("Uncached", "import Batch.Extra\nexample : input = 2 := rfl\n")
            freeze = [sys.executable, "-B", TOOLS / "freeze_lean_imports.py"]
            missing = run(*freeze, "missing-import", consumer, expected=1)
            self.assertIn("Batch/Uncached.lean imports Batch.Extra", missing.stderr)
            self.assertFalse((root / "missing-import").exists())

            live_provider = live / "Batch/Provider.olean"
            parked = live_provider.rename(root / "Provider.olean")
            try:
                missing = run(*freeze, "missing-transitive", check, expected=1)
                self.assertIn("Batch.Bridge imports Batch.Provider", missing.stderr)
                self.assertFalse((root / "missing-transitive").exists())
            finally:
                parked.rename(live_provider)

            absent = run(*freeze, "missing-source", consumer, "--from-source", "Batch.Extra", expected=1)
            self.assertIn("missing source for --from-source: Batch.Extra", absent.stderr)
            run(*freeze, "uncached", consumer, extra, "--from-source", "Batch.Extra")
            self.assertFalse((root / "uncached/objects/Batch/Extra.olean").exists())
            rejected = recheck("uncached", "unbuilt", "Uncached", expected=1)
            self.assertIn("Batch.Uncached requires source-only module Batch.Extra", rejected.stderr)
            recheck("uncached", "built-from-source", "Uncached", "Extra", jobs=2)
            self.assertEqual(statuses("built-from-source"), {
                "Batch.Extra": "passed", "Batch.Uncached": "passed",
            })

            run(*freeze, "source-only-ancestor", check, provider, "--from-source", "Batch.Provider")
            rejected = recheck("source-only-ancestor", "stale-ancestor", "Check", expected=1)
            self.assertIn("Include Batch.Bridge in the recheck", rejected.stderr)

            reading("false")
            capture("bad", seal_imports=True)
            recheck("bad", "blocked", *modules, expected=1, measure=True, jobs=2)
            self.assertEqual(statuses("blocked"), {
                "Batch.Provider": "failed", "Batch.Bridge": "blocked",
                "Batch.Check": "blocked", "Batch.Independent": "passed",
            })
            recheck("bad", "blocked-linked", *modules, expected=1, link_imports=True)
            self.assertEqual(statuses("blocked-linked"), statuses("blocked"))
            recheck("bad", "blocked-mapped", *modules, expected=1, jobs=2, map_imports=True)
            self.assertEqual(statuses("blocked-mapped"), statuses("blocked"))
            measured = results("blocked")
            independent_measurement = measured["Batch.Independent"]["measurement"]
            self.assertGreater(independent_measurement["peak_rss_kib"], 0)
            self.assertGreaterEqual(independent_measurement["wall_seconds"], 0)
            self.assertGreaterEqual(independent_measurement["cpu_seconds"], 0)
            artifact = root / "blocked/objects/Batch/Independent.olean"
            self.assertEqual(independent_measurement["olean_bytes"], artifact.stat().st_size)
            self.assertIsNone(measured["Batch.Provider"]["measurement"]["olean_bytes"])
            self.assertNotIn("measurement", measured["Batch.Check"])

            private = root / "frozen" / "objects" / "Batch" / "Sibling.olean.private"
            private.rename(private.with_suffix(".withheld"))
            rejected = recheck("frozen", "missing", "Check", expected=1)
            self.assertIn("missing captured artifact: Batch/Sibling.olean.private", rejected.stderr)
            reading("2")
            capture("referenced", reference_imports=True)
            referenced = root / "referenced"
            self.assertEqual(list((referenced / "objects").iterdir()), [])
            (live / "Batch" / "Provider.olean").touch()
            recheck("referenced", "reference-result", *modules, jobs=2)
            self.assertEqual(statuses("reference-result"), statuses("complete"))
            self.assertFalse((root / "reference-result/objects/Batch/Sibling.olean").exists())
            self.assertEqual(
                (root / "reference-result/objects/Batch/Check.olean").read_bytes(),
                (root / "complete/objects/Batch/Check.olean").read_bytes(),
            )
            sibling = live / "Batch" / "Sibling.olean"
            real_run = subprocess.run

            def change_import_during_recheck(command, *args, **kwargs):
                result = real_run(command, *args, **kwargs)
                if "-o" in command:
                    sibling.touch()
                return result

            with patch("recheck_lean_snapshot.subprocess.run", side_effect=change_import_during_recheck):
                with self.assertRaisesRegex(ValueError, "referenced compiled import changed: Batch/Sibling.olean"):
                    check_snapshot(referenced, root / "changed-during", {f"Batch.{name}" for name in modules}, None)
            self.assertFalse((root / "changed-during/receipt.json").exists())
            rejected = recheck("referenced", "changed-before", *modules, expected=1)
            self.assertIn("referenced compiled import changed: Batch/Sibling.olean", rejected.stderr)
            self.assertFalse((root / "changed-before").exists())



if __name__ == "__main__":
    unittest.main()
