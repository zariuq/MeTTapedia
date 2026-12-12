"""Controls for the catalogue projection and the boundary of its trust in artifact observations."""

from contextlib import redirect_stderr
from copy import deepcopy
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

import lean_module_manifest as manifest
from lean_module_manifest import PACKAGE, TOOLS, capture


class ManifestTests(unittest.TestCase):
    def test_failed_lean_diagnostic_remains_visible_without_polluting_json(self):
        failure = subprocess.CalledProcessError(1, ["lake"], output="error: missing provider\n")
        output = StringIO()
        with patch.object(manifest.subprocess, "run", side_effect=failure), redirect_stderr(output):
            with self.assertRaises(subprocess.CalledProcessError):
                manifest.lake("env", "lean", "--run", "check.lean")
        self.assertEqual(output.getvalue(), "error: missing provider\n")

    def test_ordered_ordinary_path_witnesses_are_commitment_bound(self):
        def declaration(name, *, is_meta=False):
            return dict(name=name,kind="theorem",signature="Nat",visibility="public",
                        isMeta=is_meta,isExposed=False)

        def edge(provider, order, *, meta=False, exported=True):
            return dict(provider=provider["name"],digest=provider["digest"],order=order,
                        isExported=exported,isMeta=meta,importAll=False)

        leaf = dict(name="Leaf",digest=[1]*32,imports=[],moduleSystem=True,
                    declarations=[declaration("reachable"),declaration("compileOnly",is_meta=True)])
        middle = dict(name="Middle",digest=[2]*32,imports=[edge(leaf,0)],moduleSystem=True,
                      declarations=[])
        root = dict(name="Root",digest=[3]*32,imports=[edge(middle,0,meta=True),
                    edge(middle,1),edge(middle,2,exported=False)],moduleSystem=True,
                    declarations=[declaration("localTheorem")])
        packet = dict(roots=["Root"],providers=[root,middle,leaf],visibilityScope="per-root")
        claim = dict(root="Root",rootDigest=root["digest"],declaration="reachable",
                     edges=[root["imports"][1],middle["imports"][0]])
        local = dict(root="Root",rootDigest=root["digest"],declaration="localTheorem",edges=[])
        with TemporaryDirectory() as directory:
            trial = Path(directory)
            manifest_file,witnesses = trial/"manifest.json",trial/"witnesses.json"

            def replay(paths, value=packet):
                manifest_file.write_text(json.dumps(value))
                witnesses.write_text(json.dumps(paths))
                return subprocess.run([sys.executable,TOOLS/"lean_module_manifest.py","check-paths",
                    manifest_file,witnesses],cwd=PACKAGE,capture_output=True,text=True)

            passed = replay([claim,local])
            self.assertEqual(passed.returncode,0,passed.stdout+passed.stderr)
            results = json.loads(passed.stdout)
            self.assertEqual([x["provider"] for x in results],["Leaf","Root"])
            self.assertEqual([x["length"] for x in results],[2,0])
            negative = [
                (dict(claim,edges=[root["imports"][0],middle["imports"][0]]),"ordinary public path"),
                (dict(claim,edges=[root["imports"][2],middle["imports"][0]]),"ordinary public path"),
                (dict(claim,edges=list(reversed(claim["edges"]))),"ordinary public path"),
                (dict(claim,rootDigest=[4]*32),"root commitment"),
                (dict(claim,edges=[dict(root["imports"][1],digest=[9]*32),middle["imports"][0]]),"ordinary public path"),
                (dict(claim,declaration="compileOnly"),"ordinary public declaration"),
                (dict(claim,edges=list(claim["edges"][:1])),"ordinary public declaration")]
            for bad, reason in negative:
                with self.subTest(bad=bad):
                    result = replay([bad])
                    self.assertNotEqual(result.returncode,0,result.stdout)
                    self.assertIn(reason,result.stderr+result.stdout)

            short_packet = dict(packet,providers=[root,middle])
            missing = replay([claim], short_packet)
            self.assertNotEqual(missing.returncode,0,missing.stdout)
            self.assertIn("ordinary public path",missing.stderr+missing.stdout)

            conflict = replay([claim], dict(packet,providers=[root,middle,leaf,dict(leaf,digest=[8]*32)]))
            self.assertNotEqual(conflict.returncode,0,conflict.stdout)
            self.assertIn("conflicting providers",conflict.stderr+conflict.stdout)

            unrelated = dict(leaf,name="Other",digest=[8]*32)
            unrelated_conflict = dict(packet,roots=["Root","Other"],
                providers=[root,middle,leaf,unrelated,dict(unrelated,digest=[7]*32)])
            scoped = replay([claim], unrelated_conflict)
            self.assertEqual(scoped.returncode,0,scoped.stdout+scoped.stderr)
            self.assertEqual(json.loads(scoped.stdout)[0]["coverage"],"recorded_ordinary_public_path")
            whole = subprocess.run(["lake","env","lean","--run",TOOLS/"check_lean_module_manifest.lean",
                manifest_file],cwd=PACKAGE,capture_output=True,text=True)
            self.assertNotEqual(whole.returncode,0,whole.stdout)
            self.assertIn("conflicting providers",whole.stderr+whole.stdout)

    def test_bulk_root_and_header_requests_bound_argument_bytes(self):
        names = [f"Chapter.LongNamespace.Component{i:05d}." + "NestedComponent." * 7 + "Owner"
                 for i in range(23_192)]
        observed_targets = []
        observed_headers = []

        with TemporaryDirectory() as directory:
            package = Path(directory)
            source, artifact = package / "Owner.lean", package / "Owner.olean"
            source.touch()
            artifact.touch()

            def bound(args):
                self.assertLessEqual(len(args), 1024)
                self.assertLessEqual(sum(len(os.fsencode(arg)) + 1 for arg in args), 128 * 1024)

            def invoke(*args):
                request = args[3:]
                bound(request)
                if args[:3] == ("--no-build", "-J", "query"):
                    observed_targets.extend(request)
                    return "\n".join(json.dumps(str(source if name.endswith(":lean") else artifact))
                                     for name in request)
                self.assertEqual(args[:3], ("env", "lean", "--deps-json"))
                observed_headers.extend(request)
                return json.dumps({"imports": [{"errors": [], "file": str(p)} for p in request]})

            with patch.object(manifest, "PACKAGE", package):
                roots = manifest.root_files(names, invoke_lake=invoke)
            self.assertEqual(list(roots), names)
            self.assertEqual(roots[names[-1]], (source, artifact))
            self.assertEqual(observed_targets,
                             [f"+{n}:{facet}" for n in names for facet in ("lean", "olean")])
            paths = [package / manifest.module_file(n, ".lean") for n in names]
            headers = manifest.parse_headers(paths, invoke_lake=invoke)
            self.assertEqual(observed_headers, paths)
            self.assertEqual(headers[-1]["file"], str(paths[-1]))
            with self.assertRaisesRegex(ValueError, "could not parse each source header"):
                manifest.parse_headers(paths[:1], invoke_lake=lambda *a: '{"imports":[]}')

    def test_streamed_provider_inventory_is_complete_and_order_independent(self):
        with TemporaryDirectory() as directory:
            trial = Path(directory)
            graph = {}
            for name in ("Left", "Right"):
                olean = trial / (name + ".olean")
                olean.write_text(name)
                graph[name] = dict(object=str(olean), imports=[], importEdges=[], moduleSystem=False)

            def reader(order):
                def invoke(*args):
                    self.assertEqual(args[-2], "--output")
                    args[-1].write_text("".join(json.dumps(dict(name=name, importEdges=[],
                        decls=[], moduleSystem=False)) + "\n" for name in order))
                    return ""
                return invoke

            packet, _ = manifest.catalogue_from_graph(["Right", "Left"], graph, trial / "request.json",
                                                       invoke_lake=reader(["Right", "Left"]))
            self.assertEqual(packet["roots"], ["Right", "Left"])
            self.assertEqual([p["name"] for p in packet["providers"]], ["Left", "Right"])
            with self.assertRaisesRegex(ValueError, "not return every requested provider"):
                manifest.catalogue_from_graph(["Right", "Left"], graph, trial / "request.json",
                                              invoke_lake=reader(["Right"]))
            with self.assertRaisesRegex(ValueError, "repeated extractor provider"):
                manifest.catalogue_from_graph(["Right", "Left"], graph, trial / "request.json",
                                              invoke_lake=reader(["Right", "Left", "Right"]))

    def test_per_root_views_preserve_independent_declaration_origins(self):
        def provider(name, byte, signature):
            return dict(name=name, digest=[byte] * 32, imports=[], moduleSystem=True,
                        declarations=[dict(name="claim", kind="definition", signature=signature,
                                           visibility="public", isMeta=False, isExposed=True)])

        left, right = provider("Left", 1, "Nat"), provider("Right", 2, "Bool")
        packet = dict(roots=["Left", "Right"], providers=[left, right])
        with TemporaryDirectory() as directory:
            path = Path(directory) / "catalogue.json"
            command = ["lake", "env", "lean", "--run", TOOLS / "check_lean_module_manifest.lean", path]

            def replay():
                path.write_text(json.dumps(packet))
                return subprocess.run(command, cwd=PACKAGE, capture_output=True, text=True)

            joint = replay()
            self.assertNotEqual(joint.returncode, 0)
            self.assertIn("conflicting declaration origins or bodies", joint.stderr, joint.stdout)

            packet["visibilityScope"] = "per-root"
            separate = replay()
            self.assertEqual(separate.returncode, 0, separate.stdout + separate.stderr)
            self.assertIn("separate public views", separate.stdout)
            owner = json.loads(manifest.run_tool("check_lean_module_manifest.lean", "--owner", "claim", path))
            self.assertEqual(owner["status"], "conflict")
            scoped = json.loads(subprocess.check_output([sys.executable, TOOLS / "lean_module_manifest.py",
                "owner", path, "claim", "--root", "Right"], cwd=PACKAGE, text=True))
            self.assertEqual(scoped["coverage"], "root_and_direct_public_occurrences")
            self.assertEqual(scoped["owner"]["provider"], "Right")
            bound = Path(directory) / "bound.json"
            bound.write_text(json.dumps(dict(source_hashes={}, visibility_scope="joint")))
            displaced = subprocess.run([sys.executable, TOOLS / "lean_module_manifest.py", "check", path,
                "--installed-receipt", bound], capture_output=True, text=True)
            self.assertNotEqual(displaced.returncode, 0)
            self.assertIn("visibility scope differs from the installation receipt", displaced.stderr)

            packet["providers"].append(dict(name="Joint", digest=[3] * 32, declarations=[],
                moduleSystem=True, imports=[dict(provider=p["name"], digest=p["digest"], order=i,
                    isExported=True, isMeta=False, importAll=False) for i, p in enumerate((left, right))]))
            packet["roots"].append("Joint")
            within_root = replay()
            self.assertNotEqual(within_root.returncode, 0)
            self.assertIn("conflicting declaration origins or bodies in root Joint", within_root.stderr)

            def at_joint(declaration="claim", root="Joint"):
                path.write_text(json.dumps(packet))
                return json.loads(manifest.run_tool("check_lean_module_manifest.lean",
                    "--owner-in-view", root, declaration, path))

            self.assertEqual(at_joint()["status"], "conflict")
            packet["providers"][-1]["imports"][-1]["isExported"] = False
            self.assertEqual(at_joint()["owner"]["provider"], "Left")
            self.assertEqual(at_joint("missingClaim")["status"], "missing")
            self.assertEqual(at_joint(root="Absent")["status"], "root_unavailable")
            packet["providers"][-1]["imports"][0]["digest"] = [9] * 32
            self.assertEqual(at_joint()["status"], "view_incomplete")

            packet["visibilityScope"] = "unsupported"
            unknown = replay()
            self.assertNotEqual(unknown.returncode, 0)
            self.assertIn("unknown visibility scope", unknown.stderr)

    def test_owner_projection_keeps_profile_commitments_separate(self):
        declaration = dict(name="witness", kind="theorem", signature="True",
                           visibility="public", isMeta=False, isExposed=False)

        def packet(byte):
            provider = dict(name="Provider", digest=[byte] * 32, imports=[],
                            declarations=[declaration], moduleSystem=True)
            return dict(roots=["Provider"], providers=[provider])

        with TemporaryDirectory() as directory:
            ordinary = Path(directory) / "ordinary.json"
            optional = Path(directory) / "optional.json"
            ordinary.write_text(json.dumps(packet(1)))
            optional.write_text(json.dumps(packet(2)))

            def lookup(profile, name, optional_profile="leatta"):
                return json.loads(manifest.run_tool(
                    "check_lean_module_manifest.lean", "--owner-in-profile", profile, name,
                    "ordinary", ordinary, optional_profile, optional,
                ))

            self.assertEqual(lookup("ordinary", "witness")["owner"]["commitment"], [1] * 32)
            self.assertEqual(lookup("leatta", "witness")["owner"]["commitment"], [2] * 32)
            self.assertEqual(lookup("leatta", "other")["status"], "missing")
            self.assertEqual(lookup("unindexed", "witness")["status"], "profile_unavailable")
            self.assertEqual(lookup("ordinary", "witness", "ordinary")["status"], "conflict")

    def test_selected_non_root_import_requires_the_recorded_commitment(self):
        def edge(provider, order):
            return dict(provider=provider, digest=[0] * 32, order=order,
                        isExported=False, isMeta=False, importAll=False)

        packet = {
            "roots": ["Root"],
            "providers": [
                dict(name="Root", digest=[0] * 32, imports=[edge("Bridge", 0)],
                     declarations=[], moduleSystem=True),
                dict(name="Bridge", digest=[0] * 32, imports=[edge("Leaf", 0), edge("Outside", 1)],
                     declarations=[], moduleSystem=True),
                dict(name="Leaf", digest=[0] * 32, imports=[], declarations=[], moduleSystem=True),
            ],
        }
        with TemporaryDirectory() as directory:
            path = Path(directory) / "catalogue.json"
            command = ["lake", "env", "lean", "--run", TOOLS / "check_lean_module_manifest.lean", path]
            path.write_text(json.dumps(packet))
            passed = subprocess.run(command, cwd=PACKAGE, capture_output=True, text=True)
            self.assertEqual(passed.returncode, 0, passed.stderr + passed.stdout)

            packet["providers"][1]["imports"][0]["digest"][0] = 1
            path.write_text(json.dumps(packet))
            failed = subprocess.run(command, cwd=PACKAGE, capture_output=True, text=True)
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn("unresolved import in Bridge", failed.stderr)

    def test_large_lean_catalogue_preserves_export_uniqueness(self):
        declarations = [dict(name=f"Large.declaration{i}", kind="theorem", signature="True",
                             visibility="public", isMeta=False, isExposed=False) for i in range(1024)]
        packet = {"roots": ["Large"], "providers": [dict(name="Large", digest=[0] * 32,
                                                        imports=[], declarations=declarations)]}
        with TemporaryDirectory() as directory:
            path = Path(directory) / "large.json"
            command = ["lake", "env", "lean", "--run", TOOLS / "check_lean_module_manifest.lean", path]
            path.write_text(json.dumps(packet))
            passed = subprocess.run(command, cwd=PACKAGE, capture_output=True, text=True)
            self.assertEqual(passed.returncode, 0, passed.stdout + passed.stderr)
            self.assertIn("Checked 1 roots against 1 providers", passed.stdout)

            declarations[-1] = declarations[0]
            path.write_text(json.dumps(packet))
            failed = subprocess.run(command, cwd=PACKAGE, capture_output=True, text=True)
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn("invalid envelope", failed.stderr)

    def test_workspace_package_source_and_selected_artifact(self):
        with TemporaryDirectory() as directory:
            package = Path(directory)
            (package / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (package / "lakefile.toml").write_text(
                'name = "catalogueFixture"\n[[lean_lib]]\nname = "Chapter"\nsrcDir = "theory"\n')
            local = package / "theory/Chapter/Public.Order.lean"
            local.parent.mkdir(parents=True)
            local.write_text("module\npublic theorem orderWitness : 1 ≤ 2 := by decide\n")
            name = "Chapter.«Public.Order»"
            legacy = local.parent / "Legacy.lean"
            legacy.write_text(f"import {name}\ntheorem legacyWitness : 1 ≤ 2 := orderWitness\n")
            subprocess.run(["lake", "build", "+Chapter.Legacy:olean"], cwd=package, capture_output=True, check=True)
            with patch.object(manifest, "PACKAGE", package):
                approved = {"Chapter.Legacy": sha256(legacy.read_bytes()).hexdigest()}
                packet = capture(["Chapter.Legacy"], source_hashes=approved)
                observed = {p["name"]: p for p in packet["providers"]}
                self.assertIn("orderWitness", [d["name"] for d in observed[name]["declarations"]])
                self.assertIs(observed[name]["moduleSystem"], True)
                self.assertIs(observed["Chapter.Legacy"]["moduleSystem"], False)
                run = manifest.run_tool

                def displaced_provider(tool, *args, **kwargs):
                    output = run(tool, *args, **kwargs)
                    if tool != "lean_import_graph.lean":
                        return output
                    graph = json.loads(output)
                    other = next(row["object"] for row in graph if row["name"] == "Init")
                    next(row for row in graph if row["name"] == name)["object"] = other
                    return json.dumps(graph)

                with patch.object(manifest, "run_tool", displaced_provider):
                    with self.assertRaisesRegex(ValueError, "differs from Lake's selected provider"):
                        capture([name])

                def disputed_mode(tool, *args, **kwargs):
                    output = run(tool, *args, **kwargs)
                    if tool != "lean_import_graph.lean":
                        return output
                    graph = json.loads(output)
                    next(row for row in graph if row["name"] == name)["moduleSystem"] = False
                    return json.dumps(graph)

                with patch.object(manifest, "run_tool", disputed_mode):
                    with self.assertRaisesRegex(ValueError, "extractor and import graph differ"):
                        capture(["Chapter.Legacy"])

                with self.assertRaisesRegex(ValueError, "different root set"):
                    capture([name], source_hashes=approved)
                legacy.write_text(legacy.read_text() + "\n-- Edited after installation.\n")
                subprocess.run(["lake", "build", "+Chapter.Legacy:olean"],
                               cwd=package, capture_output=True, check=True)
                with self.assertRaisesRegex(ValueError, "source differs from the installation receipt"):
                    capture(["Chapter.Legacy"], source_hashes=approved)

    def test_stored_congruence_and_reader_realization(self):
        with TemporaryDirectory() as directory:
            package = Path(directory)
            (package / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (package / "lakefile.toml").write_text('name = "probe"\n[[lean_lib]]\nname = "Mettapedia"\n')
            modules = package / "Mettapedia"
            modules.mkdir()
            (modules / "Provider.lean").write_text("def weight (x y : Nat) (_h : y ≠ 0) := x + y\n")
            owner = "Mettapedia.Owner"
            header = "import Mettapedia.Provider\n"
            name = "weight.congr_simp"
            observe = f"#check @{name}\n"
            client = package / "Client.lean"
            client.write_text(f"import {owner}\n" + observe)
            signatures = []
            commitments = []
            for record in (True, False):
                proof = f"@{name} x x rfl y y rfl h" if record else "rfl"
                (modules / "Owner.lean").write_text(header +
                    "theorem sameWeight (x y : Nat) (h : y ≠ 0) : weight x y h = weight x y h := " + proof + "\n")
                subprocess.run(["lake", "build", "+" + owner + ":olean"], cwd=package, capture_output=True, check=True)
                with patch.object(manifest, "PACKAGE", package):
                    packet = capture([owner])
                provider = next(row for row in packet["providers"] if row["name"] == owner)
                self.assertEqual(name in {d["name"] for d in provider["declarations"]}, record)
                commitments.append(provider["digest"])
                path = package / "catalogue.json"
                path.write_text(json.dumps(packet))
                subprocess.run(["lake", "env", "lean", "--run", TOOLS / "check_lean_module_manifest.lean", path],
                               cwd=PACKAGE, capture_output=True, check=True)
                result = subprocess.run(["lake", "env", "lean", client], cwd=package, text=True,
                                        capture_output=True, check=True)
                signatures.append(result.stdout)
            self.assertNotEqual(*commitments)
            self.assertIn(name, signatures[0])
            self.assertEqual(*signatures)

    def test_dependency_edit_after_extraction_invalidates_capture(self):
        with TemporaryDirectory() as directory:
            package = Path(directory)
            (package / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (package / "lakefile.toml").write_text('name = "probe"\n[[lean_lib]]\nname = "Mettapedia"\n')
            modules = package / "Mettapedia"
            modules.mkdir()
            provider = modules / "Provider.lean"
            provider.write_text("module\npublic theorem witness : True := True.intro\n")
            (modules / "Client.lean").write_text(
                "module\npublic import Mettapedia.Provider\npublic theorem client : True := witness\n")
            subprocess.run(["lake", "build", "+Mettapedia.Client:olean"], cwd=package, capture_output=True, check=True)
            run = manifest.run_tool
            def edit_after_read(name, *args, **kwargs):
                result = run(name, *args, **kwargs)
                if name == "extract_lean_index.lean":
                    provider.write_text(provider.read_text() + "public theorem later : True := trivial\n")
                return result
            with patch.object(manifest, "PACKAGE", package), patch.object(manifest, "run_tool", edit_after_read):
                with self.assertRaises(subprocess.CalledProcessError) as refused:
                    capture(["Mettapedia.Client"])
                self.assertIn("--no-build", refused.exception.cmd)
                self.assertIn("later", provider.read_text())

            def rebuild_during_validation(packet):
                self.assertEqual(packet["roots"], ["Mettapedia.Client"])
                provider.write_text(provider.read_text() + "public theorem concurrent : True := trivial\n")
                subprocess.run(["lake", "build", "+Mettapedia.Client:olean"],
                               cwd=package, capture_output=True, check=True)

            subprocess.run(["lake", "build", "+Mettapedia.Client:olean"],
                           cwd=package, capture_output=True, check=True)
            with patch.object(manifest, "PACKAGE", package):
                with self.assertRaisesRegex(ValueError, "source or artifact set changed"):
                    capture(["Mettapedia.Client"], validate=rebuild_during_validation)
                self.assertEqual(capture(["Mettapedia.Client"])["roots"], ["Mettapedia.Client"])

    def test_shared_theorem_keeps_both_artifact_exports(self):
        with TemporaryDirectory() as directory:
            package = Path(directory)
            (package / "lean-toolchain").write_bytes((PACKAGE / "lean-toolchain").read_bytes())
            (package / "lakefile.toml").write_text('name = "probe"\n[[lean_lib]]\nname = "Example"\n')
            modules = package / "Example"
            modules.mkdir()
            proofs = {
                "Left": "public theorem claim (n : Nat) : n = n := rfl\n",
                "Right": "public theorem claim (n : Nat) : n = n := Eq.trans rfl rfl\n",
                "Different": "public theorem claim (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            }
            for name, contents in proofs.items():
                (modules / (name + ".lean")).write_text("module\n" + contents)
            subprocess.run(
                ["lake", "build", *[f"+Example.{name}:olean" for name in proofs]],
                cwd=package, capture_output=True, check=True,
            )
            with patch.object(manifest, "PACKAGE", package):
                packet = capture(["Example.Left", "Example.Right"])
                self.assertEqual(packet["sharedTheorems"], ["claim"])
                for name in ("Example.Left", "Example.Right"):
                    provider = next(row for row in packet["providers"] if row["name"] == name)
                    self.assertIn("claim", [d["name"] for d in provider["declarations"]])
                parts = package / ".lake/build/lib/lean/Example"
                request = package / "incompatible.json"
                request.write_text(json.dumps([{"name": "claim", "providers": [
                    {"name": f"Example.{name}", "olean": str(parts / (name + ".olean"))}
                    for name in ("Left", "Different")
                ]}]))
                with self.assertRaises(subprocess.CalledProcessError):
                    manifest.run_tool("extract_lean_index.lean", "--shared-theorems", request)
            path = package / "catalogue.json"
            path.write_text(json.dumps(packet))
            subprocess.run(["lake", "env", "lean", "--run", TOOLS / "check_lean_module_manifest.lean", path],
                           cwd=PACKAGE, capture_output=True, check=True)
            ownership = json.loads(manifest.run_tool("check_lean_module_manifest.lean", "--owner", "claim", path))
            self.assertEqual(ownership["status"], "conflict")
            self.assertEqual({row["provider"] for row in ownership["owners"]}, {"Example.Left", "Example.Right"})
            digests = {row["name"]: row["digest"] for row in packet["providers"]}
            self.assertEqual({row["provider"]: row["commitment"] for row in ownership["owners"]},
                             {name: digests[name] for name in ("Example.Left", "Example.Right")})
            missing = json.loads(manifest.run_tool("check_lean_module_manifest.lean", "--owner", "absentClaim", path))
            self.assertEqual(missing["status"], "missing")
            conflicting = deepcopy(packet)
            conflicting.pop("sharedTheorems")
            path.write_text(json.dumps(conflicting))
            result = subprocess.run(
                ["lake", "env", "lean", "--run", TOOLS / "check_lean_module_manifest.lean", path],
                cwd=PACKAGE, capture_output=True, text=True,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("conflicting declaration origins", result.stderr)

    def test_tactic_family_and_conflicts(self):
        names = ["Mettapedia.Tools.KernelReflexivity", "Mettapedia.Tools.KernelListChecks"]
        packet = capture(names)
        current = {row["name"]: row for row in packet["providers"]}
        self.assertIn("Lean", current)
        self.assertTrue(any(d["name"].endswith("all_append_of_true") for d in current[names[1]]["declarations"]))
        self.check_conflicts(names, packet)

    def test_mathematical_family_and_conflicts(self):
        names = ["Mettapedia.GSLT.Core.PredicateInvariance", "Mettapedia.GSLT.Core.Separation"]
        packet = capture(names)
        current = {row["name"]: row for row in packet["providers"]}
        for name in names:
            self.assertTrue(any(e["isExported"] and e["provider"] == "Mettapedia.GSLT.Core.NonFactorization"
                                for e in current[name]["imports"]))
        self.check_conflicts(names, packet)

    def check_conflicts(self, names, packet):
        current = {row["name"]: row for row in packet["providers"]}
        for name in names:
            occurrences = [e for e in current[name]["imports"] if e["provider"] == "Init"]
            self.assertEqual([e["isMeta"] for e in occurrences], [False, True])
            self.assertEqual(occurrences[0]["digest"], occurrences[1]["digest"])

        with TemporaryDirectory() as directory:
            path = Path(directory) / "manifest.json"
            def check(value):
                path.write_text(json.dumps(value))
                return subprocess.run(["lake", "env", "lean", "--run", TOOLS/"check_lean_module_manifest.lean", path],
                                      cwd=PACKAGE, capture_output=True, text=True)
            result = check(packet)
            self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
            self.assertIn("Checked 2 roots", result.stdout)

            conflict = deepcopy(packet)
            conflict["providers"].append(deepcopy(conflict["providers"][0]))
            stale = deepcopy(packet)
            provider = next(p for p in stale["providers"] if p["name"] == "Init")
            first, *rest = provider["digest"]
            provider["digest"] = [first ^ 1, *rest]
            absent = deepcopy(packet)
            absent["providers"] = [p for p in absent["providers"] if p["name"] != "Init"]
            unordered = deepcopy(packet)
            next(p for p in unordered["providers"] if p["name"] == names[1])["imports"].reverse()
            legacy = deepcopy(packet)
            next(p for p in legacy["providers"] if p["name"] == "Init")["moduleSystem"] = False
            shadowed = deepcopy(packet)
            a, b = [next(p for p in shadowed["providers"] if p["name"] == n) for n in names]
            b["declarations"].append(deepcopy(a["declarations"][0]))
            for value, reason in [(conflict, "conflicting providers"), (stale, "unresolved import"),
                                  (absent, "unresolved import"), (unordered, "unordered header"),
                                  (shadowed, "conflicting declaration origins"),
                                  (legacy, "imports legacy provider Init")]:
                with self.subTest(reason=reason):
                    result = check(value)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(reason, result.stderr + result.stdout)

            # A different public flag can describe another valid module. Check it
            # against the actual public header to distinguish the two snapshots.
            other = deepcopy(packet)
            edge = next(p for p in other["providers"] if p["name"] == names[1])["imports"][-1]
            edge["isExported"] = not edge["isExported"]
            self.assertEqual(check(other).returncode, 0)
            result = subprocess.run([sys.executable, TOOLS/"lean_module_manifest.py", "check", path],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("differs from the checked artifacts", result.stderr)


if __name__ == "__main__":
    unittest.main()
