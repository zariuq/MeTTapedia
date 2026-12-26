#!/usr/bin/env python3
"""Unit and isolated Lean 4.36 fixture tests for tools/lean_index.py and extract_lean_index.lean."""

from __future__ import annotations

from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_index  # noqa: E402
from qualified_lean_snapshot import capture as capture_qualified  # noqa: E402


EXTRACTOR = Path(__file__).resolve().with_name("extract_lean_index.lean")


def resolve_lean_436() -> tuple[str, str]:
    """Find Lean executable and sysroot from active environment or sibling Mettapedia toolchain."""
    cwd = Path.cwd()
    # Prefer `lean` on PATH (works automatically under `lake env` or repo toolchain).
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=cwd).strip()
    return str(Path(prefix) / "bin" / "lean"), prefix


def compile_fixture(
    lean_bin: str,
    lean_prefix: str,
    root: Path,
    rel_lean: str,
    code: str,
    *,
    olean_out: Path | None = None,
    lean_path_roots: list[Path] | None = None,
) -> tuple[Path, Path]:
    src = root / rel_lean
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_text(code, encoding="utf-8")
    out = olean_out if olean_out is not None else src.with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    lpaths = lean_path_roots if lean_path_roots is not None else [root]
    env = {
        **os.environ,
        "LEAN_SYSROOT": lean_prefix,
        "LEAN_PATH": os.pathsep.join(str(p) for p in lpaths),
    }
    proc = subprocess.run(
        [lean_bin, "--root", str(root), str(src), "-o", str(out)],
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(f"failed to compile {rel_lean}:\n{proc.stdout}\n{proc.stderr}")
    return src, out


def write_lake_trace(
    olean_path: Path,
    *,
    output_hash: str,
    inputs: list[list[object]],
    trace_output_hash: str | None = None,
) -> None:
    olean_path.with_suffix(".olean.hash").write_text(output_hash + "\n", encoding="utf-8")
    t_out = trace_output_hash if trace_output_hash is not None else output_hash
    trace_obj = {
        "outputs": {"o": [f"{t_out}.olean"]},
        "inputs": inputs,
    }
    olean_path.with_suffix(".trace").write_text(json.dumps(trace_obj), encoding="utf-8")


def run_cli(*argv: str) -> dict:
    parser = lean_index.build_parser()
    args = parser.parse_args(list(argv))
    return lean_index.dispatch(args)


class SourceScannerTests(unittest.TestCase):
    def test_names_are_read_completely_and_namespaces_close_by_components(self):
        with TemporaryDirectory(prefix="lean-idx-names-") as tmp:
            source = Path(tmp) / "Names.lean"
            source.write_text("""namespace A.B.C
theorem forall₂_append : True := trivial
def Γ.map' := 1
end C
structure «two words».S₁ where
end A.B
@[simp] theorem last? : True := trivial
/- theorem commented : True := trivial -/
""", encoding="utf-8")
            names = [d["userName"] for d in lean_index.scan_source_only_file("Names", source)["decls"]]
            self.assertEqual(names, ["A.B.C.forall₂_append", "A.B.C.Γ.map'", "A.B.«two words».S₁", "last?"])

    def test_an_end_closes_the_innermost_scope_of_its_name(self):
        with TemporaryDirectory(prefix="lean-idx-scopes-") as tmp:
            source = Path(tmp) / "Scopes.lean"
            source.write_text("""module

theorem hidden : True := trivial
@[expose] public section
namespace A.B
section B
theorem first : True := trivial
end B
noncomputable section
mutual
theorem second : True := trivial
theorem third : True := trivial
end
theorem fourth : True := trivial
end
theorem fifth : True := trivial
end A.B
theorem sixth : True := trivial
end
theorem hiddenAgain : True := trivial
""", encoding="utf-8")
            found = lean_index.scan_source_only_file("Scopes", source)["decls"]
            self.assertEqual([(d["userName"], d["visibility"]) for d in found],
                             [("hidden", "private"), ("A.B.first", "public"), ("A.B.second", "public"),
                              ("A.B.third", "public"), ("A.B.fourth", "public"), ("A.B.fifth", "public"),
                              ("sixth", "public"), ("hiddenAgain", "private")])


class ImportWitnessTests(unittest.TestCase):
    def test_repeated_imports_keep_the_occurrence_that_granted_each_permission(self):
        with closing(sqlite3.connect(":memory:")) as conn:
            conn.row_factory = sqlite3.Row
            conn.executescript(lean_index.SCHEMA_SQL)
            conn.executemany(
                "INSERT INTO modules(module_name,module_system,coverage_state,object_path,snapshot_id) "
                "VALUES (?,1,'compiled',?,'witness-fixture')",
                [(name, name + ".olean") for name in ("Root", "Bridge", "Leaf", "Other")],
            )
            conn.executemany(
                "INSERT INTO module_imports(importer,provider,import_order,is_public,is_meta,import_all) "
                "VALUES (?,?,?,?,?,?)",
                [("Root", "Bridge", 0, 0, 0, 0), ("Root", "Bridge", 1, 0, 1, 1),
                 ("Bridge", "Leaf", 0, 0, 0, 0)],
            )
            scope = lean_index.compute_caller_visible_closure(conn, "Root")

            def observe(module, phase, private=False):
                decl = dict(module=module, is_private=private, is_meta=False,
                            kernel_kind="defn", provenance="compiled_snapshot")
                return lean_index.attach_import_suggestion(decl, scope, phase)["caller_visibility"]

            bridge = observe("Bridge", "meta")
            self.assertEqual(bridge["visible_via"], bridge["phase_via"])
            self.assertEqual(bridge["visible_via_import_orders"], [0])
            self.assertEqual(bridge["phase_via_import_orders"], [1])
            self.assertEqual(observe("Bridge", "name", private=True)["visible_via_import_orders"], [1])

            leaf = observe("Leaf", "meta")
            self.assertEqual(leaf["visible_via"], ["Root", "Bridge", "Leaf"])
            self.assertEqual(leaf["visible_via_import_orders"], [1, 0])
            self.assertEqual(leaf["phase_via_import_orders"], [1, 0])
            self.assertIsNone(observe("Leaf", "runtime")["phase_via_import_orders"])
            self.assertIsNone(observe("Other", "name")["visible_via_import_orders"])
            self.assertEqual(observe("Root", "runtime")["phase_via_import_orders"], [])

            for position in (0, 3):
                with self.subTest(unreplayable_position=position):
                    conn.execute(
                        "INSERT INTO module_imports(importer,provider,import_order,is_public,is_meta,import_all) "
                        "VALUES ('Bridge','Other',?,0,0,0)", (position,),
                    )
                    scope = lean_index.compute_caller_visible_closure(conn, "Root")
                    unknown = observe("Leaf", "meta")
                    self.assertIsNone(unknown["already_visible"])
                    self.assertIsNone(unknown["visible_via_import_orders"])
                    self.assertEqual(unknown["reason"], "partial_import_graph")
                    conn.execute("DELETE FROM module_imports WHERE importer='Bridge' AND provider='Other'")


class AxiomEstimateTests(unittest.TestCase):
    def test_incremental_cut_preserves_unaffected_rows_and_matches_a_full_pass(self):
        with closing(sqlite3.connect(":memory:")) as conn:
            conn.row_factory = sqlite3.Row
            lean_index.init_schema(conn)
            conn.executemany("INSERT INTO symbols VALUES (?,?)", [
                (1, "root"), (2, "cycle"), (3, "oldAxiom"), (4, "unrelated"),
                (5, "propext"), (6, "newAxiom"), (7, "laterRoot"),
            ])
            conn.execute("""
                INSERT INTO decls(id, decl_name, user_name, module_name, provenance, kernel_kind,
                    decl_kind, visibility, in_public_olean, is_protected, is_private,
                    is_meta, is_generated, axioms_source)
                SELECT id, name, name, 'Fixture', 'compiled_snapshot',
                    CASE WHEN id = 3 THEN 'axiom' ELSE 'defn' END,
                    'def', 'public', 1, 0, 0, 0, 0, 'unknown'
                FROM symbols WHERE id <> 5
            """)
            conn.executemany("INSERT INTO decl_refs VALUES (?,?,0)",
                             [(1, 2), (2, 1), (2, 3), (4, 5), (7, 6)])
            conn.executescript("""
                CREATE TEMP TABLE wrote (id INTEGER);
                CREATE TEMP TRIGGER observe_estimate AFTER UPDATE OF estimated_axioms_json ON decls
                BEGIN INSERT INTO wrote VALUES (NEW.id); END;
            """)

            def observations():
                return [tuple(row) for row in conn.execute("""
                    SELECT id, estimated_axioms_json, estimated_nonstandard_axioms_json,
                        estimated_axioms_source FROM decls ORDER BY id
                """)]

            def match_full(changed):
                conn.execute("DELETE FROM wrote")
                lean_index.compute_graph_axiom_estimates_sql(conn, changed_declarations=changed)
                self.assertNotIn(4, {row[0] for row in conn.execute("SELECT id FROM wrote")})
                observed = observations()
                lean_index.compute_graph_axiom_estimates_sql(conn)
                self.assertEqual(observed, observations())
                return {row[0]: json.loads(row[1]) for row in observed}

            lean_index.compute_graph_axiom_estimates_sql(conn)
            self.assertEqual(json.loads(observations()[0][1]), ["oldAxiom"])

            conn.execute("DELETE FROM decl_refs WHERE src_id = 2 AND dst_id = 3")
            conn.execute("UPDATE decls SET kernel_kind = 'axiom' WHERE id = 6")
            estimates = match_full({2, 6})
            self.assertEqual(estimates[1], [])
            self.assertEqual(estimates[7], ["newAxiom"])

            conn.execute("DELETE FROM decls WHERE id = 6")
            estimates = match_full({6})
            self.assertEqual(estimates[7], [])
            self.assertEqual(estimates[4], ["propext"])


class LeanIndexTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean_bin, cls.lean_prefix = resolve_lean_436()

    def test_true_visibility_kind_spans_type_heads_and_axioms(self):
        with TemporaryDirectory(prefix="lean-idx-vis-") as tmp:
            root = Path(tmp)
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Fix/Mod.lean",
                """module

public axiom pubAx : Prop
axiom privAx : Prop

public section

namespace Fix

public def opaqueDef (n : Nat) : Nat := n + 1
@[expose] public def exposedDef (n : Nat) : Nat := n + 2
protected def protDef (n : Nat) : Nat := n + 3
private def privHelper (n : Nat) : Nat := n + 4
abbrev myAbbrev := Nat
structure MyStruct where
  x : Nat
class MyClass (α : Type) where
  val : α
instance : MyClass Nat where
  val := 0
public opaque pubOpaque : Nat := 7
public meta def pubMeta (n : Nat) : Nat := n + 1
public theorem pubThm : (True ∧ True) = True :=
  propext (Iff.intro (fun _ => True.intro) (fun h => ⟨h, h⟩))
public theorem usesPubAx : pubAx → pubAx := fun h => h
private theorem privPropext : (True ∧ True) = True :=
  propext (Iff.intro (fun _ => True.intro) (fun h => ⟨h, h⟩))
private theorem privNative : 1 + 1 = 2 := by native_decide

end Fix
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Fix/Legacy.lean",
                """namespace FixLegacy
def legDef (n : Nat) : Nat := n + 1
protected def legProt (n : Nat) : Nat := n + 2
private def legPriv (n : Nat) : Nat := n + 3
theorem legThm : 1 + 1 = 2 := rfl
end FixLegacy
""",
            )

            db = root / "index.sqlite"
            res = run_cli(
                "build",
                "--db", str(db),
                "--olean-root", f"fix={root}",
                "--source-root", f"fix={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
                "--batch-size", "1",
            )
            self.assertEqual(res["refresh_stats"]["extracted_modules"], 2)
            self.assertEqual(res["coverage_summary"]["compiled_module_system"], 1)
            self.assertEqual(res["coverage_summary"]["compiled_legacy"], 1)

            # Verify public theorem and unexposed public def are NOT misclassified as axioms!
            pub_thm = run_cli("show", "--db", str(db), "Fix.pubThm")["results"]["item"]
            self.assertEqual(pub_thm["decl_kind"], "theorem")
            self.assertEqual(pub_thm["kernel_kind"], "theorem")
            self.assertEqual(pub_thm["visibility"], "public")
            self.assertTrue(pub_thm["in_public_olean"])
            self.assertEqual(pub_thm["head_const"], "Eq")
            self.assertEqual(pub_thm["axioms_source"], "exported_ext")
            self.assertEqual(pub_thm["axioms"], ["propext"])
            self.assertEqual(pub_thm["nonstandard_axioms"], [])
            self.assertIsNone(pub_thm["estimated_axioms"])
            self.assertIsNotNone(pub_thm["span"])
            self.assertGreater(pub_thm["span"]["start_line"], 15)

            opaque_def = run_cli("show", "--db", str(db), "Fix.opaqueDef")["results"]["item"]
            self.assertEqual(opaque_def["decl_kind"], "def")
            self.assertEqual(opaque_def["kernel_kind"], "def")
            self.assertEqual(opaque_def["visibility"], "public")
            self.assertFalse(opaque_def["is_exposed"])

            exposed_def = run_cli("show", "--db", str(db), "Fix.exposedDef")["results"]["item"]
            self.assertEqual(exposed_def["decl_kind"], "def")
            self.assertTrue(exposed_def["is_exposed"])

            prot_def = run_cli("show", "--db", str(db), "Fix.protDef")["results"]["item"]
            self.assertEqual(prot_def["visibility"], "protected")
            self.assertTrue(prot_def["is_protected"])

            self.assertEqual(run_cli("show", "--db", str(db), "Fix.myAbbrev")["results"]["item"]["decl_kind"], "abbrev")
            self.assertEqual(run_cli("show", "--db", str(db), "Fix.MyStruct")["results"]["item"]["decl_kind"], "structure")
            self.assertEqual(run_cli("show", "--db", str(db), "Fix.MyClass")["results"]["item"]["decl_kind"], "class")
            self.assertEqual(run_cli("show", "--db", str(db), "Fix.instMyClassNat")["results"]["item"]["decl_kind"], "instance")
            self.assertEqual(run_cli("show", "--db", str(db), "Fix.pubOpaque")["results"]["item"]["decl_kind"], "opaque")
            self.assertTrue(run_cli("show", "--db", str(db), "Fix.pubMeta")["results"]["item"]["is_meta"])

            uses_ax = run_cli("show", "--db", str(db), "Fix.usesPubAx")["results"]["item"]
            self.assertEqual(uses_ax["axioms_source"], "exported_ext")
            self.assertEqual(uses_ax["nonstandard_axioms"], ["pubAx"])
            self.assertTrue(uses_ax["has_nonstandard_axioms"])

            # Private theorem in fast mode: verified axioms stay explicitly unknown;
            # graph-derived estimates are stored separately!
            priv_prop = run_cli("show", "--db", str(db), "Fix.privPropext")["results"]["item"]
            self.assertEqual(priv_prop["visibility"], "private")
            self.assertTrue(priv_prop["is_private"])
            self.assertFalse(priv_prop["is_generated"])
            self.assertEqual(priv_prop["axioms_source"], "unknown")
            self.assertIsNone(priv_prop["axioms"])
            self.assertEqual(priv_prop["estimated_axioms_source"], "graph_closure")
            self.assertIn("propext", priv_prop["estimated_axioms"])

            # Generated auxiliary names are flagged is_generated=True and excluded by default find.
            gen_default = run_cli("find", "--db", str(db), "MyStruct.recOn")["results"]["items"]
            self.assertEqual(gen_default, [])
            gen_inc = run_cli("find", "--db", str(db), "MyStruct.recOn", "--include-generated")["results"]["items"]
            self.assertEqual(len(gen_inc), 1)
            self.assertTrue(gen_inc[0]["is_generated"])

            # Checked-axiom pass populates private theorem verified axioms (incl. native_decide).
            db_chk = root / "index-checked.sqlite"
            run_cli(
                "build",
                "--db", str(db_chk),
                "--olean-root", f"fix={root}",
                "--source-root", f"fix={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
                "--check-axioms",
            )
            priv_nat = run_cli("show", "--db", str(db_chk), "Fix.privNative")["results"]["item"]
            self.assertEqual(priv_nat["axioms_source"], "checked_collect")
            self.assertTrue(priv_nat["has_nonstandard_axioms"])
            self.assertTrue(any("ofReduceBool" in a or "native_decide" in a for a in priv_nat["nonstandard_axioms"]))
            self.assertIsNone(priv_nat["estimated_axioms"])

            full = run_cli("show", "--db", str(db), "--expression", "both", "--lean", self.lean_bin,
                           "Fix.opaqueDef")["results"]["item"]["expression"]
            self.assertEqual(full["status"], "checked_artifact")
            self.assertIn("forallE", full["type"])
            self.assertIn("lam", full["value"])
            private_part = (root / "Fix/Mod.olean.private")
            before = private_part.stat()
            os.utime(private_part, ns=(before.st_atime_ns, before.st_mtime_ns + 1_000_000_000))
            displaced = run_cli("show", "--db", str(db), "--expression", "value", "--lean", self.lean_bin,
                                "Fix.opaqueDef")["results"]["item"]["expression"]
            self.assertEqual(displaced, {"status": "artifact_displaced"})

    def test_caller_visible_closure_import_suggestions_deps_used_by_and_empty_results(self):
        with TemporaryDirectory(prefix="lean-idx-graph-") as tmp:
            root = Path(tmp)
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Chain/A.lean",
                """module

@[expose] public section
def baseVal : Nat := 42
public meta def baseMeta : Nat := 7
private def baseSecret : Nat := 99
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Chain/B.lean",
                """module

public import Chain.A

@[expose] public section
def midVal : Nat := baseVal + 1
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Chain/C.lean",
                """module

import Chain.A

public section
def hiddenMid : Nat := baseVal + 2
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Chain/TopPub.lean",
                """module

public import Chain.B

@[expose] public section
def topPub : Nat := midVal + 1
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Chain/TopHidden.lean",
                """module

public import Chain.C

@[expose] public section
def topHidden : Nat := hiddenMid + 1
""",
            )

            db = root / "index.sqlite"
            run_cli(
                "build",
                "--db", str(db),
                "--olean-root", f"chain={root}",
                "--source-root", f"chain={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )

            # Default find returns only public compiled decls (excludes baseSecret).
            secret_default = run_cli("find", "--db", str(db), "baseSecret")["results"]["items"]
            self.assertEqual(secret_default, [])
            secret_inc = run_cli(
                "find", "--db", str(db), "baseSecret", "--include-private", "--for-module", "Chain.TopPub"
            )["results"]["items"]
            self.assertEqual(len(secret_inc), 1)
            self.assertFalse(secret_inc[0]["caller_visibility"]["already_visible"])
            self.assertEqual(secret_inc[0]["caller_visibility"]["reason"], "private_declaration_not_publicly_importable")
            self.assertIsNone(secret_inc[0]["caller_visibility"]["import_suggestion"])

            # Chain.TopPub reaches Chain.A transitively via public import Chain.B -> public import Chain.A.
            vis_pub = run_cli("find", "--db", str(db), "baseVal", "--for-module", "Chain.TopPub")["results"]["items"][0]
            self.assertTrue(vis_pub["caller_visibility"]["already_visible"])
            self.assertEqual(vis_pub["caller_visibility"]["visible_via"], ["Chain.TopPub", "Chain.B", "Chain.A"])
            self.assertIsNone(vis_pub["caller_visibility"]["import_suggestion"])

            # Chain.TopHidden imports Chain.C, which privately imports Chain.A -> NOT visible in Chain.TopHidden!
            vis_hid = run_cli("find", "--db", str(db), "baseVal", "--for-module", "Chain.TopHidden")["results"]["items"][0]
            self.assertFalse(vis_hid["caller_visibility"]["already_visible"])
            self.assertEqual(vis_hid["caller_visibility"]["import_suggestion"], "import Chain.A")
            self.assertEqual(vis_hid["caller_visibility"]["public_import_suggestion"], "public import Chain.A")

            # A declaration marked meta only needs an ordinary import for local metaprograms.
            vis_meta = run_cli("find", "--db", str(db), "baseMeta", "--for-module", "Chain.TopHidden")["results"]["items"][0]
            self.assertFalse(vis_meta["caller_visibility"]["already_visible"])
            self.assertEqual(vis_meta["caller_visibility"]["import_suggestion"], "import Chain.A")
            self.assertEqual(vis_meta["caller_visibility"]["public_import_suggestion"], "public import Chain.A")

            # Decl-level deps & used-by across modules.
            d_deps = run_cli("deps", "--db", str(db), "midVal", "--level", "decl")["results"]
            self.assertTrue(d_deps["found"])
            self.assertIn("baseVal", {n["decl_name"] for n in d_deps["nodes"]})

            d_used = run_cli("used-by", "--db", str(db), "baseVal", "--level", "decl", "--depth", "0")["results"]
            used_names = {n["decl_name"] for n in d_used["nodes"]}
            self.assertIn("midVal", used_names)
            self.assertIn("topPub", used_names)

            # Empty / unknown query results return clean structured JSON without errors.
            empty_find = run_cli("find", "--db", str(db), "DefinitelyNonexistentSymbolXYZ")["results"]
            self.assertEqual(empty_find["total_matches"], 0)
            self.assertEqual(empty_find["items"], [])
            empty_show = run_cli("show", "--db", str(db), "NoSuchModuleOrDecl")["results"]
            self.assertFalse(empty_show["found"])
            empty_deps = run_cli("deps", "--db", str(db), "NoSuchModule")["results"]
            self.assertFalse(empty_deps["found"])
            self.assertEqual(empty_deps["nodes"], [])
            self.assertEqual(empty_deps["edges"], [])

    def test_import_suggestions_match_lean_name_and_execution_phases(self):
        with TemporaryDirectory(prefix="lean-index-phases-") as work:
            root = Path(work)
            def build(name, contents):
                compile_fixture(self.lean_bin, self.lean_prefix, root, f"Phase/{name}.lean", contents)

            build("Base", "module\nnamespace Phase\npublic def ordinary (n : Nat) := n + 1\n"
                          "public meta def staged (n : Nat) := n + 2\nprivate def secret (n : Nat) := n + 3\nend Phase\n")
            build("Hidden", "module\nimport Phase.Base\n")
            build("Forward", "module\npublic import Phase.Base\n")
            build("OrdinaryPublic", "module\npublic import Phase.Hidden\n")
            build("MetaBranch", "module\nimport all Phase.Hidden\n")
            build("OrdinaryBranch", "module\nimport all Phase.Hidden\n")
            build("LegacyBase", "namespace Phase\ndef legacy (n : Nat) := n + 4\nend Phase\n")
            callers = {"Ordinary": "module\nimport Phase.Base", "Meta": "module\nmeta import Phase.Base",
                       "All": "module\nimport all Phase.Base",
                       "Both": "module\nimport Phase.Base\nmeta import Phase.Base",
                       "PrivateIR": "module\nmeta import Phase.Hidden\nimport Phase.Base",
                       "Forwarded": "module\nmeta import Phase.Forward",
                       "Legacy": "import Phase.Hidden"}
            public = "module\npublic import Phase.OrdinaryPublic\n"
            staged = "meta import all Phase.MetaBranch\n"
            ordinary = "import all Phase.OrdinaryBranch\n"
            callers.update(HotFirst=public + staged + ordinary, ColdFirst=public + ordinary + staged)
            for name, header in callers.items():
                build(name, header + "\n")
            db = root / "index.sqlite"
            run_cli("build", "--db", str(db), "--olean-root", f"phase={root}", "--source-root", f"phase={root}",
                    "--lean", self.lean_bin)

            def access(caller, name, phase):
                item = run_cli("show", "--db", str(db), "Phase." + name, "--for-module", "Phase." + caller,
                               "--phase", phase)["results"]["item"]
                return item["caller_visibility"]

            env = {**os.environ, "LEAN_PATH": str(root), "LEAN_SYSROOT": self.lean_prefix}
            probe = root / "Probe.lean"
            uses = {"name": "#check Phase.{}", "runtime": "def use (n : Nat) := Phase.{} n",
                    "meta": "meta def use (n : Nat) := Phase.{} n\n#eval use 3"}
            for caller, header in callers.items():
                for name in ("ordinary", "staged", "secret"):
                    for phase, use in uses.items():
                        with self.subTest(caller=caller, name=name, phase=phase):
                            probe.write_text(header + "\n" + use.format(name) + "\n")
                            proc = subprocess.run([self.lean_bin, "--root", root, probe], env=env, capture_output=True)
                            result = access(caller, name, phase)
                            self.assertIs(result["already_visible"], proc.returncode == 0, proc.stdout + proc.stderr)
            self.assertEqual(access("Ordinary", "ordinary", "meta")["import_suggestion"], "meta import Phase.Base")
            self.assertEqual(access("Meta", "ordinary", "runtime")["import_suggestion"], "import Phase.Base")
            self.assertIsNone(access("All", "staged", "runtime")["import_suggestion"])
            self.assertEqual(access("Ordinary", "legacy", "name")["reason"], "module_requires_modular_provider")
            self.assertIsNone(access("Unknown", "ordinary", "name")["already_visible"])

    def test_qualified_dependency_scope_uses_the_workspaces_actual_provider(self):
        repository = EXTRACTOR.parents[1]
        git_dir = subprocess.check_output(["git", "rev-parse", "--absolute-git-dir"], cwd=repository, text=True).strip()
        with TemporaryDirectory() as work:
            root = Path(work)
            app, lib = root/"app", root/"library"
            for project, namespace in [(app, "Application"), (lib, "Library")]:
                (project/namespace).mkdir(parents=True)
                (project/"lean-toolchain").write_bytes((repository/"lean/mettapedia/lean-toolchain").read_bytes())
                requires = '[[require]]\nname = "library"\npath = "../library"\n' if project == app else ""
                (project/"lakefile.toml").write_text(f'name = "{project.name}"\n{requires}[[lean_lib]]\nname = "{namespace}"\n')
            (lib/"Library/Input.lean").write_text("module\npublic def libraryValue : Nat := 7\n")
            (lib/"Library/position α.lean").write_text("module\npublic def spacedValue : Nat := 5\n")
            (app/"Application/Deep").mkdir()
            (app/"Application/Deep/Item.lean").write_text("module\npublic def ordinaryValue : Nat := 2\n")
            (app/"Application/Deep.Item.lean").write_text("module\npublic def dottedValue : Nat := 3\n")
            (app/"Application/Use.lean").write_text(
                "module\nimport Library.Input\nimport Library.«position α»\n"
                "import Application.Deep.Item\nimport Application.«Deep.Item»\n"
                "public def client := libraryValue + spacedValue + ordinaryValue + dottedValue\n")
            (app/"Application/Extra.lean").write_text("module\npublic def separate : Nat := 1\n")
            subprocess.run([Path(self.lean_bin).with_name("lake"), "build", "Application.Use", "Application.Extra"],
                           cwd=app, capture_output=True, check=True)
            with patch.dict(os.environ, {"GIT_DIR": git_dir}):
                data = capture_qualified(app, ["+Application.Use:olean"], "Application", {"Library": lib})
                other = root/"unselected"
                shutil.copytree(lib, other)
                with self.assertRaisesRegex(ValueError, "Lake's selected provider"):
                    capture_qualified(app, ["+Application.Use:olean"], "Application", {"Library": other})
            self.assertEqual({r[0] for r in data["modules"]}, {"Application.Use", "Application.Deep.Item",
                                                               "Application.«Deep.Item»"})
            self.assertEqual({r[0] for r in data["dependencies"][0]["modules"]}, {"Library.Input", "Library.«position α»"})
            snap = root/"snapshot.json"
            snap.write_text(json.dumps(data))
            db = root/"index.sqlite"
            run_cli("build", "--db", str(db), "--snapshot", str(snap), "--source-root", f"Application={app}",
                    "--olean-root", f"Application={app/'.lake/build/lib/lean'}", "--lean", self.lean_bin)
            hit = run_cli("show", "--db", str(db), "libraryValue")["results"]["item"]
            self.assertEqual((hit["package"], hit["module_coverage_state"]), ("Library", "compiled"))
            for name, module in [("ordinaryValue", "Application.Deep.Item"), ("dottedValue", "Application.«Deep.Item»"),
                                 ("spacedValue", "Library.«position α»")]:
                row = run_cli("show", "--db", str(db), name, "--expression", "type")["results"]["item"]
                self.assertEqual((row["module"], row["expression"]["status"]), (module, "checked_artifact"))
            extra = run_cli("show", "--db", str(db), "separate", "--expression", "type",
                            "--lean", self.lean_bin)["results"]["item"]
            self.assertEqual(extra["module_coverage_state"], "outside_qualified_snapshot")
            self.assertEqual(extra["expression"]["status"], "indexed_artifact")
            published = run_cli("coverage", "--db", str(db))["snapshot"]["snapshot_id"]
            for wrong in [dict(lean_version=data["lean_version"] + " different build"),
                          dict(toolchain="leanprover/lean4:v4.33.1")]:
                snap.write_text(json.dumps({**data, **wrong}))
                with self.assertRaisesRegex(ValueError, "snapshot compiler"):
                    run_cli("refresh", "--db", str(db), "--snapshot", str(snap),
                            "--source-root", f"Application={app}", "--olean-root", f"Application={app/'.lake/build/lib/lean'}",
                            "--lean", self.lean_bin)
                self.assertEqual(run_cli("show", "--db", str(db), "dottedValue")["snapshot"]["snapshot_id"], published)

    def test_why_rebuild_observed_traces_vs_hypothetical_predictions(self):
        with TemporaryDirectory(prefix="lean-idx-why-") as tmp:
            root = Path(tmp)
            _, o_a = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Why/A.lean",
                """module

@[expose] public section
def aVal : Nat := 1
public theorem aThm : aVal = 1 := rfl
""",
            )
            _, o_b = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Why/B.lean",
                """module

public import Why.A

@[expose] public section
theorem bThm : aVal = 1 := aThm
""",
            )
            _, o_c = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Why/C.lean",
                """module

public import Why.B

@[expose] public section
theorem cThm : aVal = 1 := bThm
""",
            )
            _, o_priv = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Why/PrivImp.lean",
                """module

import Why.A

@[expose] public section
def privWrapper : Nat := 5
""",
            )
            _, o_priv_cons = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Why/PrivCons.lean",
                """module

public import Why.PrivImp

@[expose] public section
def privConsVal : Nat := privWrapper + 1
""",
            )
            _, o_leg = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Why/LegacyD.lean",
                """import Why.A

theorem legThm : aVal = 1 := aThm
""",
            )

            # Attach synthetic Lake traces matching report_lean_trace_mismatches.py,
            # including an observed mixed-fingerprint mismatch on Why.A:importArts!
            write_lake_trace(o_a, output_hash="1111111111111111", inputs=[])
            write_lake_trace(
                o_b,
                output_hash="2222222222222222",
                inputs=[["dependencies", [["Why.A:importArts", "aaaaaaaaaaaaaaaa"]]]],
            )
            write_lake_trace(
                o_priv,
                output_hash="3333333333333333",
                inputs=[["dependencies", [["Why.A:importArts", "bbbbbbbbbbbbbbbb"]]]],
            )
            write_lake_trace(
                o_leg,
                output_hash="4444444444444444",
                inputs=[["dependencies", [["Why.A:importAllArts", "cccccccccccccccc"]]]],
            )
            # Unlinked trace on Why.C (trace output disagrees with .olean.hash)
            write_lake_trace(
                o_c,
                output_hash="5555555555555555",
                trace_output_hash="6666666666666666",
                inputs=[["dependencies", [["Why.B:importArts", "dddddddddddddddd"]]]],
            )

            db = root / "index.sqlite"
            run_cli(
                "build",
                "--db", str(db),
                "--olean-root", f"why={root}",
                "--source-root", f"why={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )

            # 1) Proof-only edit on module Why.A:
            #    - Observed section catches the mixed fingerprint on Why.A:importArts!
            #    - Hypothetical section predicts 0 module-system rebuilds, ONLY Why.LegacyD!
            why_proof = run_cli("why-rebuild", "--db", str(db), "Why.A", "--edit", "proof-only")["results"]
            obs = why_proof["observed"]
            hyp = why_proof["hypothetical"]
            self.assertEqual(obs["provider_trace_status"], "matched_trace")
            self.assertEqual(len(obs["mixed_import_fingerprints"]), 1)
            self.assertEqual(obs["mixed_import_fingerprints"][0]["facet"], "importArts")
            self.assertEqual(hyp["predicted_rebuilt_module_system_count"], 0)
            self.assertEqual([r["consumer"] for r in hyp["rebuilt_consumers"]], ["Why.LegacyD"])
            stopped_names = {s["consumer"] for s in hyp["stopped_at_module_boundary"]}
            self.assertIn("Why.B", stopped_names)
            self.assertIn("Why.PrivImp", stopped_names)

            # 2) Public-interface edit on Why.A propagates to Why.B, Why.C, Why.LegacyD, Why.PrivImp
            #    (stopping at Why.PrivImp's private import without forcing Why.PrivCons).
            why_pub = run_cli("why-rebuild", "--db", str(db), "Why.A", "--edit", "public-interface")["results"]
            rebuilt_pub = {r["consumer"] for r in why_pub["hypothetical"]["rebuilt_consumers"]}
            self.assertEqual(rebuilt_pub, {"Why.B", "Why.C", "Why.LegacyD", "Why.PrivImp"})

            # 3) Axiom change propagates transitively across module boundaries.
            why_ax = run_cli(
                "why-rebuild", "--db", str(db), "Why.A", "--edit", "axiom-change", "--target", "Why.C"
            )["results"]
            self.assertTrue(why_ax["hypothetical"]["target_explanation"]["predicted_rebuild"])
            for target, depth, expected, reason in [
                ("Why.A", 0, True, "edited_provider"),
                ("Why.C", 1, None, "depth_limit"),
                ("Outside.Index", 64, None, "target_outside_index"),
            ]:
                item = run_cli("why-rebuild", "--db", str(db), "Why.A", "--edit", "public-interface",
                               "--target", target, "--max-depth", str(depth))["results"]["hypothetical"]
                self.assertEqual(item["target_explanation"]["predicted_rebuild"], expected)
                self.assertEqual(item["target_explanation"]["reason"], reason)

            # Verify unlinked_trace recorded accurately on Why.C
            c_mod = run_cli("show", "--db", str(db), "Why.C")["results"]["item"]
            self.assertEqual(c_mod["trace_status"], "unlinked_trace")

            # Both endpoints are compiled. Omitting their middle module must
            # leave the path unknown, whereas a shared missing Init ancestor
            # cannot change any complete route between owned modules.
            partial = root / "partial.sqlite"
            selected = root / "partial.names"
            selected.write_text("Why.A\nWhy.C\nWhy.PrivImp\nWhy.PrivCons\n")
            run_cli("build", "--db", str(partial), "--olean-root", f"why={root}",
                    "--source-root", f"why={root}", "--verified-modules", str(selected),
                    "--lean", self.lean_bin, "--extractor", str(EXTRACTOR))
            def prediction(target):
                result = run_cli("why-rebuild", "--db", str(partial), "Why.A", "--edit",
                                 "public-interface", "--target", target)
                return result["results"]["hypothetical"]["target_explanation"]
            missing = prediction("Why.C")
            self.assertIsNone(missing["predicted_rebuild"])
            self.assertEqual(missing["reason"], "incomplete_import_graph")
            self.assertEqual(missing["missing_headers"], ["Why.B"])
            self.assertIs(prediction("Why.PrivCons")["predicted_rebuild"], False)

    def test_predictions_match_lake_through_a_fresh_intermediate(self):
        with TemporaryDirectory(prefix="lean-index-traces-") as work:
            root = Path(work)
            (root / "lean-toolchain").write_bytes((EXTRACTOR.parents[1]/"lean/mettapedia/lean-toolchain").read_bytes())
            (root / "lakefile.toml").write_text('name = "cutoffs"\n[[lean_lib]]\nname = "TraceExample"\n')
            lib = root / "TraceExample"
            lib.mkdir()
            body = ("module\npublic def answer (n : Nat) := n + 4\n"
                    "public theorem pos (n : Nat) : 0 < n + 1 := Nat.succ_pos n\n")
            provider = lib / "Base.lean"
            provider.write_text(body)
            headers = {"Middle": "module\nimport TraceExample.Base",
                       "Ordinary": "module\nimport TraceExample.Middle",
                       "Legacy": "import TraceExample.Middle",
                       "Meta": "module\nmeta import TraceExample.Middle",
                       "All": "module\nimport all TraceExample.Middle"}
            for name, header in headers.items():
                (lib/(name+".lean")).write_text(header+"\n")
            def build():
                p = subprocess.run([Path(self.lean_bin).with_name("lake"), "build",
                                    *["+TraceExample."+n+":olean" for n in headers]], cwd=root,
                                   capture_output=True, text=True, check=True)
                return set(re.findall(r"^\S+ \[\d+/\d+\] Built (TraceExample\.\w+) ", p.stdout+p.stderr, re.MULTILINE))
            build()
            db = root/"index.sqlite"
            run_cli("build", "--db", str(db), "--olean-root", f"example={root/'.lake/build/lib/lean'}",
                    "--source-root", f"example={root}", "--lean", self.lean_bin)
            for edit, source in [("proof-only", body.replace("Nat.succ_pos", "Nat.zero_lt_succ")),
                                 ("meta", body.replace("n + 4", "n + 5")),
                                 ("public-interface", body+"public def extra : Nat := 7\n"),
                                 ("axiom-change", body.replace("Nat.succ_pos n",
                                                              "by have := Classical.em True; exact Nat.succ_pos n"))]:
                with self.subTest(edit=edit):
                    provider.write_text(body)
                    build()
                    provider.write_text(source)
                    actual = build()
                    why = run_cli("why-rebuild", "--db", str(db), "TraceExample.Base",
                                  "--target", "TraceExample.Legacy", "--edit", edit)["results"]["hypothetical"]
                    self.assertEqual({r["consumer"] for r in why["rebuilt_consumers"]},
                                     actual - {"TraceExample.Base"})
                    if edit == "proof-only":
                        self.assertEqual(actual, {"TraceExample.Base", "TraceExample.Legacy"})
                        self.assertEqual([s["consumer_rechecks"] for s in why["target_explanation"]["path"]],
                                         [False, True])

    def test_transactional_refresh_rollback_and_incremental_reuse(self):
        with TemporaryDirectory(prefix="lean-idx-txn-") as tmp:
            root = Path(tmp)
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Txn/One.lean",
                "module\n@[expose] public section\ndef v1 : Nat := 1\n",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Txn/Two.lean",
                "module\n@[expose] public section\ndef v2 : Nat := 2\n",
            )

            db = root / "index.sqlite"
            r1 = run_cli(
                "build",
                "--db", str(db),
                "--olean-root", f"txn={root}",
                "--source-root", f"txn={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )
            snap1 = r1["snapshot"]["snapshot_id"]
            self.assertEqual(r1["refresh_stats"]["extracted_modules"], 2)

            # Inject failure during refresh: corrupt extractor fails, DB must retain Snapshot 1 intact!
            bad_ext = root / "bad_extractor.lean"
            bad_ext.write_text('def main : IO Unit := throw (IO.userError "injected failure")\n', encoding="utf-8")
            with self.assertRaises(RuntimeError):
                run_cli(
                    "refresh",
                    "--db", str(db),
                    "--olean-root", f"txn={root}",
                    "--source-root", f"txn={root}",
                    "--lean", self.lean_bin,
                    "--extractor", str(bad_ext),
                    "--full",
                )
            after_fail = run_cli("coverage", "--db", str(db))
            self.assertEqual(after_fail["snapshot"]["snapshot_id"], snap1)
            self.assertEqual(after_fail["coverage_summary"]["total_modules"], 2)

            # Existing databases may contain the legacy auxiliary index.
            with closing(sqlite3.connect(db)) as legacy:
                legacy.execute("CREATE VIRTUAL TABLE decls_fts USING fts5(decl_name, content='decls', content_rowid='id')")
                legacy.execute("INSERT INTO decls_fts(decls_fts) VALUES ('rebuild')")
                legacy.commit()
            search_before = run_cli("find", "--db", str(db), "v")
            self.assertEqual(search_before["results"]["total_matches"], 2)

            # Incremental no-op refresh reuses both modules and retains search results.
            r2 = run_cli(
                "refresh",
                "--db", str(db),
                "--olean-root", f"txn={root}",
                "--source-root", f"txn={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )
            self.assertEqual(r2["refresh_stats"]["extracted_modules"], 0)
            self.assertEqual(r2["refresh_stats"]["reused_modules"], 2)
            self.assertEqual(run_cli("find", "--db", str(db), "v")["results"], search_before["results"])
            with closing(sqlite3.connect(db)) as refreshed:
                self.assertIsNone(refreshed.execute(
                    "SELECT name FROM sqlite_schema WHERE name = 'decls_fts'"
                ).fetchone())

            # Recompile ONLY Txn.Two -> incremental refresh extracts 1 and reuses 1.
            time.sleep(0.02)
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Txn/Two.lean",
                "module\n@[expose] public section\ndef v2 : Nat := 2\ndef v2Extra : Nat := 3\n",
            )
            r3 = run_cli(
                "refresh",
                "--db", str(db),
                "--olean-root", f"txn={root}",
                "--source-root", f"txn={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )
            self.assertEqual(r3["refresh_stats"]["extracted_modules"], 1)
            self.assertEqual(r3["refresh_stats"]["reused_modules"], 1)
            self.assertTrue(run_cli("show", "--db", str(db), "v2Extra")["results"]["found"])

            # A full publication must retain the snapshot of an open WAL reader.
            inode = db.stat().st_ino
            reader = lean_index.connect_db(db, readonly=True)
            try:
                snap = lean_index.load_active_snapshot(reader)["snapshot_id"]
                compile_fixture(self.lean_bin, self.lean_prefix, root, "Txn/Two.lean",
                                "module\npublic def v3 : Nat := 3\n")
                common = ("--db", str(db), "--olean-root", f"txn={root}", "--source-root", f"txn={root}",
                          "--lean", self.lean_bin, "--extractor", str(EXTRACTOR))
                rebuilt = run_cli("refresh", *common, "--full")
                self.assertNotEqual(rebuilt["snapshot"]["snapshot_id"], snap)
                self.assertEqual(db.stat().st_ino, inode)
                self.assertEqual(lean_index.load_active_snapshot(reader)["snapshot_id"], snap)
                self.assertIsNotNone(reader.execute("SELECT id FROM decls WHERE decl_name = 'v2Extra'").fetchone())
                self.assertTrue(run_cli("show", "--db", str(db), "v3")["results"]["found"])
            finally:
                reader.close()

            # The source-only query surface also survives a no-op refresh
            # without rescanning every unbuilt file.
            with patch.object(lean_index, "scan_source_only_file", side_effect=AssertionError("unexpected scan")):
                run_cli("refresh", *common)

            compile_fixture(self.lean_bin, self.lean_prefix, root, "Txn/Two.lean",
                            "module\npublic def v4 : Nat := 4\n")
            batches = lean_index.iter_extractor_batches
            def late_failure(*args, **kwargs):
                yield from batches(*args, **kwargs)
                raise RuntimeError("after extraction")
            with patch.object(lean_index, "iter_extractor_batches", late_failure):
                with self.assertRaisesRegex(RuntimeError, "after extraction"):
                    run_cli("refresh", *common)
            self.assertTrue(run_cli("show", "--db", str(db), "v3")["results"]["found"])
            self.assertFalse(run_cli("show", "--db", str(db), "v4")["results"]["found"])

    def test_generated_snapshot_identifies_lake_inputs_of_a_reused_module(self):
        with TemporaryDirectory(prefix="lean-idx-inputs-") as tmp:
            root = Path(tmp)
            _, obj = compile_fixture(self.lean_bin, self.lean_prefix, root, "Logs/Check.lean",
                                     "module\npublic theorem checked : True := True.intro\n")
            common = ("--db", str(root / "index.sqlite"), "--source-root", f"logs={root}",
                      "--olean-root", f"logs={root}", "--lean", self.lean_bin)

            def trace(digest):
                write_lake_trace(obj, output_hash="1111111111111111",
                                 inputs=[["dependencies", [["Foo.Bar:importArts", digest]]]])

            trace("aaaaaaaaaaaaaaaa")
            first = run_cli("build", *common)["snapshot"]["snapshot_id"]
            trace("bbbbbbbbbbbbbbbb")
            result = run_cli("refresh", *common)
            self.assertEqual(result["refresh_stats"]["reused_modules"], 1)
            second = result["snapshot"]["snapshot_id"]
            self.assertNotEqual(first, second)
            trace("bbbbbbbbbbbbbbbb")
            self.assertEqual(run_cli("refresh", *common)["snapshot"]["snapshot_id"], second)

    def test_publication_checks_sources_reused_objects_and_late_trace_changes(self):
        with TemporaryDirectory(prefix="lean-idx-publish-") as tmp:
            root = Path(tmp)
            source, obj = compile_fixture(self.lean_bin, self.lean_prefix, root, "Race/Checked.lean",
                                          "module\npublic theorem stable : True := True.intro\n")
            unbuilt = root / "Race/Unbuilt.lean"
            unbuilt.write_text("def unbuilt := 1\n")
            db = root / "index.sqlite"
            common = ("--db", str(db), "--olean-root", f"race={root}", "--source-root", f"race={root}",
                      "--lean", self.lean_bin, "--jobs", "1")
            run_cli("build", *common, "--snapshot-id", "original")
            original_batches = lean_index.iter_extractor_batches

            def change_after_batches(change):
                def batches(*args, **kwargs):
                    yield from original_batches(*args, **kwargs)
                    change()
                return patch.object(lean_index, "iter_extractor_batches", batches)

            trace = obj.with_suffix(".trace")
            for args, change in [(("--full",), source.touch),
                                 ((), lambda: trace.write_text("{}")),
                                 ((), obj.touch),
                                 ((), unbuilt.touch)]:
                with self.subTest(args=args, change=change), change_after_batches(change):
                    with self.assertRaisesRegex(RuntimeError, "changed during"):
                        run_cli("refresh", *common, *args, "--snapshot-id", "unfinished")
                    with closing(lean_index.connect_db(db, readonly=True)) as conn:
                        self.assertEqual(lean_index.load_active_snapshot(conn)["snapshot_id"], "original")

            def edit_unbuilt():
                unbuilt.write_text("import Race.Checked\ndef revisedUnbuilt := 2\n")

            with change_after_batches(edit_unbuilt):
                result = run_cli("refresh", *common, "--allow-displaced", "--snapshot-id", "unbuilt-displaced")
            self.assertEqual(result["snapshot"]["snapshot_id"], "unbuilt-displaced")
            self.assertTrue(run_cli("show", "--db", str(db), "stable")["results"]["found"])
            hits = run_cli("find", "--db", str(db), "Unbuilt", "--include-source-only")
            self.assertEqual(hits["results"]["items"], [])
            with closing(lean_index.connect_db(db, readonly=True)) as conn:
                row = conn.execute("SELECT coverage_state, trace_status, decl_count FROM modules WHERE module_name=?",
                                   ("Race.Unbuilt",)).fetchone()
                self.assertEqual(tuple(row), ("source_only", "displaced", 0))
                self.assertIsNone(conn.execute("SELECT * FROM module_imports WHERE importer='Race.Unbuilt'").fetchone())
            run_cli("refresh", *common)
            hits = run_cli("find", "--db", str(db), "revisedUnbuilt", "--include-source-only")
            self.assertEqual(len(hits["results"]["items"]), 1)

            with change_after_batches(obj.touch):
                result = run_cli("refresh", *common, "--allow-displaced", "--snapshot-id", "displaced")
            self.assertEqual(result["snapshot"]["snapshot_id"], "displaced")
            with closing(lean_index.connect_db(db, readonly=True)) as conn:
                self.assertEqual(conn.execute("SELECT stale_count FROM snapshots WHERE snapshot_id = ?",
                                              ("displaced",)).fetchone()[0], 1)
                row = conn.execute("SELECT coverage_state, trace_status FROM modules WHERE module_name=?",
                                   ("Race.Checked",)).fetchone()
                self.assertEqual(tuple(row), ("stale_compiled", "displaced"))

            stable = run_cli("refresh", *common)["snapshot"]["snapshot_id"]
            with change_after_batches(obj.touch):
                result = run_cli("refresh", *common, "--allow-displaced")
            revised = result["snapshot"]["snapshot_id"]
            self.assertNotEqual(stable, revised)
            with closing(lean_index.connect_db(db, readonly=True)) as conn:
                counts = dict(conn.execute("SELECT snapshot_id, stale_count FROM snapshots"))
                self.assertEqual((counts[stable], counts[revised]), (0, 1))
                self.assertEqual([r[0] for r in conn.execute("SELECT DISTINCT snapshot_id FROM modules")], [revised])

    def test_stale_deleted_source_only_and_duplicate_providers(self):
        with TemporaryDirectory(prefix="lean-idx-edge-") as tmp:
            root = Path(tmp)
            root_a = root / "pkgA"
            root_b = root / "pkgB"
            src_a = root / "src"

            # Compiled module in pkgA
            s1, o1 = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                src_a,
                "Edge/Fresh.lean",
                "module\n@[expose] public section\ndef freshDef : Nat := 1\n",
                olean_out=root_a / "Edge/Fresh.olean",
            )
            # Duplicate provider: same module Edge.Dup compiled in BOTH root_a and root_b!
            _, o_dup1 = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                src_a,
                "Edge/Dup.lean",
                "module\n@[expose] public section\ndef dupDef : Nat := 10\n",
                olean_out=root_a / "Edge/Dup.olean",
            )
            o_dup2 = root_b / "Edge/Dup.olean"
            o_dup2.parent.mkdir(parents=True, exist_ok=True)
            for suf in ("", ".server", ".private"):
                src_part = Path(str(o_dup1) + suf)
                if src_part.exists():
                    shutil.copy2(src_part, Path(str(o_dup2) + suf))

            # Stale module: source modified AFTER .olean compilation
            s_stale, _ = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                src_a,
                "Edge/Stale.lean",
                "module\n@[expose] public section\ndef staleDef : Nat := 2\n",
                olean_out=root_a / "Edge/Stale.olean",
            )
            time.sleep(0.02)
            s_stale.write_text("module\n@[expose] public section\ndef staleDef : Nat := 3\n", encoding="utf-8")

            # Deleted source: compiled .olean exists, source removed
            s_del, _ = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                src_a,
                "Edge/DelSrc.lean",
                "module\n@[expose] public section\ndef delSrcDef : Nat := 4\n",
                olean_out=root_a / "Edge/DelSrc.olean",
            )
            s_del.unlink()

            # Source-only unbuilt file
            unbuilt = src_a / "Edge/Unbuilt.lean"
            unbuilt.write_text(
                """module
public import Edge.Fresh
namespace EdgeUnbuilt
/- comment with fake theorem notReal : True := trivial -/
public theorem unbuiltThm : True := trivial
private def unbuiltPriv : Nat := 0
end EdgeUnbuilt
""",
                encoding="utf-8",
            )

            # Build using a graph listing DelSrc's former source path + both olean roots + source root
            graph_path = root / "graph.json"
            graph_path.write_text(
                json.dumps([
                    {
                        "name": "Edge.DelSrc",
                        "relative": "Edge/DelSrc.olean",
                        "object": str(root_a / "Edge/DelSrc.olean"),
                        "source": str(s_del),
                        "package": "pkgA",
                        "imports": ["Init"],
                        "moduleSystem": True,
                    }
                ]),
                encoding="utf-8",
            )

            db = root / "index.sqlite"
            run_cli(
                "build",
                "--db", str(db),
                "--graph", str(graph_path),
                "--olean-root", f"pkgA={root_a}",
                "--olean-root", f"pkgB={root_b}",
                "--source-root", f"pkgA={src_a}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )

            cov = run_cli("coverage", "--db", str(db), "--include-lists")["results"]
            self.assertEqual(cov["lists"]["source_only"], ["Edge.Unbuilt"])
            self.assertEqual(cov["lists"]["stale_compiled"], ["Edge.Stale"])
            self.assertEqual(cov["lists"]["deleted_source"], ["Edge.DelSrc"])
            self.assertEqual(cov["lists"]["duplicate_provider"], ["Edge.Dup"])
            self.assertEqual(len(cov["lists"]["duplicate_provider_details"]), 2)

            # Default find excludes unbuilt source-only decls; opt-in returns provenance="source_only"
            # with explicitly unknown axioms/head (never fabricated!).
            self.assertEqual(run_cli("find", "--db", str(db), "unbuiltThm")["results"]["items"], [])
            src_hits = run_cli(
                "find", "--db", str(db), "unbuiltThm", "--include-source-only"
            )["results"]["items"]
            self.assertEqual(len(src_hits), 1)
            self.assertEqual(src_hits[0]["provenance"], "source_only")
            self.assertEqual(src_hits[0]["user_name"], "EdgeUnbuilt.unbuiltThm")
            self.assertEqual(src_hits[0]["axioms_source"], "unknown")
            self.assertIsNone(src_hits[0]["axioms"])
            self.assertIsNone(src_hits[0]["head_const"])
            # Commented fake theorem was ignored by comment-aware scanner!
            self.assertEqual(
                run_cli("find", "--db", str(db), "notReal", "--include-source-only")["results"]["items"],
                [],
            )

    def test_graph_snapshot_and_axiom_audit_ingestion_contract(self):
        with TemporaryDirectory(prefix="lean-idx-snap-") as tmp:
            root = Path(tmp)
            s_m, o_m = compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "Snap/M.lean",
                """module
public section
public theorem sThm : 1 + 1 = 2 := rfl
private theorem sPriv : (True ∧ True) = True :=
  propext (Iff.intro (fun _ => True.intro) (fun h => ⟨h, h⟩))
""",
            )
            # 1) Extended lean_import_graph.lean contract (imports + importEdges + lakeInputs)
            ext_graph = root / "ext_graph.json"
            ext_graph.write_text(
                json.dumps({
                    "snapshot_id": "checked-snap-001",
                    "modules": [
                        {
                            "name": "Snap.M",
                            "relative": "Snap/M.olean",
                            "object": str(o_m),
                            "source": str(s_m),
                            "package": "snap",
                            "moduleSystem": True,
                            "imports": ["Init"],
                            "importEdges": [
                                {"module": "Init", "order": 0, "isExported": True, "isMeta": False, "importAll": False}
                            ],
                            "lakeInputs": [
                                {"label": "Init:importArts", "facet": "importArts", "digest": "abcdef0123456789", "path": None}
                            ],
                        }
                    ],
                }),
                encoding="utf-8",
            )
            audit_jsonl = root / "audit.jsonl"
            audit_jsonl.write_text(
                json.dumps({"decl": "_private.Snap.M.0.sPriv", "axioms": ["propext"]}) + "\n",
                encoding="utf-8",
            )
            db1 = root / "ext.sqlite"
            r_ext = run_cli(
                "build",
                "--db", str(db1),
                "--graph", str(ext_graph),
                "--axiom-audit", str(audit_jsonl),
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )
            self.assertEqual(r_ext["snapshot"]["snapshot_id"], "checked-snap-001")
            m_info = run_cli("show", "--db", str(db1), "Snap.M")["results"]["item"]
            self.assertEqual(m_info["trace_status"], "matched_trace")
            self.assertEqual(len(m_info["lakeInputs"]), 1)
            self.assertEqual(m_info["importEdges"][0]["trace_facet"], "importArts")
            priv_d = run_cli("show", "--db", str(db1), "sPriv")["results"]["item"]
            self.assertEqual(priv_d["axioms_source"], "checked_collect")
            self.assertEqual(priv_d["axioms"], ["propext"])

            # 2) Old freeze_lean_imports.py snapshot.json (no importEdges, no lakeInputs, no package)
            snap_file = root / "snapshot.json"
            snap_payload = {
                "captured_at": "2026-12-01T07:00:00+00:00",
                "lean": self.lean_bin,
                "lean_sysroot": self.lean_prefix,
                "lean_version": "Lean (version 4.36.0)",
                "lake_freshness": {"targets": ["Snap.M"], "exit_code": 0},
                "sources": [],
                "modules": [
                    {
                        "name": "Snap.M",
                        "relative": "Snap/M.olean",
                        "object": str(o_m),
                        "imports": ["Init"],
                        "moduleSystem": True,
                    }
                ],
                "files": [
                    {"path": "Snap/M.olean", "root": str(root), "identity": lean_index.stamp_path(o_m)}
                ],
            }
            raw_snap = (json.dumps(snap_payload) + "\n").encode("utf-8")
            snap_file.write_bytes(raw_snap)
            expected_sid = hashlib.sha256(raw_snap).hexdigest()

            db2 = root / "snap.sqlite"
            r_snap = run_cli(
                "build",
                "--db", str(db2),
                "--snapshot", str(snap_file),
                "--extractor", str(EXTRACTOR),
            )
            self.assertEqual(r_snap["snapshot"]["snapshot_id"], expected_sid)
            self.assertEqual(r_snap["snapshot"]["lake_freshness"]["exit_code"], 0)
            self.assertEqual(r_snap["coverage_summary"]["by_state"].get("compiled"), 1)

    def test_import_all_meta_edits_and_cli_subprocess_contract(self):
        with TemporaryDirectory(prefix="lean-idx-meta-") as tmp:
            root = Path(tmp)
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "MetaFix/Base.lean",
                """module

public meta def helperMeta (n : Nat) : Nat := n + 1
@[expose] public def baseNum : Nat := 3
private def secretBase : Nat := 9
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "MetaFix/UseMeta.lean",
                """module

public meta import MetaFix.Base

public meta def useMeta (n : Nat) : Nat := helperMeta n
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "MetaFix/UseNormal.lean",
                """module

public import MetaFix.Base

@[expose] public def useNormal : Nat := baseNum + 1
""",
            )
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "MetaFix/UseAll.lean",
                """module

import all MetaFix.Base

public def useAll : Nat := secretBase + 1
""",
            )

            db = root / "index.sqlite"
            run_cli(
                "build",
                "--db", str(db),
                "--olean-root", f"mf={root}",
                "--source-root", f"mf={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )

            # Proof-only edit on MetaFix.Base: stops at UseNormal & UseMeta, but REBUILDS UseAll!
            why_p = run_cli("why-rebuild", "--db", str(db), "MetaFix.Base", "--edit", "proof-only")["results"]
            rebuilt_p = [r["consumer"] for r in why_p["hypothetical"]["rebuilt_consumers"]]
            self.assertEqual(rebuilt_p, ["MetaFix.UseAll"])
            self.assertEqual(
                why_p["hypothetical"]["rebuilt_consumers"][0]["reason"],
                "import_all_depends_on_private_artifact",
            )

            # Meta edit on MetaFix.Base: rebuilds UseMeta & UseAll, insulates UseNormal!
            why_m = run_cli("why-rebuild", "--db", str(db), "MetaFix.Base", "--edit", "meta")["results"]
            rebuilt_m = {r["consumer"] for r in why_m["hypothetical"]["rebuilt_consumers"]}
            self.assertEqual(rebuilt_m, {"MetaFix.UseMeta", "MetaFix.UseAll"})

            # Caller visibility via `import all` sees private decls!
            vis_all = run_cli(
                "find", "--db", str(db), "secretBase", "--include-private", "--for-module", "MetaFix.UseAll"
            )["results"]["items"][0]
            self.assertTrue(vis_all["caller_visibility"]["already_visible"])
            self.assertEqual(vis_all["caller_visibility"]["reason"], "visible_via_import_all")

            # Real subprocess CLI JSON envelope on success and nonzero error on missing DB.
            cli_script = Path(__file__).resolve().with_name("lean_index.py")
            ok_proc = subprocess.run(
                [sys.executable, str(cli_script), "coverage", "--db", str(db)],
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(ok_proc.returncode, 0, ok_proc.stderr)
            ok_json = json.loads(ok_proc.stdout)
            self.assertEqual(ok_json["command"], "coverage")
            self.assertEqual(ok_json["coverage_summary"]["total_modules"], 4)

            err_proc = subprocess.run(
                [sys.executable, str(cli_script), "coverage", "--db", str(root / "missing.sqlite")],
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(err_proc.returncode, 1)
            err_json = json.loads(err_proc.stderr)
            self.assertIn("error", err_json)

    def test_compact_qualified_baseline_snapshot_and_displacement(self):
        with TemporaryDirectory(prefix="lean-idx-baseline-") as tmp:
            root = Path(tmp)
            src_a = root / "BaseA.lean"
            compile_fixture(
                self.lean_bin,
                self.lean_prefix,
                root,
                "BaseA.lean",
                """module

@[expose] public def baseVal : Nat := 11
""",
            )
            ol_a = root / "BaseA.olean"
            write_lake_trace(ol_a, output_hash="1234567890abcdef", inputs=[])
            tr_a = root / "BaseA.trace"
            ha_a = root / "BaseA.olean.hash"

            baseline = root / "qualified-baseline.json"
            baseline.write_text(
                json.dumps({
                    "schema": 1,
                    "head": "0" * 40,
                    "toolchain": "leanprover/lean4:v4.36.0",
                    "fields": [
                        "module",
                        "source_sha256",
                        "olean_lake_hash",
                        "depHash",
                        "file_identities_source_olean_trace_hash",
                    ],
                    "modules": [[
                        "BaseA",
                        lean_index.sha256_file(src_a),
                        "1234567890abcdef",
                        "fedcba0987654321",
                        [
                            lean_index.stamp_path(src_a),
                            lean_index.stamp_path(ol_a),
                            lean_index.stamp_path(tr_a),
                            lean_index.stamp_path(ha_a),
                        ],
                    ]],
                }),
                encoding="utf-8",
            )

            db = root / "index.sqlite"
            ok = run_cli(
                "build",
                "--db", str(db),
                "--snapshot", str(baseline),
                "--olean-root", f"pkg={root}",
                "--source-root", f"pkg={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )
            self.assertEqual(ok["coverage_summary"]["by_state"].get("compiled"), 1)
            self.assertEqual(ok["coverage_summary"]["by_trace_status"].get("matched_trace"), 1)

            # Displace source relative to recorded baseline stamp -> flagged stale_compiled.
            src_a.write_text("module\n\n@[expose] public def baseVal : Nat := 12\n", encoding="utf-8")
            stale = run_cli(
                "refresh",
                "--db", str(db),
                "--snapshot", str(baseline),
                "--olean-root", f"pkg={root}",
                "--source-root", f"pkg={root}",
                "--lean", self.lean_bin,
                "--extractor", str(EXTRACTOR),
            )
            self.assertEqual(stale["coverage_summary"]["by_state"].get("stale_compiled"), 1)

    def test_snapshot_with_unchanged_public_and_displaced_private_part(self):
        with TemporaryDirectory(prefix="lean-idx-facets-") as tmp:
            root = Path(tmp)
            source, obj = compile_fixture(self.lean_bin, self.lean_prefix, root, "Boundary.lean",
                                          "module\npublic theorem witness : True := True.intro\n"
                                          "public theorem reflexive (n : Nat) : n = n := rfl\n"
                                          "private theorem internalEq (n : Nat) : n = n := rfl\n"
                                          "public def first.{v,u} (a : Type u) (_b : Type v) := a\n")
            request = root / "tags.json"
            request.write_text(json.dumps({"modules": [{"name": "Boundary", "olean": str(obj)}],
                                           "publicReductionTagsOnly": True, "publicUniversesOnly": True}))
            tags = json.loads(subprocess.check_output([self.lean_bin, "--run", EXTRACTOR, "--request", request]))
            self.assertTrue(tags["moduleSystem"])
            self.assertIn("witness", tags["publicNames"])
            self.assertEqual(tags["levelParams"]["first"], ["v", "u"])
            self.assertNotIn("witness", tags["levelParams"])
            self.assertEqual(tags["defeq"], ["reflexive"])
            self.assertEqual(tags["backward_defeq"], ["reflexive"])
            write_lake_trace(obj, output_hash="1234567890abcdef", inputs=[])
            snapshot = root / "snapshot.json"
            files = [source, obj, obj.with_suffix(".trace"), obj.with_suffix(".olean.hash")]
            parts = {s: ["0123456789abcdef", lean_index.stamp_path(obj.with_suffix("." + s))]
                     for s in ("olean.server", "olean.private")}
            snapshot.write_text(json.dumps({
                "schema": 1,
                "fields": ["module", "source_sha256", "olean_lake_hash", "depHash",
                           "file_identities_source_olean_trace_hash", "artifact_facets"],
                "modules": [["Boundary", lean_index.sha256_file(source), "1234567890abcdef", "",
                             [lean_index.stamp_path(p) for p in files], parts]],
            }))
            common = ("--db", str(root / "index.sqlite"), "--snapshot", str(snapshot),
                      "--olean-root", f"fixture={root}", "--source-root", f"fixture={root}",
                      "--lean", self.lean_bin, "--extractor", str(EXTRACTOR))
            fresh = run_cli("build", *common)["coverage_summary"]["by_state"]
            self.assertEqual(fresh.get("compiled"), 1)
            module = run_cli("show", "--db", str(root / "index.sqlite"), "Boundary")["results"]["item"]
            self.assertEqual(module["live_files"], {"source": "matches_snapshot", "artifacts": "matches_snapshot"})
            private = obj.with_suffix(".olean.private")
            private.write_bytes(private.read_bytes())
            hit = run_cli("find", "--db", str(root / "index.sqlite"), "witness")["results"]["items"][0]
            self.assertEqual(hit["module_coverage_state"], "compiled")
            self.assertEqual(hit["live_files"], {"source": "matches_snapshot", "artifacts": "changed"})
            source.write_bytes(source.read_bytes())
            hit = run_cli("show", "--db", str(root / "index.sqlite"), "witness")["results"]["item"]
            self.assertEqual(hit["live_files"], {"source": "changed", "artifacts": "changed"})
            displaced = run_cli("refresh", *common)["coverage_summary"]["by_state"]
            self.assertEqual(displaced.get("stale_compiled"), 1)
            item = run_cli("show", "--db", str(root / "index.sqlite"), "--expression", "type",
                           "--lean", self.lean_bin, "witness")["results"]["item"]["expression"]
            self.assertEqual((item["status"], item["module_coverage_state"]), ("indexed_artifact", "stale_compiled"))
            self.assertIn("type", item)


class TargetedRefreshAndEnoentTests(unittest.TestCase):
    """Tests for ENOENT-only batch deferral, targeted --modules/--catalogue refresh, and delta metadata."""

    @staticmethod
    def _fake_decl(name: str, *, is_generated: bool = False, refs: list[str] | None = None) -> dict:
        return {
            "name": name,
            "userName": name,
            "kernelKind": "defn",
            "declKind": "def",
            "visibility": "public",
            "inPublicOlean": True,
            "isExposed": True,
            "isProtected": False,
            "isPrivate": False,
            "isMeta": False,
            "isGenerated": is_generated,
            "isSorry": False,
            "typeSummary": "Nat",
            "typeRefs": list(refs or []),
            "valueRefs": [],
        }

    @staticmethod
    def _fake_module_output(name: str, decls: list[dict]) -> dict:
        return {
            "name": name,
            "moduleSystem": True,
            "imports": [],
            "importEdges": [],
            "decls": decls,
        }

    @staticmethod
    def _touch_artifact(root: Path, name: str, payload: bytes = b"olean-v1") -> Path:
        p = root.joinpath(*name.split(".")).with_suffix(".olean")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(payload)
        return p

    def test_load_target_modules_validation_and_catalogue_formats(self):
        self.assertEqual(lean_index._load_target_modules(None, None), (None, None))
        mods, sha = lean_index._load_target_modules(["B.Mod, A.Mod", "A.Mod", "C.Mod'"], None)
        self.assertEqual(mods, ["A.Mod", "B.Mod", "C.Mod'"])
        self.assertIsNone(sha)

        for bad in ("", "A,,B", "../Evil", ".Leading", "Trailing.", "Bad/Slash", "Bad Space"):
            with self.assertRaises(ValueError):
                lean_index._load_target_modules([bad], None)

        with TemporaryDirectory(prefix="lean-idx-cat-") as tmp:
            root = Path(tmp)
            cat_prov = root / "providers.json"
            raw_prov = json.dumps({"providers": [{"name": "Pkg.Two"}, {"name": "Pkg.One"}]}).encode("utf-8")
            cat_prov.write_bytes(raw_prov)
            mods, sha = lean_index._load_target_modules(["Pkg.Zero"], str(cat_prov))
            self.assertEqual(mods, ["Pkg.One", "Pkg.Two", "Pkg.Zero"])
            self.assertEqual(sha, hashlib.sha256(raw_prov).hexdigest())

            cat_mods = root / "modules.json"
            raw_mods = json.dumps({"modules": ["Pkg.Beta", "Pkg.Alpha"]}).encode("utf-8")
            cat_mods.write_bytes(raw_mods)
            mods2, sha2 = lean_index._load_target_modules(None, str(cat_mods))
            self.assertEqual(mods2, ["Pkg.Alpha", "Pkg.Beta"])
            self.assertEqual(sha2, hashlib.sha256(raw_mods).hexdigest())

            for idx, bad_payload in enumerate(([], {}, {"providers": []}, {"modules": [123]}, {"providers": [{}]})):
                p = root / f"bad_{idx}.json"
                p.write_text(json.dumps(bad_payload), encoding="utf-8")
                with self.assertRaises(ValueError):
                    lean_index._load_target_modules(None, str(p))

    def test_targeted_refresh_flag_preconditions(self):
        with TemporaryDirectory(prefix="lean-idx-pre-") as tmp:
            root = Path(tmp)
            db = root / "index.sqlite"
            base = ("refresh", "--db", str(db), "--olean-root", f"fixture={root}",
                    "--lean", "lean", "--extractor", str(EXTRACTOR))

            with self.assertRaises(ValueError):
                run_cli(*base, "--modules", "Pkg.A", "--full")
            with self.assertRaises(ValueError):
                run_cli(*base, "--modules", "Pkg.A", "--snapshot", str(root / "snap.json"))
            with self.assertRaises(ValueError):
                run_cli(*base, "--modules", "Pkg.A", "--graph", str(root / "graph.json"))
            with self.assertRaises(ValueError):
                run_cli(*base, "--modules", "Pkg.A")

            with closing(sqlite3.connect(db)) as conn:
                conn.execute("CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT)")
                conn.execute("INSERT INTO meta (key, value) VALUES ('schema_version', '999')")
                conn.commit()
            with patch.object(lean_index, "names_for_files", side_effect=lambda rels, *_a, **_kw: [r.stem for r in rels]):
                with self.assertRaises(ValueError):
                    run_cli(*base, "--modules", "Pkg.A")

    def test_iter_extractor_batches_enoent_defer_bisect_and_fail_closed(self):
        import threading

        def _req_out(cmd: list[str]) -> tuple[list[dict], Path]:
            req_p = Path(cmd[cmd.index("--request") + 1])
            out_p = Path(cmd[cmd.index("--output") + 1])
            return json.loads(req_p.read_text(encoding="utf-8"))["modules"], out_p

        def _write_ok(mods: list[dict], out_p: Path) -> subprocess.CompletedProcess:
            lines = [json.dumps(self._fake_module_output(m["name"], [])) for m in mods]
            out_p.write_text("\n".join(lines) + "\n", encoding="utf-8")
            return subprocess.CompletedProcess(args=[], returncode=0, stdout="", stderr="")

        with TemporaryDirectory(prefix="lean-idx-enoent-") as tmp:
            root = Path(tmp)
            a = self._touch_artifact(root, "Mod.A")
            b = self._touch_artifact(root, "Mod.B")
            c = self._touch_artifact(root, "Mod.C")
            d = self._touch_artifact(root, "Mod.D")
            specs = [{"name": f"Mod.{ch}", "olean": str(p)} for ch, p in (("A", a), ("B", b), ("C", c), ("D", d))]

            def _run_batches(fake_subproc, batch_specs, *, allow_displaced=True, batch_size=4, jobs=1):
                deferred: list[str] = []
                extracted: list[str] = []
                with patch.object(lean_index, "script_command", return_value=["fake-extractor"]), \
                     patch.object(lean_index.subprocess, "run", side_effect=fake_subproc):
                    for bs, parsed in lean_index.iter_extractor_batches(
                        "fake-lean", {}, EXTRACTOR, batch_specs,
                        batch_size=batch_size, check_axioms=False, lean_path_roots=[root],
                        jobs=jobs, allow_displaced=allow_displaced, deferred_enoent=deferred,
                    ):
                        extracted.extend(s["name"] for s in bs)
                        self.assertEqual({s["name"] for s in bs}, set(parsed))
                return sorted(extracted), sorted(deferred)

            # 1) Pre-vanished artifact is deferred without failing siblings.
            b.unlink()
            ext, dfd = _run_batches(lambda cmd, **_kw: _write_ok(*_req_out(cmd)), specs)
            self.assertEqual(ext, ["Mod.A", "Mod.C", "Mod.D"])
            self.assertEqual(dfd, ["Mod.B"])

            # 2) Mid-batch ENOENT where an artifact vanishes drops only the vanished module.
            b = self._touch_artifact(root, "Mod.B")
            def _vanish_c(cmd, **_kw):
                mods, out_p = _req_out(cmd)
                if any(m["name"] == "Mod.C" for m in mods) and c.exists():
                    c.unlink()
                    return subprocess.CompletedProcess(cmd, 1, "", "No such file or directory: Mod/C.olean")
                return _write_ok(mods, out_p)

            ext, dfd = _run_batches(_vanish_c, specs)
            self.assertEqual(ext, ["Mod.A", "Mod.B", "Mod.D"])
            self.assertEqual(dfd, ["Mod.C"])

            # 3) allow_displaced=False fails closed on ENOENT.
            c = self._touch_artifact(root, "Mod.C")
            with self.assertRaises(RuntimeError):
                _run_batches(_vanish_c, specs, allow_displaced=False)

            # 4) Unlink-and-replace race (artifact still present) retries once intact and succeeds.
            c = self._touch_artifact(root, "Mod.C")
            calls = {"n": 0}
            def _transient_replace(cmd, **_kw):
                mods, out_p = _req_out(cmd)
                calls["n"] += 1
                if calls["n"] == 1:
                    return subprocess.CompletedProcess(cmd, 1, "", "ENOENT during atomic replace")
                return _write_ok(mods, out_p)

            ext, dfd = _run_batches(_transient_replace, specs)
            self.assertEqual(ext, ["Mod.A", "Mod.B", "Mod.C", "Mod.D"])
            self.assertEqual(dfd, [])
            self.assertEqual(calls["n"], 2)

            # 5) Persistent batch ENOENT bisects to isolate a module that vanishes only when split.
            bisect_hits = {"n": 0}
            def _bisect_vanish_d(cmd, **_kw):
                mods, out_p = _req_out(cmd)
                names = [m["name"] for m in mods]
                if "Mod.D" in names:
                    bisect_hits["n"] += 1
                    if len(names) == 1 and d.exists():
                        d.unlink()
                    return subprocess.CompletedProcess(cmd, 1, "", "No such file or directory")
                return _write_ok(mods, out_p)

            ext, dfd = _run_batches(_bisect_vanish_d, specs)
            self.assertEqual(ext, ["Mod.A", "Mod.B", "Mod.C"])
            self.assertEqual(dfd, ["Mod.D"])

            # 6) Persistent singleton ENOENT while artifact remains present raises RuntimeError.
            d = self._touch_artifact(root, "Mod.D")
            with self.assertRaises(RuntimeError):
                _run_batches(
                    lambda cmd, **_kw: subprocess.CompletedProcess(cmd, 1, "", "No such file or directory"),
                    [specs[0]],
                )

            # 7) Non-ENOENT extractor error never defers, even with allow_displaced=True.
            with self.assertRaises(RuntimeError):
                _run_batches(
                    lambda cmd, **_kw: subprocess.CompletedProcess(cmd, 1, "", "corrupt olean header"),
                    specs,
                )

            # 8) Parallel jobs=2 propagates deferred_enoent cleanly across workers.
            lock = threading.Lock()
            def _parallel_vanish(cmd, **_kw):
                mods, out_p = _req_out(cmd)
                with lock:
                    if any(m["name"] == "Mod.B" for m in mods) and b.exists():
                        b.unlink()
                        return subprocess.CompletedProcess(cmd, 1, "", "ENOENT")
                    if any(m["name"] == "Mod.D" for m in mods) and d.exists():
                        d.unlink()
                        return subprocess.CompletedProcess(cmd, 1, "", "No such file or directory")
                return _write_ok(mods, out_p)

            ext, dfd = _run_batches(_parallel_vanish, specs, batch_size=2, jobs=2)
            self.assertEqual(ext, ["Mod.A", "Mod.C"])
            self.assertEqual(dfd, ["Mod.B", "Mod.D"])

    def test_enoent_preserves_prior_compiled_decls_and_source_only_state(self):
        with TemporaryDirectory(prefix="lean-idx-inc-enoent-") as tmp:
            root = Path(tmp)
            ol_root = root / "ol"
            src_root = root / "src"
            db = root / "index.sqlite"

            a_ol = self._touch_artifact(ol_root, "Pkg.A", b"a-v1")
            b_ol = self._touch_artifact(ol_root, "Pkg.B", b"b-v1")
            c_src = src_root / "Pkg" / "C.lean"
            c_src.parent.mkdir(parents=True, exist_ok=True)
            c_src.write_text("def fromC : Nat := 1\n", encoding="utf-8")

            decls_by_mod = {
                "Pkg.A": [self._fake_decl("Pkg.A.keepMe")],
                "Pkg.B": [self._fake_decl("Pkg.B.old")],
                "Pkg.C": [self._fake_decl("Pkg.C.compiled")],
            }
            vanish_targets: set[str] = set()

            def _fake_subproc(cmd, **_kw):
                if "--print-prefix" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, f"{root}\n", "")
                if "--version" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, "Lean (version 4.36.0-test)\n", "")
                req_p = Path(cmd[cmd.index("--request") + 1])
                out_p = Path(cmd[cmd.index("--output") + 1])
                mods = json.loads(req_p.read_text(encoding="utf-8"))["modules"]
                hit = [m for m in mods if m["name"] in vanish_targets and Path(m["olean"]).exists()]
                if hit:
                    for m in hit:
                        Path(m["olean"]).unlink()
                    return subprocess.CompletedProcess(cmd, 1, "", "No such file or directory")
                out_p.write_text(
                    "\n".join(json.dumps(self._fake_module_output(m["name"], decls_by_mod[m["name"]])) for m in mods) + "\n",
                    encoding="utf-8",
                )
                return subprocess.CompletedProcess(cmd, 0, "", "")

            def _fake_names(rels, *_a, **_kw):
                return [".".join(r.with_suffix("").parts) for r in rels]

            common = ("--db", str(db), "--olean-root", f"Pkg={ol_root}", "--source-root", f"Pkg={src_root}",
                      "--lean", "fake-lean", "--extractor", str(EXTRACTOR), "--allow-displaced", "--jobs", "1")

            with patch.object(lean_index, "script_command", return_value=["fake-extractor"]), \
                 patch.object(lean_index, "names_for_files", side_effect=_fake_names), \
                 patch.object(lean_index.subprocess, "run", side_effect=_fake_subproc):
                # Initial staging build: Pkg.A & Pkg.B compiled, Pkg.C source_only.
                init = run_cli("build", *common)
                self.assertEqual(init["deferred_enoent"], [])
                self.assertEqual(init["refresh_stats"]["extracted_modules"], 2)

                # Update Pkg.A (will vanish mid-batch), Pkg.B (succeeds), and add Pkg.C .olean (will vanish mid-batch).
                a_ol.write_bytes(b"a-v2-changed")
                b_ol.write_bytes(b"b-v2-changed")
                decls_by_mod["Pkg.B"] = [self._fake_decl("Pkg.B.updated")]
                self._touch_artifact(ol_root, "Pkg.C", b"c-v1-vanishes")
                vanish_targets.update({"Pkg.A", "Pkg.C"})

                inc = run_cli("refresh", *common)
                self.assertEqual(inc["deferred_enoent"], ["Pkg.A", "Pkg.C"])
                self.assertEqual(inc["refresh_stats"]["deferred_enoent_modules"], 2)
                self.assertEqual(inc["refresh_stats"]["extracted_modules"], 1)

            with closing(sqlite3.connect(db)) as conn:
                conn.row_factory = sqlite3.Row
                row_a = conn.execute("SELECT coverage_state, trace_status, object_path FROM modules WHERE module_name='Pkg.A'").fetchone()
                row_b = conn.execute("SELECT coverage_state FROM modules WHERE module_name='Pkg.B'").fetchone()
                row_c = conn.execute("SELECT coverage_state, trace_status, object_path FROM modules WHERE module_name='Pkg.C'").fetchone()
                decls_a = [r[0] for r in conn.execute("SELECT decl_name FROM decls WHERE module_name='Pkg.A'")]
                decls_b = [r[0] for r in conn.execute("SELECT decl_name FROM decls WHERE module_name='Pkg.B'")]

            self.assertEqual((row_a["coverage_state"], row_a["trace_status"]), ("stale_compiled", "displaced"))
            self.assertIsNotNone(row_a["object_path"])
            self.assertEqual(decls_a, ["Pkg.A.keepMe"])
            self.assertEqual(row_b["coverage_state"], "compiled")
            self.assertEqual(decls_b, ["Pkg.B.updated"])
            # Previously source_only module stays source_only (never relabeled stale_compiled).
            self.assertEqual((row_c["coverage_state"], row_c["trace_status"]), ("source_only", "displaced"))
            self.assertIsNone(row_c["object_path"])

    def test_cross_module_decl_generated_flip_recorded_in_delta(self):
        with TemporaryDirectory(prefix="lean-idx-genflip-") as tmp:
            root = Path(tmp)
            ol_root = root / "ol"
            db = root / "index.sqlite"
            self._touch_artifact(ol_root, "Pkg.A", b"a-v1")
            b_ol = self._touch_artifact(ol_root, "Pkg.B", b"b-v1")

            payloads = {
                "Pkg.A": [self._fake_decl("Shared.sym", is_generated=False, refs=["Nat.zero"])],
                "Pkg.B": [self._fake_decl("Pkg.B.other", is_generated=False)],
            }

            def _fake_subproc(cmd, **_kw):
                if "--print-prefix" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, f"{root}\n", "")
                if "--version" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, "Lean (version 4.36.0-test)\n", "")
                req_p = Path(cmd[cmd.index("--request") + 1])
                out_p = Path(cmd[cmd.index("--output") + 1])
                mods = json.loads(req_p.read_text(encoding="utf-8"))["modules"]
                out_p.write_text(
                    "\n".join(json.dumps(self._fake_module_output(m["name"], payloads[m["name"]])) for m in mods) + "\n",
                    encoding="utf-8",
                )
                return subprocess.CompletedProcess(cmd, 0, "", "")

            def _fake_names(rels, *_a, **_kw):
                return [".".join(r.with_suffix("").parts) for r in rels]

            common = ("--db", str(db), "--olean-root", f"Pkg={ol_root}",
                      "--lean", "fake-lean", "--extractor", str(EXTRACTOR), "--jobs", "1")
            with patch.object(lean_index, "script_command", return_value=["fake-extractor"]), \
                 patch.object(lean_index, "names_for_files", side_effect=_fake_names), \
                 patch.object(lean_index.subprocess, "run", side_effect=_fake_subproc):
                run_cli("build", *common)
                with closing(sqlite3.connect(db)) as conn:
                    sym_id = conn.execute("SELECT id FROM decls WHERE decl_name='Shared.sym'").fetchone()[0]

                # Targeted refresh of Pkg.B re-declares Shared.sym with is_generated=True and new refs.
                b_ol.write_bytes(b"b-v2-changed")
                payloads["Pkg.B"] = [self._fake_decl("Shared.sym", is_generated=True, refs=["Nat.succ"])]
                res = run_cli("refresh", *common, "--modules", "Pkg.B")

            self.assertIn(sym_id, res["delta"]["deleted_decl_ids"])
            self.assertEqual(res["delta"]["upsert_modules"], ["Pkg.B"])
            with closing(sqlite3.connect(db)) as conn:
                ref_names = [
                    r[0]
                    for r in conn.execute(
                        "SELECT s.name FROM decl_refs dr JOIN symbols s ON s.id = dr.dst_id WHERE dr.src_id = ?",
                        (sym_id,),
                    )
                ]
            self.assertEqual(ref_names, ["Nat.succ"])

    def test_targeted_modules_and_catalogue_refresh_with_lean_fixtures(self):
        lean_bin, lean_prefix = resolve_lean_436()
        with TemporaryDirectory(prefix="lean-idx-targeted-") as tmp:
            root = Path(tmp)
            db = root / "index.sqlite"
            compile_fixture(lean_bin, lean_prefix, root, "Alpha.lean", "def alphaOne : Nat := 1\n")
            compile_fixture(lean_bin, lean_prefix, root, "Beta.lean", "def betaOne : Nat := 1\n")
            (root / "Gamma.lean").write_text("def gammaSrc : Nat := 1\n", encoding="utf-8")
            (root / "Delta.lean").write_text("def deltaSrc : Nat := 1\n", encoding="utf-8")

            common = ("--db", str(db), "--olean-root", f"fixture={root}", "--source-root", f"fixture={root}",
                      "--lean", lean_bin, "--extractor", str(EXTRACTOR), "--jobs", "1")
            initial = run_cli("build", *common)
            snap0 = initial["snapshot"]["snapshot_id"]

            # No-op targeted refresh retains previous snapshot_id.
            noop = run_cli("refresh", *common, "--modules", "Alpha")
            self.assertEqual(noop["snapshot"]["snapshot_id"], snap0)
            self.assertEqual(noop["refresh_stats"]["extracted_modules"], 0)
            self.assertEqual(noop["delta"]["upsert_modules"], [])
            self.assertEqual(noop["targeted_modules"], ["Alpha"])

            with closing(sqlite3.connect(db)) as conn:
                alpha_old_id = conn.execute("SELECT id FROM decls WHERE decl_name='alphaOne'").fetchone()[0]

            # Modify both Alpha and Beta on disk; refresh only Alpha via --modules.
            compile_fixture(lean_bin, lean_prefix, root, "Alpha.lean", "def alphaTwo : Nat := 2\n")
            compile_fixture(lean_bin, lean_prefix, root, "Beta.lean", "def betaTwo : Nat := 2\n")
            res_a = run_cli("refresh", *common, "--modules", "Alpha")
            self.assertNotEqual(res_a["snapshot"]["snapshot_id"], snap0)
            self.assertEqual(res_a["delta"]["prev_snapshot_id"], snap0)
            self.assertEqual(res_a["delta"]["new_snapshot_id"], res_a["snapshot"]["snapshot_id"])
            self.assertIn(alpha_old_id, res_a["delta"]["deleted_decl_ids"])
            self.assertEqual(res_a["delta"]["upsert_modules"], ["Alpha"])
            self.assertEqual(res_a["targeted_modules"], ["Alpha"])

            with closing(sqlite3.connect(db)) as conn:
                names_a = [r[0] for r in conn.execute("SELECT decl_name FROM decls WHERE module_name='Alpha'")]
                names_b = [r[0] for r in conn.execute("SELECT decl_name FROM decls WHERE module_name='Beta'")]
                gamma_st = conn.execute("SELECT coverage_state FROM modules WHERE module_name='Gamma'").fetchone()[0]
                delta_st = conn.execute("SELECT coverage_state FROM modules WHERE module_name='Delta'").fetchone()[0]
            self.assertIn("alphaTwo", names_a)
            self.assertNotIn("alphaOne", names_a)
            self.assertIn("betaOne", names_b)
            self.assertEqual((gamma_st, delta_st), ("source_only", "source_only"))

            # Compile Gamma and refresh Beta + Gamma via --catalogue; Delta stays source_only.
            compile_fixture(lean_bin, lean_prefix, root, "Gamma.lean", "def gammaCompiled : Nat := 3\n")
            cat_path = root / "cat.json"
            cat_bytes = json.dumps({"providers": [{"name": "Beta"}, {"name": "Gamma"}]}).encode("utf-8")
            cat_path.write_bytes(cat_bytes)
            res_cat = run_cli("refresh", *common, "--catalogue", str(cat_path))
            self.assertEqual(res_cat["catalogue_sha256"], hashlib.sha256(cat_bytes).hexdigest())
            self.assertEqual(res_cat["targeted_modules"], ["Beta", "Gamma"])
            self.assertEqual(res_cat["delta"]["upsert_modules"], ["Beta", "Gamma"])

            with closing(sqlite3.connect(db)) as conn:
                names_b2 = [r[0] for r in conn.execute("SELECT decl_name FROM decls WHERE module_name='Beta'")]
                gamma_st2 = conn.execute("SELECT coverage_state FROM modules WHERE module_name='Gamma'").fetchone()[0]
                delta_st2 = conn.execute("SELECT coverage_state FROM modules WHERE module_name='Delta'").fetchone()[0]
            self.assertIn("betaTwo", names_b2)
            self.assertEqual((gamma_st2, delta_st2), ("compiled", "source_only"))


if __name__ == "__main__":
    unittest.main()
