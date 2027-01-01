#!/usr/bin/env python3
"""Check the binding reduction against the historical reader on the GSLT corpus.

Run from the Lean package with python3 scripts/check_core_reduction.py.
Only the old reader is frozen. Both readers use the current dependencies
and the very same input declarations. Each comparison is a Lean theorem.
"""

import os
from pathlib import Path
import re
import subprocess
import tempfile


PACKAGE = Path(__file__).resolve().parents[1]
CORPUS = PACKAGE / "Mettapedia/GSLT/Corpus"
REVISION = "057625be5ae9f32505795296a0e02ecdcabd8e19"
SOURCE = "lean/mettapedia/Mettapedia/OSLF/MeTTaIL/CoreLanguageDef.lean"
# These declarations include large syntax tables. Their decision procedure
# for recursive syntax items can get stuck. Check equality by kernel
# conversion directly, without calling the equality decision procedure.
BY_CONVERSION = {"byteRecords", "holRStream", "HOLRStream.represented"}


def frozen_reader():
    source = subprocess.check_output(
        ["git", "show", f"{REVISION}:{SOURCE}"], cwd=PACKAGE, text=True
    )
    # Keep the frozen algorithm, including its original import paths.
    # The unissued record now lives under the authoring family.
    source = re.sub(r"(?<!GSLT\.)\bLanguageDef\b", "LanguageDef.Source", source)
    return (source.replace("CoreReduction", "FrozenReduction")
                  .replace("CoreLanguageDef", "FrozenLanguageDef")
                  .replace("toCore", "toFrozenCore"))


def corpus():
    entries = {}
    for path in sorted(CORPUS.glob("*.lean")):
        for name in re.findall(r"^def (\w+) : LanguageDef\.Source :=", path.read_text(), re.M):
            if path.stem == "HOLRStreamSource":
                name = "HOLRStream." + name
            if name in entries:
                raise ValueError(f"duplicate corpus declaration {name}")
            entries[name] = "Mettapedia.GSLT.Corpus." + path.stem
    if len(entries) < 48 or not BY_CONVERSION <= entries.keys():
        raise ValueError("incomplete corpus inventory")
    return entries


HEADER = """
import all Init.Data.String.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import all Init.Data.ToString.Basic

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
open Mettapedia.GSLT.Corpus
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax

def upgrade : FrozenReduction.Failure → CoreReduction.Failure
  | .unsorted a b => .unsorted a b
  | .untyped a b => .untyped a b
  | .outOfScope a b c => .outOfScope a b c
  | .premiseContext a b c d e f => .premiseContext a b c d e f
  | .illTypedPremise a b => .illTypedPremise a b
  | .unsupportedPremise a b => .unsupportedPremise a b
  | .notAdmitted a => .notAdmitted a
  | .misdeclared a => .misdeclared a
  | .notCore a => .notCore a

def old (x : LanguageDef.Source) : CoreReduction.Failure ⊕ LanguageDef.Source :=
  match x.toFrozenCore with
  | .ok core => .inr core.language
  | .error e => .inl (upgrade e)

def current (x : LanguageDef.Source) : CoreReduction.Failure ⊕ LanguageDef.Source :=
  match x.toCore with
  | .ok core => .inr core.language
  | .error e => .inl e
"""

# The only proof term submitted for conversion is Eq.refl (old x).
# The kernel checks it against the separately constructed old x = current x.
CONVERSION = """
open Lean in
run_cmd do
  for (n, eqName) in [CASES] do
    let x := mkApp (mkConst ``old) (mkConst n)
    let y := mkApp (mkConst ``current) (mkConst n)
    let ty := mkApp2 (mkConst ``Sum [.zero,.zero]) (mkConst ``CoreReduction.Failure) (mkConst ``LanguageDef.Source)
    let goal := mkApp3 (mkConst ``Eq [.succ .zero]) ty x y
    let value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x
    Elab.Command.liftCoreM <| addDecl (.thmDecl {name := eqName, levelParams := [], type := goal, value := value})
"""

CONTROLS = """
open Mettapedia.OSLF.MeTTaIL.Upstream.Ambient (escaping)
open Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls

def wrongOrder : LanguageDef.Source :=
  { piLanguage with equations := [{piExchange with bindings := some captureDeclaration}] }

theorem escape : old escaping = current escaping ∧
    current escaping = .inl (.outOfScope "Escape" "P" "x") := by decide +kernel
theorem order : old wrongOrder = current wrongOrder ∧
    current wrongOrder = .inl (.misdeclared "RestrictionExchange@0") := by decide +kernel

-- An intended correction outside the successful corpus.
def conflict : LanguageDef.Source :=
  let p := Pattern.collection .hashBag [.apply "PiOut" [.fvar "x0",.fvar "x0"],.fvar "P"] none
  let bad := {piExchange with bindings := none, premises := [.freshness ⟨"x0",p⟩]}
  {piLanguage with equations := [bad]}

theorem freshness : (old conflict).isRight = true ∧
    current conflict = .inl (.freshnessConflict "RestrictionExchange@0" "x0") := by decide +kernel
"""

CORE = "Mettapedia.OSLF.MeTTaIL.CoreLanguageDef"
NEGATIVE = ["Mettapedia.OSLF.MeTTaIL.Upstream.Ambient",
            "Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls"]


def check(work, label, modules, body, names):
    path = work / f"{label}.lean"
    imports = "\n".join(f"import {m}" for m in sorted(set(modules)))
    audits = "".join(f"#print axioms {n}\n" for n in names)
    path.write_text(f"module\nimport Lean\nimport Frozen\nimport {CORE}\n{imports}\n" + HEADER + body + audits)
    env = os.environ | {"LEAN_PATH": str(work) + os.pathsep + os.environ.get("LEAN_PATH", "")}
    result = subprocess.run(["lean", str(path)], cwd=PACKAGE, env=env, text=True,
                            stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    dependencies = re.findall(r"depends on axioms: \[(.*?)\]", result.stdout, re.S)
    audited = len(dependencies) + result.stdout.count("does not depend on any axioms")
    if audited != len(names):
        raise ValueError(f"{label}: expected {len(names)} axiom audits, got {audited}")
    used = {ax.strip() for group in dependencies for ax in group.split(",")}
    unexpected = used - {"propext", "Classical.choice", "Quot.sound"}
    if unexpected:
        raise ValueError(f"unexpected proof dependencies {unexpected}")


def main():
    entries = corpus()
    build = subprocess.run(["lake", "build", *sorted(set(entries.values()) | set(NEGATIVE))],
                           cwd=PACKAGE, text=True, stdout=subprocess.PIPE)
    if build.returncode:
        print(build.stdout, flush=True)
        build.check_returncode()
    env = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=PACKAGE, text=True)
    os.environ["LEAN_PATH"] = env.strip()
    with tempfile.TemporaryDirectory(prefix="core-reduction-") as directory:
        work = Path(directory)
        frozen = work / "Frozen.lean"
        frozen.write_text(frozen_reader())
        subprocess.run(["lean", f"--root={work}", "-o", str(frozen.with_suffix(".olean")),
                        str(frozen)], cwd=PACKAGE, check=True)
        check(work, "Controls", NEGATIVE, CONTROLS, ["escape", "order", "freshness"])
        cases = {n: "same_" + n.replace(".", "_") for n in entries}
        small = [n for n in entries if n not in BY_CONVERSION]
        proofs = "".join(f"theorem {cases[n]} : old {n} = current {n} ∧ (current {n}).isRight = true := by decide +kernel\n"
                         for n in small)
        check(work, "Corpus", [entries[n] for n in small], proofs, [cases[n] for n in small])
        for n in sorted(BY_CONVERSION):
            proof = CONVERSION.replace("CASES", f"(``{n}, `{cases[n]})")
            success = f"accepted_{cases[n]}"
            proof += f"theorem {success} : (current {n}).isRight = true := by decide +kernel\n"
            check(work, "Conversion", [entries[n]], proof, [cases[n], success])
    print(f"Kernel checked {len(entries)} languages against {REVISION[:9]} and three controls.")


if __name__ == "__main__":
    main()
