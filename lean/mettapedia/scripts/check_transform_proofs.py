#!/usr/bin/env python3
"""Build Transform and GSLT, check every declaration, and report distinct theorem counts."""

import argparse
from pathlib import Path
import subprocess
import tempfile


PROJECT = Path(__file__).resolve().parents[1]
ROOTS = (
    "Mettapedia.GSLT.Compilation.Correctness",
    "Mettapedia.GSLT.Compilation.Hosting.Soup",
    "Mettapedia.GSLT.Readers.Rho",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation",
    "Mettapedia.GSLT.Core.ModalPredicateLimit",
    "Mettapedia.GSLT.Core.OperationalColimitExecutionExamples",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RetainedEvidence",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.OccurrenceCreations",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationChanges",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationCounts",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationEvidence",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RecordedStep",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FreshOpenings",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.RetainedEvidence",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Replay",
    "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings",
    "Mettapedia.Logic.ModalMuCalculusBuchi",
    "Mettapedia.Validation.MeTTaIL.RhoCommunications",
)

# These clients and their proof dependencies live outside the compiler directory.
GROUPS = {
    "CategoryTheory": ("IndRelationImages", "IndRelationActions", "IndRelationComponents",
                       "IndRelationCorrespondence"),
    "GSLT.Control": ("SelectedOpening",),
    "OSLF.MeTTaIL.EngineCoded.Schematic.Uniform": ("Conversion",),
    "GSLT.Control.ResumableSearch": ("Reuse",),
    "GSLT.Coordination": ("Dispatch", "DispatchProgress", "DispatchTiming", "DispatchEquivalence"),
    "GSLT.Dynamics": ("ResumptionEvidence", "ResumptionDegrees"),
    "GSLT.LanguageDef.ModuleSource": ("ContextualInputs", "ContextualLexer", "EmbeddedPatterns",
                                      "SuppliedNotation", "FamilySyntax",
                                      "Commands", "Printer", "OperationJoinControls", "JudgmentTelescopes",
                                     "MovementTelescopes", "VariadicFields", "VariadicSupport",
                                     "VariadicSites", "VariadicSelection", "VariadicGrowth",
                                     "VariadicReindex"),
    "Languages.MeTTa.ContextualTransform": ("PeTTaAnswerEffects", "PeTTaStationarySearch",
                                            "PeTTaPremiseCuts", "PeTTaBoundPremises", "PeTTaVisits"),
    "Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits":
        ("Dispatch", "DispatchControls", "DispatchRetry"),
    "Machines.Cursor": ("RankedTransport", "RankedReplies", "LetBindingReplay", "LetSelectedReplay"),
    "Machines.TIsa": ("LiveQuestionComparison", "X86LiveQuestion", "X86LiveTrials"),
}

CHECK = """
open Lean Elab Command in
set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modules := env.header.moduleNames
  let includes := fun (m : Name) => requested.contains m
  let selected := modules.filter includes
  unless selected.size == expectedModules do
    throwError "expected {expectedModules} modules, imported {selected.size}"
  let mut total := 0
  let mut declarations := 0
  let mut axioms : NameSet := {}
  -- Read declaration names from each imported module. Looking up the
  -- first module that contributed a name depends on the import order
  -- when multiple files generate the same auxiliary theorem.
  let mut seen : NameSet := {}
  for mod in modules, data in env.header.moduleData do
    unless includes mod do continue
    for info in data.constants do
      let name := info.name
      declarations := declarations + 1
      if info.isAxiom then throwError "unexpected axiom declaration {name}"
      if info.type.hasSorry || (info.value? (allowOpaque := true)).any Expr.hasSorry then
        throwError "incomplete declaration {name} in {mod}"
      if seen.contains name then continue
      seen := seen.insert name
      if info.isTheorem then total := total + 1
      for ax in ← liftCoreM (collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "declaration {name} in {mod} depends on {ax}"
        axioms := axioms.insert ax
  if total == 0 then throwError "no theorems found"
  IO.println s!"{selected.size} modules, {declarations} declaration entries, {total} distinct theorems, axioms {axioms.toList}"
"""


def source(modules):
    imports = "".join(f"import {name}\n" for name in modules)
    names = ",\n  ".join(f"`{name}" for name in modules)
    return (f"import Lean\n{imports}\nprivate def requested : Std.HashSet Lean.Name := "
            f"Std.HashSet.ofList [\n  {names}]\n"
            f"private def expectedModules : Nat := {len(modules)}\n{CHECK}")


def inventory():
    modules = []
    for root in ROOTS:
        path = PROJECT.joinpath(*root.split("."))
        files = sorted(path.rglob("*.lean"))
        if path.with_suffix(".lean").is_file():
            files.append(path.with_suffix(".lean"))
        if not files:
            raise SystemExit(f"No modules found under {root}")
        modules.extend(".".join(p.relative_to(PROJECT).with_suffix("").parts) for p in files)
    for group, names in GROUPS.items():
        for name in names:
            path = PROJECT.joinpath("Mettapedia", *group.split("."), name + ".lean")
            if not path.is_file():
                raise SystemExit(f"Missing Transform client {group}.{name}")
            modules.append(f"Mettapedia.{group}.{name}")
    return sorted(set(modules))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modules-from", type=Path,
                        help="Check a subset of the inventory, one full module name per line")
    parser.add_argument("--emit", type=Path,
                        help="Only write the Lean check for use with a separate build")
    args = parser.parse_args()
    modules = inventory()
    if args.modules_from:
        selected = args.modules_from.read_text(encoding="utf-8").splitlines()
        unknown = set(selected).difference(modules)
        if unknown:
            parser.error("Unknown Transform modules: " + ", ".join(sorted(unknown)))
        if not selected or len(selected) != len(set(selected)):
            parser.error("Provide a nonempty list without repeated modules")
        modules = selected
    if args.emit:
        with args.emit.open("x", encoding="utf-8") as out:
            out.write(source(modules))
        return
    with tempfile.TemporaryDirectory(prefix="transform-proofs-") as work:
        audit = Path(work) / "CheckTransformProofs.lean"
        audit.write_text(source(modules), encoding="utf-8")
        subprocess.run(["lake", "--quiet", "build", *modules], cwd=PROJECT, check=True)
        subprocess.run(["lake", "env", "lean", str(audit)], cwd=PROJECT, check=True)


if __name__ == "__main__":
    main()
