#!/usr/bin/env python3
"""Build Transform correctness and GSLT validation modules, import them together and check theorem dependencies."""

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
    "Mettapedia.Logic.ModalMuCalculusBuchi",
    "Mettapedia.Validation.GSLT",
    "Mettapedia.Validation.MeTTaIL.RhoCommunications",
)

CHECK = """
open Lean Elab Command in
set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modules := env.header.moduleNames
  let includes := fun (m : Name) => roots.any (fun root => root.isPrefixOf m)
  let selected := modules.filter includes
  unless selected.size == expectedModules do
    throwError "expected {expectedModules} modules, imported {selected.size}"
  let mut total := 0
  let mut axioms : NameSet := {}
  -- Read declaration names from each imported module. Looking up the
  -- first module that contributed a name depends on the import order
  -- when multiple files generate the same auxiliary theorem.
  let mut seen : NameSet := {}
  for mod in modules, data in env.header.moduleData do
    unless includes mod do continue
    for info in data.constants do
      let name := info.name
      if info.isAxiom then throwError "unexpected axiom declaration {name}"
      if info.type.hasSorry || (info.value? (allowOpaque := true)).any Expr.hasSorry then
        throwError "incomplete declaration {name} in {mod}"
      unless info.isTheorem do continue
      if seen.contains name then continue
      seen := seen.insert name
      total := total + 1
      for ax in ← liftCoreM (collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "theorem {name} depends on {ax}"
        axioms := axioms.insert ax
  if total == 0 then throwError "no theorems found"
  IO.println s!"{selected.size} modules, {total} theorems, axioms {axioms.toList}"
"""


def source(modules):
    imports = "".join(f"import {name}\n" for name in modules)
    names = ", ".join(f"`{root}" for root in ROOTS)
    return (f"import Lean\n{imports}\nprivate def roots : List Lean.Name := [{names}]\n"
            f"private def expectedModules : Nat := {len(modules)}\n{CHECK}")


def main():
    modules = []
    for root in ROOTS:
        path = PROJECT.joinpath(*root.split("."))
        files = sorted(path.rglob("*.lean"))
        if path.with_suffix(".lean").is_file():
            files.append(path.with_suffix(".lean"))
        if not files:
            raise SystemExit(f"No modules found under {root}")
        modules.extend(".".join(p.relative_to(PROJECT).with_suffix("").parts) for p in files)
    with tempfile.TemporaryDirectory(prefix="transform-proofs-") as work:
        audit = Path(work) / "CheckTransformProofs.lean"
        audit.write_text(source(modules), encoding="utf-8")
        subprocess.run(["lake", "--quiet", "build", *modules], cwd=PROJECT, check=True)
        subprocess.run(["lake", "env", "lean", str(audit)], cwd=PROJECT, check=True)


if __name__ == "__main__":
    main()
