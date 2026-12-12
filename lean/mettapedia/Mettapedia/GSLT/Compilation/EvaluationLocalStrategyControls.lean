module

public import Mettapedia.GSLT.Compilation.EvaluationStrategyNames
public meta import Mettapedia.GSLT.Compilation.EvaluationStrategyNames
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public meta import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.GSLT.Compilation.EvaluationLocalStrategies
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalStrategies
public import Mettapedia.GSLT.Control.AuthoredEvaluationStrategy
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationStrategy

/-! # Local strategies enter through ordinary module loading and evaluation -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.LocalControls
open Control.AuthoredEvaluation.Named (StrategyBlock)
open Control.AuthoredEvaluation.Named.StrategyBlock (renameTheory)
open Control.AuthoredEvaluation.Examples (CallByValue.module ignored ok)
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource (Document StrategyError selectStrategy)
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/ImportedStrategies.module" as Imported
#module_roundtrip LocalStrategies
#module_roundtrip ImportedStrategies

private def keys (d : Document) := d.strategies.map (fun b => (b.target,b.label))
#guard keys LocalStrategies.document == [("Lambda","ByValue"),("Lambda","ByName"),("Spare","ByName"),
  ("Lambda","BadField"),("Lambda","Twice"),("Lambda","Twice")]
#guard keys Imported.document == [("base.Lambda","ImportedCBN")]

private def answers (lib : ModuleProgram.Library) (d : Document) (key : String) (start : Pattern)
    (sort : String := "Term") (theory_ : Option String := none) := do
  let p ← (compileLocal lib d key theory_).toOption
  let w ← p.load? [(.base sort,start)]
  return (p.machine.spec.order "App",w.ask 0 (fun _ => true) .all 3)
#guard answers [] LocalStrategies.document "ByValue" ignored == some ([0,1],⟨[],.exhausted⟩)
#guard answers [] LocalStrategies.document "ByName" ignored == some ([0],⟨[ok],.exhausted⟩)
#guard answers [] LocalStrategies.document "ByName" (.apply "Stop" []) "Value" (some "Spare") ==
  some ([],⟨[.apply "Stop" []],.exhausted⟩)
#guard answers Imported.library Imported.document "ImportedCBN" ignored == some ([0],⟨[ok],.exhausted⟩)
#guard answers Imported.library Imported.document "ByName" ignored == none
#guard answers Imported.library Imported.document "ImportedCBN" ignored "Term" (some "base.Lambda") ==
  some ([0],⟨[ok],.exhausted⟩)

private def failure (d : Document) (n : String) :=
  match compileLocal [] d n with
  | .error (.selection err) => some err
  | _ => none
#guard failure LocalStrategies.document "Missing" == some (.missing "Lambda" "Missing")
#guard failure LocalStrategies.document "Twice" == some (.ambiguous "Lambda" "Twice" 2)
#guard (compileLocal [] LocalStrategies.document "BadField").toOption.isNone
-- Keep the qualified theory name fixed when comparing whole language records.
private def bareLambda := {CallByValue.module with «name» := LocalStrategies.module.name}
#guard LocalStrategies.language.toOption == (LanguageDef.ModuleSource.elaborate [] bareLambda).toOption

-- Qualifying a local theory through the import preserves its grammar. A map
-- identifying both theories turns the two ByName occurrences into a collision.
private def byName : StrategyBlock := .focus "ByName" "Lambda" [("Lam",1),("Ok",0)] [("App",[.hole,.wildcard])]
private def qualified := renameTheory ("base." ++ ·) byName
#guard (do
  let src ← LocalStrategies.language.toOption
  let dst ← Imported.language.toOption
  return ((Control.AuthoredEvaluation.Named.resolveStrategy "Lambda" src byName).toOption ==
    (Control.AuthoredEvaluation.Named.resolveStrategy "base.Lambda" dst qualified).toOption) && src.terms == dst.terms) == some true
#guard selectStrategy (LocalStrategies.strategies.map (renameTheory fun _ => "Joined")) "Joined" "ByName" ==
  .error (.ambiguous "Joined" "ByName" 2)
#guard selectStrategy (LocalStrategies.strategies.map (renameTheory ("base." ++ ·))) "base.Lambda" "ByName" == .ok qualified

private def qualifiedDocument : Document :=
  {Imported.document with strategies := LocalStrategies.strategies.map (renameTheory ("base." ++ ·))}
#guard answers Imported.library qualifiedDocument "ByName" ignored == some ([0],⟨[ok],.exhausted⟩)
#guard answers Imported.library qualifiedDocument "ByValue" ignored == some ([0,1],⟨[],.exhausted⟩)
#guard selectStrategy qualifiedDocument.strategies "base.Lambda" "Twice" == .error (.ambiguous "base.Lambda" "Twice" 2)

private def mergedDocument : Document :=
  {Imported.document with strategies := LocalStrategies.strategies.map (renameTheory fun _ => "base.Lambda")}
#guard (compileLocal Imported.library mergedDocument "ByName").toOption.isNone
#guard answers Imported.library mergedDocument "ByValue" ignored == some ([0,1],⟨[],.exhausted⟩)

-- The override selects the declaration's own theory. Removing the written
-- entry from this multi-theory document leaves an ambiguous source entry.
private def noEntry : Document := {LocalStrategies.document with
  presentation := {LocalStrategies.module with entry := none}}
#guard (noEntry.atTheory none).isNone
#guard (noEntry.atTheory (some "Spare")).isSome
private def implicitLambda : Document := {LocalStrategies.document with
  presentation := {CallByValue.module with entry := none}}
#guard answers [] implicitLambda "ByName" ignored == some ([0],⟨[ok],.exhausted⟩)
end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.LocalControls
