module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentSelection
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Installing the attestation theories

The same projection supplies the inference checker and the compiler of
the operational rules. Keep the application, assignment and installation
checks separate so that neither consumer redoes chart search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax
open Judgments (Blocks)
open ModuleGrammar
open CertifiedStages.Reduction

def viewOf (a : Proofs.Assembly) := (a.entry,a.family.contents)
abbrev Data := Entry × List Blocks

def validate (t : Data) : Option Data := do
  let reading ← (JudgmentFormation.read t.1.language t.2).toOption
  guard (FormationLaws.ready reading.context.signature)
  return t

def authorize (a : Option Proofs.Assembly) :=
  (a.filter fun r => FormationLaws.ready r.typed.context.signature).map viewOf

theorem select_data (docs : Files Proofs.Authored) :
    authorize (Proofs.select docs) = (selectAt inferInstance docs).bind validate := by
  unfold Proofs.select selectAt
  by_cases nodup : (docs.library.map Prod.fst).Nodup
  · simp only [nodup,guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
    cases e : Entry.choose (Proofs.modules docs) .nominal with
    | none => rfl
    | some entry =>
      simp only [Option.bind_some]
      cases fam : (Owned.select docs.library docs.main entry.value).toOption with
      | none => rfl
      | some family =>
        simp only [Option.bind_some,validate,Option.bind_eq_bind]
        cases seen : (JudgmentFormation.read entry.language family.contents).toOption with
        | none => rfl
        | some typed =>
          cases h : FormationLaws.ready typed.context.signature <;>
            simp [authorize,Option.filter,viewOf,guard,h]
  · simp [nodup,guard,authorize]

def selected (n : String) := CertifiedStages.read (request n) trees

theorem validated (n : String) :
    (selected n).map viewOf = (selection n).bind validate := by
  unfold selected CertifiedStages.read assemble selection chosen
  cases parsed : Proofs.decode trees with
  | none => rfl
  | some docs => exact select_data _

def shape (n : String) (bs : List Blocks) :=
  (language n).map fun e => (e,bs)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem start_valid : (selected "Start").map viewOf = shape "Start" (startBlocks "A") := by
  rw [validated,start_blocks]
  unfold validate JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq 4,hypothesis_eq 4,convert_eq 4]
  kernel_reflexivity

theorem later_valid : (selected "Later").map viewOf =
    shape "Later" (startBlocks "C" ++ more) := by
  rw [validated,later_blocks]
  unfold validate JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq 4,hypothesis_eq 4,convert_eq 4]
  kernel_reflexivity

theorem grown_valid : (selected "Grown").map viewOf =
    shape "Grown" (startBlocks "C" ++ more ++ extra) := by
  rw [validated,grown_blocks]
  unfold validate JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq 4,hypothesis_eq 4,convert_eq 4]
  kernel_reflexivity

end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
