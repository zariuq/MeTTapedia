module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedPrograms
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralTreeFolds
import all Init.Prelude

/-! # The authored branch folds at their beta-equivalent displays

Each experiment installs one fixed structural rule and offers two checked
receipts for the same substitution. They differ only in the conversion
from the principal result type to the requested display.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedFolds

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions
open StructuralTreeFolds (heads scalars wire)

section OneRule
variable {R : Rules Tower.Head} (D : StructuralConversionCode.RootDecoder R.computation)
variable {n : Nat} (Γ : Tower.Ctx n) (s : Schema Tower.Head)
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]

def run (receipts : List (Receipts.Instance D [s] Γ)) :=
  Executable.successors (StructuralConvertedPrograms.hooks heads scalars D [s] Γ (fun _ _ => receipts))
    (StructuralConvertedPrograms.emitted heads scalars [s])

private theorem replay (receipts : List (Receipts.Instance D [s] Γ)) {c : Receipts.Instance D [s] Γ}
    (offered : c ∈ receipts) {a x y : Tower.Tm n} (ok : c.endpoints D a = some (x,y)) :
    (wire n).store (a,y) ∈ run D Γ s receipts ((wire n).store (a,x)) :=
  (StructuralConvertedPrograms.program_exact heads scalars D [s] Γ (fun _ _ => receipts) a x _).mpr
    ⟨c.index,c,offered,rfl,y,ok,rfl⟩

private theorem rejects (c : Receipts.Instance D [s] Γ) (a x : Tower.Tm n)
    (wrong : c.conversion.check R.headEq D.decode (subst c.assignment [s][c.index].leftType) a = false)
    (out : Expr) : out ∉ run D Γ s [c] ((wire n).store (a,x)) := by
  intro hit
  obtain ⟨_,other,listed,_,y,checked,_⟩ :=
    (StructuralConvertedPrograms.program_exact heads scalars D [s] Γ (fun _ _ => [c]) a x out).mp hit
  have same : other = c := List.mem_singleton.mp listed
  subst other
  have yes := ((StructuralConvertedPrograms.endpoints_iff D [s] Γ a x y c).mp checked).1
  exact Bool.noConfusion (wrong.symm.trans (Bool.and_eq_true_iff.mp yes).2)

end OneRule

namespace SearchTree
open PositiveInductiveSearchTreeGuest PositiveInductiveSearchTreeElaboration.Branch
open StructuralTreeFolds.SearchTree (row principal source target cert checked_certificate)
local instance : DecidableRel inventoryRules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred inventoryRules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (inventoryRules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel inventoryRules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel inventoryRules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

abbrev display : Tower.Tm 5 := .var 3

def converted : Receipts.Instance (R := inventoryRules) inventoryDecoder [row] context :=
  { cert with conversion := .single (.betaPi (.var 4) (branchApp (.var 4) (.var 0))) }

theorem at_reduced_display : converted.endpoints (R := inventoryRules) inventoryDecoder display = some (source,target) := by
  apply (StructuralConvertedPrograms.endpoints_iff (R := inventoryRules) inventoryDecoder [row] context display source target _).mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked_certificate,?_⟩,rfl,rfl⟩
  decide +kernel

private theorem at_principal : cert.endpoints (R := inventoryRules) inventoryDecoder principal = some (source,target) := by
  apply (StructuralConvertedPrograms.endpoints_iff (R := inventoryRules) inventoryDecoder [row] context principal source target _).mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked_certificate,?_⟩,rfl,rfl⟩
  decide +kernel

/-- The same rule and receipt pool execute both displays, each yielding a
result whose tag is exactly the input tag. -/
theorem both_displays :
    let query := run (R := inventoryRules) inventoryDecoder context row [cert,converted]
    (wire 5).store (principal,target) ∈ query ((wire 5).store (principal,source)) ∧
    (wire 5).store (display,target) ∈ query ((wire 5).store (display,source)) :=
  ⟨replay (R := inventoryRules) inventoryDecoder context row _ (.head _) at_principal,
   replay (R := inventoryRules) inventoryDecoder context row _ (by simp) at_reduced_display⟩

/-- Reusing the old reflexivity code for the new display is rejected. -/
theorem conversion_required (out : Expr) :
    out ∉ run (R := inventoryRules) inventoryDecoder context row [cert] ((wire 5).store (display,source)) := by
  apply rejects (R := inventoryRules) inventoryDecoder context row cert display source _ out
  decide +kernel

end SearchTree

namespace VectorTree
open PositiveInductiveVectorTreeGuest ResultFold
open StructuralTreeFolds.VectorTree (row principal source target cert checked_certificate)
local instance : DecidableRel checkingRules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred checkingRules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (checkingRules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel checkingRules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel checkingRules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

abbrev display : Tower.Tm 5 := .var 4

def converted : Receipts.Instance (R := checkingRules) checkingDecoder [row] context :=
  { cert with conversion := .single (.betaPi (.var 5) (branchApp (.var 1) (.var 0))) }

theorem at_reduced_display : converted.endpoints (R := checkingRules) checkingDecoder display = some (source,target) := by
  apply (StructuralConvertedPrograms.endpoints_iff (R := checkingRules) checkingDecoder [row] context display source target _).mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked_certificate,?_⟩,rfl,rfl⟩
  decide +kernel

private theorem at_principal : cert.endpoints (R := checkingRules) checkingDecoder principal = some (source,target) := by
  apply (StructuralConvertedPrograms.endpoints_iff (R := checkingRules) checkingDecoder [row] context principal source target _).mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked_certificate,?_⟩,rfl,rfl⟩
  decide +kernel

/-- The same rule and receipt pool execute both displays, each yielding a
result whose tag is exactly the input tag. -/
theorem both_displays :
    let query := run (R := checkingRules) checkingDecoder context row [cert,converted]
    (wire 5).store (principal,target) ∈ query ((wire 5).store (principal,source)) ∧
    (wire 5).store (display,target) ∈ query ((wire 5).store (display,source)) :=
  ⟨replay (R := checkingRules) checkingDecoder context row _ (.head _) at_principal,
   replay (R := checkingRules) checkingDecoder context row _ (by simp) at_reduced_display⟩

/-- Reusing the old reflexivity code for the new display is rejected. -/
theorem conversion_required (out : Expr) :
    out ∉ run (R := checkingRules) checkingDecoder context row [cert] ((wire 5).store (display,source)) := by
  apply rejects (R := checkingRules) checkingDecoder context row cert display source _ out
  decide +kernel

end VectorTree

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedFolds
