module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalSteps
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalEqualities
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Local conversion recovered from the complete logical source

A conversion in this fragment has a reference derivation with no
imported constants or additional equations. The terms may contain
nested lambda abstractions, products, lets and universe parameters.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace LocalSoundness

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers logicFormers)
open Ordinary (From)
open Files (Names Issued)
open UnseenValues (convert)
open LocalEqualities (limited)
open LocalJudgments (Sound Typed Comparison)
open LocalSyntax (Reads)
open LevelAgreement (written)

abbrev code (r : Reading limited) := clauseOf logicFormers r
def expected := LocalSteps.termCodes ++ equations

def partTest (i : Nat) :=
  codedFrom code (0 + i * 5) ((expected.drop (i*5)).take 5)

kernel_checks chunks : partTest below 6

theorem found_all : (readings limited).isOk = true ∧ (found limited).map code = expected :=
  found_of_coded (by kernel_reflexivity)
    (codedFrom_portions 5 6 (by decide +kernel) chunks)

variable {N : Type} (M : Places N) {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {a b t : T (Names N) Ω expr}

/-- The entire local subpresentation is closed under the typed
interpretation, including clauses with premises under new binders. -/
theorem closed : (pageOf limited).Closed (Names N) fun q =>
    Sound ConstantTable.start (codeSequent noParameters M numbers (allProved q)) := by
  refine closed_text_of_keeps (F := logicFormers) (d := limited) (B := Names N) (X := noParameters) (M := M)
    (P := Sound ConstantTable.start) (readings_found found_all.1)
    (fun _ _ _ mem => LocalJudgments.hypothesis mem) ?_
  intro r h
  change r ∈ (found limited).map code at h
  rw [found_all.2] at h
  exact LocalSteps.all r h

theorem sound (clean : LocalEqualities.clear hs)
    (proof : From (Issued []) ⟨Ω,hs,convert a b t⟩) :
    Sound ConstantTable.start (codeSequent noParameters M numbers
      (allProved (rs := Judged) (B := Names N) ⟨Ω,hs,convert a b t⟩)) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have reduced := (LocalEqualities.equality C clean).mp proof
  refine reduced (fun q => Sound ConstantTable.start (codeSequent noParameters M numbers (allProved q))) ?_ ?_
  · exact (closedOf_split (inferences limited) C (ofClaims_of_fits LocalEqualities.selection.fits) _).mp
      (((pageOf limited).closed_logic (Names N) C _).mpr (closed M))
  intro ps q law _
  apply LocalJudgments.beyond (statedBy_code numbers noParameters M (plain q.conclusion))
  cases law <;> exact (by decide +kernel : 4 ≤ logicText.judgments.length)


abbrev tree (a : T (Names N) Ω expr) := (coding numbers noParameters M).tree a

theorem comparison (clean : LocalEqualities.clear hs)
    (proof : From (Issued []) ⟨Ω,hs,convert a b t⟩) {U : Nat} {Γ : List Spec.LocalDecl}
    (ctx : LocalJudgments.Context ConstantTable.start U Γ (written noParameters M hs)) :
    Comparison ConstantTable.start U Γ (tree M a) (tree M b) (tree M t) := by
  let Δ := Ω.map (codeTy numbers.formers noParameters.number)
  have ok : Sound ConstantTable.start ⟨Δ,written noParameters M hs,LocalJudgments.equation (tree M a) (tree M b) (tree M t)⟩ :=
    sound M clean proof
  exact ok.comparison ctx

/-- At fixed spellings the recovered comparison has exactly the
two original terms and their common type. -/
theorem typed (clean : LocalEqualities.clear hs)
    (proof : From (Issued []) ⟨Ω,hs,convert a b t⟩) {U : Nat} {Γ : List Spec.LocalDecl}
    (ctx : LocalJudgments.Context ConstantTable.start U Γ (written noParameters M hs))
    {x y A : Spec.Expr} (left : Reads ConstantTable.start U Γ.length (tree M a) x)
    (right : Reads ConstantTable.start U Γ.length (tree M b) y) (type : Reads ConstantTable.start U Γ.length (tree M t) A) :
    Typed ConstantTable.start U Γ x y A :=
  (comparison M clean proof ctx).at_terms left right type

theorem raised (hs : Facts Judged (Names N) Ω) :
    written noParameters M (FamilyFormation.below level hs) =
      (written noParameters M hs).map (·.lift 0 1) := by
  have one (j : J (Names N) Ω) :
      codeJudgment numbers noParameters M (plain (j.weaken [level])) =
        (codeJudgment numbers noParameters M (plain j)).lift 0 1 :=
    code_weaken [level] (plain j)
  induction hs with
  | nil => rfl
  | cons j hs ih => exact congrArg₂ List.cons (one j) ih

theorem parameters {D : ConstantTable.Table} (U : Nat) :
    LocalJudgments.Context D U [] (written noParameters M (Ordinary.context N U)) := by
  suffices ∀ j ∈ written noParameters M (Ordinary.context N U),
      ∃ i < U, j = equal (.idx i) (.idx i) by
    intro j h
    obtain ⟨i,hi,rfl⟩ := this j h
    simpa only [List.length_nil,Nat.zero_add] using
      (LocalJudgments.Assumption.parameter (D := D) (Γ := []) hi)
  induction U with
  | zero => intro j h; cases h
  | succ n ih =>
    intro j h
    change j ∈ equal (.idx 0) (.idx 0) ::
      written noParameters M (FamilyFormation.below level (Ordinary.context N n)) at h
    rw [raised] at h
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨0,Nat.succ_pos _,rfl⟩
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp old
    obtain ⟨i,lt,rfl⟩ := ih _ mem
    exact ⟨i+1,Nat.succ_lt_succ lt,rfl⟩

theorem clear (U : Nat) : LocalEqualities.clear (Ordinary.context N U) := by
  induction U with
  | zero => intro j h; cases h
  | succ n ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl | old
    · change LocalEqualities.absent 2 = false
      rfl
    obtain ⟨_,past,rfl⟩ := List.mem_map.mp old
    exact ih _ past

end LocalSoundness
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
