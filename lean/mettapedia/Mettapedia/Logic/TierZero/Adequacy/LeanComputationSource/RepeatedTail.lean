module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Introductions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The repeated suffix of a constructor table

The four readings of repeats discard public constructors, row
boundaries and structure markers. The first Repeats marker fixes
the entire residual table. Without that marker there is no answer.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RepeatedTail
open ConstructorLookup (ctor done stop marker flag Row emitRow tableOfRows)
open ConstructorFormation (repeatAt entryAt closeAt repeats)
open Elimination (markedAt)
open Introductions (Predicate ReadingOf Generates)

def sites : List Nat := evaluated%
  (["RepeatsHere","RepeatsConstructor","RepeatsComplete","RepeatsStructure"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V) (g r : T B Γ seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "repeats"),τ⟩,.cons g (.cons r .nil)⟩

abbrev ask (g r : T B Γ seqTy) := askAt noSorts g r

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def here : Rule :=
  let E := scope (names := []) [("G",seqTy)]
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([],ask (repeats g) g)

def entry : Rule :=
  let E := scope (names := []) [("C",expr),("G",seqTy),("R",seqTy)]
  let c : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (1 : Fin 3))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (ask g r)],ask (ctor c g) r)

def boundary : Rule :=
  let E := scope (names := []) [("G",seqTy),("R",seqTy)]
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (0 : Fin 2))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (ask g r)],ask (stop g) r)

def record : Rule :=
  let E := scope (names := []) [("w",eta),("G",seqTy),("R",seqTy)]
  let w : T (unknowns E) [] eta := .op (.inr (.mk (0 : Fin 3))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (1 : Fin 3))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (ask g r)],ask (marker w g) r)

abbrev allSites := [here,entry,boundary,record]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem here_use (θ : Given here σ B Γ) :
    let g : T B Γ seqTy := kernel! θ (0 : Fin 1)
    Goes C D hs here σ θ ↔ D ⟨Γ,hs,ask (repeats g) g⟩ := by
  intro g
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (repeatAt (image σ) (written g)) (written g))
    (by kernel_rfl) (by rw [sorts_none (image σ),written_eq])

theorem entry_use (θ : Given entry σ B Γ) :
    let c : T B Γ expr := kernel! θ (0 : Fin 3)
    let g : T B Γ seqTy := kernel! θ (1 : Fin 3)
    let r : T B Γ seqTy := kernel! θ (2 : Fin 3)
    Goes C D hs entry σ θ ↔
      (D ⟨Γ,hs,ask g r⟩ → D ⟨Γ,hs,ask (ctor c g) r⟩) := by
  intro c g r
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written g) (written r)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := askAt (image σ) (entryAt (image σ) (written c) (written g)) (written r))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq]; rfl)

theorem boundary_use (θ : Given boundary σ B Γ) :
    let g : T B Γ seqTy := kernel! θ (0 : Fin 2)
    let r : T B Γ seqTy := kernel! θ (1 : Fin 2)
    Goes C D hs boundary σ θ ↔
      (D ⟨Γ,hs,ask g r⟩ → D ⟨Γ,hs,ask (stop g) r⟩) := by
  intro g r
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written g) (written r)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := askAt (image σ) (closeAt (image σ) (written g)) (written r))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq]; rfl)

theorem record_use (θ : Given record σ B Γ) :
    let w : T B Γ eta := kernel! θ (0 : Fin 3)
    let g : T B Γ seqTy := kernel! θ (1 : Fin 3)
    let r : T B Γ seqTy := kernel! θ (2 : Fin 3)
    Goes C D hs record σ θ ↔
      (D ⟨Γ,hs,ask g r⟩ → D ⟨Γ,hs,ask (marker w g) r⟩) := by
  intro w g r
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written g) (written r)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := askAt (image σ) (markedAt (image σ) (written w) (written g)) (written r))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq]; rfl)

end


inductive Needed (D : Predicate B) : Predicate B
  | here {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (g : T B Ω seqTy) :
      Needed D ⟨Ω,hs,ask (repeats g) g⟩
  | entry {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (c : T B Ω expr) {g r} :
      D ⟨Ω,hs,ask g r⟩ → Needed D ⟨Ω,hs,ask (ctor c g) r⟩
  | boundary {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {g r} :
      D ⟨Ω,hs,ask g r⟩ → Needed D ⟨Ω,hs,ask (stop g) r⟩
  | record {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (w : T B Ω eta) {g r} :
      D ⟨Ω,hs,ask g r⟩ → Needed D ⟨Ω,hs,ask (marker w g) r⟩

theorem introductions : ReadingOf (B := B) (judgment% "repeats") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | here _ => exact .here _
    | entry c h => exact .entry c (lift _ h)
    | boundary h => exact .boundary (lift _ h)
    | record w h => exact .record w (lift _ h)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨h,c,b,w⟩ q step
      cases step with
      | @here Ω hs g => exact (here_use hs noSorts (one (kernel! g))).mp (h _ _ _ hs)
      | @entry Ω hs t g r rest =>
        exact (entry_use hs noSorts (three (kernel! t) (kernel! g) (kernel! r))).mp (c _ _ _ hs) rest
      | @boundary Ω hs g r rest =>
        exact (boundary_use hs noSorts (two (kernel! g) (kernel! r))).mp (b _ _ _ hs) rest
      | @record Ω hs mark g r rest =>
        exact (record_use hs noSorts (three (kernel! mark) (kernel! g) (kernel! r))).mp (w _ _ _ hs) rest
    · intro step
      exact ⟨fun _ σ θ hs => (here_use hs σ θ).mpr (step (.here _)),
        fun _ σ θ hs => (entry_use hs σ θ).mpr (fun h => step (.entry _ h)),
        fun _ σ θ hs => (boundary_use hs σ θ).mpr (fun h => step (.boundary h)),
        fun _ σ θ hs => (record_use hs σ θ).mpr (fun h => step (.record _ h))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "repeats") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,ask g r⟩ ↔ Needed (From A) ⟨Γ,hs,ask g r⟩ :=
  introductions.recover clean quiet rfl

theorem first_iff (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,ask (repeats g) r⟩ ↔ r = g := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step
    rfl
  · rintro rfl
    exact .here _

theorem missing (r : T B Γ seqTy) : ¬ From A ⟨Γ,hs,ask done r⟩ := by
  rw [recovers_iff clean quiet]
  intro step
  cases step


theorem constructors_iff (xs : List (T B Γ expr)) (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,ask (emitRow xs g) r⟩ ↔ From A ⟨Γ,hs,ask g r⟩ := by
  induction xs with
  | nil =>
    change From A ⟨Γ,hs,ask (stop g) r⟩ ↔ _
    rw [recovers_iff clean quiet]
    exact ⟨fun step => by cases step with | boundary h => exact h, fun h => .boundary h⟩
  | cons c xs ih =>
    change From A ⟨Γ,hs,ask (ctor c (emitRow xs g)) r⟩ ↔ _
    rw [recovers_iff clean quiet]
    exact ⟨fun step => by cases step with | entry _ h => exact ih.mp h, fun h => .entry _ (ih.mpr h)⟩

theorem row_iff (row : Row B Γ) (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,ask (row.write g) r⟩ ↔ From A ⟨Γ,hs,ask g r⟩ := by
  unfold Row.write
  split
  · exact constructors_iff clean quiet _ _ _
  · rw [recovers_iff clean quiet]
    have strip := constructors_iff clean quiet row.fields g r
    exact ⟨fun step => by cases step with | record _ h => exact strip.mp h,
      fun h => .record _ (strip.mpr h)⟩

theorem through (rows : List (Row B Γ)) (tail r : T B Γ seqTy) :
    From A ⟨Γ,hs,ask (rows.foldr Row.write tail) r⟩ ↔ From A ⟨Γ,hs,ask tail r⟩ := by
  induction rows with
  | nil => exact Iff.rfl
  | cons row _ ih => rw [List.foldr_cons,row_iff clean quiet,ih]

theorem table (rows : List (Row B Γ)) (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,ask (rows.foldr Row.write (repeats g)) r⟩ ↔ r = g := by
  rw [through clean quiet,first_iff clean quiet]

theorem no_tail (rows : List (Row B Γ)) (r : T B Γ seqTy) :
    ¬ From A ⟨Γ,hs,ask (tableOfRows rows) r⟩ := by
  rw [tableOfRows,through clean quiet]
  exact missing clean quiet r

theorem first_only (rows : List (Row B Γ)) :
    ¬ From A ⟨Γ,hs,ask (rows.foldr Row.write (repeats (repeats done))) done⟩ := by
  rw [table clean quiet]
  nofun

/-- At the boundary the ordinary formation judgment and the expanded
view must agree on exactly the two tails passed to the next judgment.
The ordinary headers can differ in the two views. -/
theorem boundary_iff (lines : ∀ a, A a → ConstructorFormation.Clear a)
    (locals : ∀ a ∈ hs, ConstructorFormation.Clear a)
    (l : T B Γ level) (e : T B Γ elimination) (left right : List (Row B Γ))
    (g h r s : T B Γ seqTy) :
    From A ⟨Γ,hs,ConstructorFormation.forms l e (left.foldr Row.write (repeats g)) (repeats r)⟩ ∧
      From A ⟨Γ,hs,ask (right.foldr Row.write (repeats h)) s⟩ ↔
      (∀ row ∈ left, ConstructorFormation.RowReady (From A) hs l e row) ∧ r = g ∧ s = h := by
  rw [ConstructorFormation.deferred_iff lines locals,table clean quiet,and_assoc]
  refine and_congr_right (fun _ => and_congr_left (fun _ => ?_))
  exact ⟨fun eq => by cases eq; rfl,congrArg _⟩

end RepeatedTail
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
