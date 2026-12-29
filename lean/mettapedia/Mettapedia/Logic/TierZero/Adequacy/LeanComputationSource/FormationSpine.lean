module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BlockFormation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Decomposing a dependent declaration at any boundary

Keeping the scope as an index lets a later contributor use the earlier
parameters and families directly. At the cut both the visible hypotheses
and the level of the final result are fixed.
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

namespace FormationSpine
open ConstructorLookup (done Row tableOfRows)
open ConstructorFormation (RowReady repeats)
open BlockFormation (Separate withFormer formed)
open Elimination (inside under block paramAt formerAt whereAt)
open FieldFormation (arity among)
open UnseenValues (sortAt convert)
open MutualFeatures (nested)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ Ξ : List (Ty H V)}

/-- A sequence of parameters and type formers. Its endpoints index
the initial scope and the scope where the body is written. -/
inductive Header (B : Frame (Constructor.signature Terms V)) :
    List (Ty H V) → List (Ty H V) → Type
  | stop {Γ : List (Ty H V)} : Header B Γ Γ
  | parameter {Γ Δ : List (Ty H V)} (a : T B Γ expr) (rest : Header B (expr :: Γ) Δ) : Header B Γ Δ
  | former {Γ Δ : List (Ty H V)} (t : T B Γ expr) (rest : Header B (expr :: Γ) Δ) : Header B Γ Δ

noncomputable section

def wrap {Γ Δ : List (Ty H V)} : Header B Γ Δ → T B Δ block → T B Γ block
  | .stop, b => b
  | .parameter a p, b => paramAt noSorts a (wrap p b)
  | .former t p, b => formerAt noSorts t (wrap p b)

def lift {s : Ty H V} {Γ Δ : List (Ty H V)} : Header B Γ Δ → T B Γ s → T B Δ s
  | .stop, a => a
  | .parameter _ p, a | .former _ p, a => lift p (under a)

def enter {Γ Δ : List (Ty H V)} : Header B Γ Δ → Facts Judged B Γ → Facts Judged B Δ
  | .stop, hs => hs
  | .parameter a p, hs => enter p (inside hs a)
  | .former t p, hs => enter p (withFormer hs t)

def append {Γ Δ : List (Ty H V)} : Header B Γ Δ → Header B Δ Ξ → Header B Γ Ξ
  | .stop, q => q
  | .parameter a p, q => .parameter a (append p q)
  | .former t p, q => .former t (append p q)

theorem wrap_append (p : Header B Γ Δ) (q : Header B Δ Ξ) (b : T B Ξ block) :
    wrap (append p q) b = wrap p (wrap q b) := by
  induction p with
  | stop => rfl
  | parameter a p ih => rw [append,wrap,wrap,ih]
  | former t p ih => rw [append,wrap,wrap,ih]

theorem lift_append {s : Ty H V} (p : Header B Γ Δ) (q : Header B Δ Ξ) (a : T B Γ s) :
    lift (append p q) a = lift q (lift p a) := by
  induction p with
  | stop => rfl
  | parameter a p ih => rw [append,lift,lift,ih]
  | former t p ih => rw [append,lift,lift,ih]

theorem enter_append (p : Header B Γ Δ) (q : Header B Δ Ξ) (hs : Facts Judged B Γ) :
    enter (append p q) hs = enter q (enter p hs) := by
  induction p with
  | stop => rfl
  | parameter a p ih => rw [append,enter,enter,ih]
  | former t p ih => rw [append,enter,enter,ih]

variable {hs : Facts Judged B Γ} {A : ClosedJudgment Judged B → Prop}

theorem enters (p : Header B Γ Δ) (safe : ∀ j ∈ hs, Separate j) :
    ∀ j ∈ enter p hs, Separate j := by
  induction p with
  | stop => exact safe
  | parameter a _ ih => exact ih (BlockFormation.enter safe a)
  | former t _ ih => exact ih (BlockFormation.list_family safe t)

theorem visible (p : Header B Γ Δ) (safe : ∀ j ∈ hs, ConstructorFields.Local j) :
    ∀ j ∈ enter p hs, ConstructorFields.Local j := by
  induction p with
  | stop => exact safe
  | parameter a _ ih => exact ih (ConstructorFields.under_field safe a)
  | former t _ ih => exact ih (BlockFormation.family_names safe t)

/-- Extending a header neither revokes nor grants family status to
an existing name. New parameters and new families are distinct. -/
theorem prior (p : Header B Γ Δ) (safe : ∀ j ∈ hs, ConstructorFields.Local j) (x : Var Γ expr) :
    among (lift p (.var x)) ∈ enter p hs ↔ among (.var x) ∈ hs := by
  induction p with
  | stop => rfl
  | parameter a tail ih =>
    exact (ih (ConstructorFields.under_field safe a) (.succ x)).trans
      (ConstructorFields.earlier_family safe x a)
  | former t tail ih =>
    exact (ih (BlockFormation.family_names safe t) (.succ x)).trans
      (BlockFormation.listed safe x t)

/-- Obligations are ordered by the scope where they arise. The type
former must also end at the level agreed by all members of the block. -/
def Ready (A : ClosedJudgment Judged B → Prop) {Γ Δ : List (Ty H V)} :
    Header B Γ Δ → Facts Judged B Γ → T B Γ level → Prop
  | .stop, _, _ => True
  | .parameter a p, hs, l =>
    (∃ u, From A ⟨_,hs,convert a a (sortAt noSorts u)⟩) ∧ Ready A p (inside hs a) (under l)
  | .former t p, hs, l =>
    (∃ u, From A ⟨_,hs,convert t t (sortAt noSorts u)⟩) ∧
    From A ⟨_,hs,arity t l⟩ ∧ Ready A p (withFormer hs t) (under l)

theorem ready_append (p : Header B Γ Δ) (q : Header B Δ Ξ) (l : T B Γ level) :
    Ready A (append p q) hs l ↔ Ready A p hs l ∧ Ready A q (enter p hs) (lift p l) := by
  induction p with
  | stop => rw [append,Ready,enter,lift,true_and]
  | parameter a p ih =>
    rw [append,Ready,Ready,enter,lift,ih,and_assoc]
  | former t p ih =>
    rw [append,Ready,Ready,enter,lift,ih]
    simp only [and_assoc]

section
variable [DecidableEq V]
variable (lines : ∀ j, A j → Separate j) (safe : ∀ j ∈ hs, Separate j)
include lines safe

/-- Cut a mutual declaration between any two binders. A successful
first part gives precisely the context for the remainder. -/
theorem formation_iff (p : Header B Γ Δ) (l : T B Γ level) (e : T B Γ elimination) (b : T B Δ block) :
    From A ⟨Γ,hs,formed l e (wrap p b)⟩ ↔ Ready A p hs l ∧
      From A ⟨Δ,enter p hs,formed (lift p l) (lift p e) b⟩ := by
  induction p with
  | stop => simp [wrap,Ready,enter,lift]
  | parameter a p ih =>
    rw [wrap,BlockFormation.parameter_iff lines safe,ih (BlockFormation.enter safe a)]
    simp only [Ready,enter,lift,and_assoc]
  | former t p ih =>
    rw [wrap,BlockFormation.former_iff lines safe,ih (BlockFormation.list_family safe t)]
    simp only [Ready,enter,lift,and_assoc]

theorem ordinary_iff (p : Header B Γ Δ) (l : T B Γ level) (e : T B Γ elimination)
    (rows : List (Row B Δ)) :
    From A ⟨Γ,hs,formed l e (wrap p (whereAt noSorts (tableOfRows rows)))⟩ ↔
      Ready A p hs l ∧ (∀ r ∈ rows, RowReady (From A) (enter p hs) (lift p l) (lift p e) r) ∧
        From A ⟨Δ,enter p hs,sameLevel (lift p l) (lift p l)⟩ := by
  rw [formation_iff lines safe,BlockFormation.table_iff lines (enters p safe)]

theorem auxiliary_iff (p : Header B Γ Δ) (l : T B Γ level) (e : T B Γ elimination)
    (f t : T B Δ expr) (b : T B (expr :: Δ) block) :
    From A ⟨Γ,hs,formed l e (wrap p (nested f t b))⟩ ↔
      Ready A p hs l ∧ From A ⟨Δ,enter p hs,BlockFormation.expanded (lift p l) (lift p e) (nested f t b)⟩ := by
  rw [formation_iff lines safe,BlockFormation.auxiliary_iff lines (enters p safe)]

theorem cannot_hide (p : Header B Γ Δ) (l : T B Γ level) (e : T B Γ elimination)
    (rows : List (Row B Δ)) (g : T B Δ seqTy) :
    ¬ From A ⟨Γ,hs,formed l e (wrap p (whereAt noSorts (rows.foldr Row.write (repeats g))))⟩ := by
  intro valid
  exact BlockFormation.repeated_tail lines (enters p safe) _ _ _ _
    ((formation_iff lines safe p _ _ _).mp valid).2

end
end

end FormationSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
