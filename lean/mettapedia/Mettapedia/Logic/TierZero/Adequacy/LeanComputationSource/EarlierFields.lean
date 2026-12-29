module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSorting
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Earlier elimination through an arbitrary telescope

The file supplies domains and result indices. Field levels are
witnesses in the specification. If an index is missing, a derivation
at Prop licenses zero as a witness for that field.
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

namespace EarlierFields
open Elimination (inside under)
open UnseenValues (convert prop sortAt)
open LevelAgreement (context hypotheses)
open FieldLevels (origin)
open Mettapedia.Languages.Lean
open Determined (Telescope Separate)
open FieldIndices (Scope Indexed Visible)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names)
    {A : ClosedJudgment Judged B → Prop} {U : Nat}
    {Δ : List (Ty H V)} {hs : Facts Judged B (context Δ U)}
    {env : Scope B (context Δ U)} {is : List Spec.Expr}
    {ts : Telescope B (context Δ U)} {fs : List Spec.Field}

/-- Each displayed domain has the claimed sort after opening exactly
the previous domains. The contents of the domains are not inferred
from the index occurrences. -/
inductive Sorted (X : Places V) (M : Places B.Names) (A : ClosedJudgment Judged B → Prop) (U : Nat) :
    (Δ : List (Ty H V)) → Facts Judged B (context Δ U) →
      List Spec.Field → Telescope B (context Δ U) → Prop
  | result {Δ hs js : _} : Sorted X M A U Δ hs [] (.result js)
  | add {Δ hs : _} {f : Spec.Field} {fs a rest : _} :
      f.level.WF U →
      From A ⟨context Δ U,hs,convert a a (sortAt noSorts (origin X M Δ U f.level))⟩ →
      Sorted X M A U (expr :: Δ) (inside hs a) fs rest →
      Sorted X M A U Δ hs (f :: fs) (.add a rest)

/-- Only a level annotation may change, and only to zero. -/
def Lowers (f g : Spec.Field) := g = f ∨ g = {f with level := .zero}

theorem indexed_again {gs : List Spec.Field} (seen : Indexed is env fs ts)
    (changed : List.Forall₂ Lowers fs gs) : Indexed is env gs ts := by
  induction fs generalizing Δ gs with
  | nil => cases changed; exact seen
  | cons f fs ih =>
    cases seen with
    | add rest =>
      cases changed with
      | cons _ after => exact .add (ih (Δ := expr :: Δ) rest after)

include X M

variable [DecidableEq V]

/-- Every indicated proof field is independently converted to Prop.
In the other case the index is read from the result, counting the
remaining fields rather than the fields already passed. -/
theorem sufficient (present : hypotheses X M Δ U ⊆ hs)
    (seen : Indexed is env fs ts) (sorted : Sorted X M A U Δ hs fs ts)
    (visible : Visible is fs) : ts.Eligible A hs := by
  induction sorted with
  | result => trivial
  | @add Δ hs f fs a rest wf typing _ ih =>
    cases seen with
    | add later =>
      rw [Visible] at visible
      change (From A ⟨context Δ U,hs,convert a a prop⟩ ∨ rest.returns .zero) ∧
        rest.Eligible A (inside hs a)
      refine ⟨?_,ih (FieldSorting.push_support X M Δ present a) later visible.2⟩
      rcases visible.1 with low | returned
      · exact .inl (FieldSorting.proof X M Δ present wf low typing)
      · exact .inr ((FieldIndices.first_iff later).mpr returned)

omit [DecidableEq V] in
/-- An actual determination supplies a choice of field levels that
satisfies the specification. Proof fields can use the level of their
proof judgment directly. No uniqueness of typing is assumed. -/
theorem recover (seen : Indexed is env fs ts) (sorted : Sorted X M A U Δ hs fs ts)
    (ok : ts.Eligible A hs) :
    ∃ gs, List.Forall₂ Lowers fs gs ∧ Sorted X M A U Δ hs gs ts ∧ Visible is gs := by
  induction sorted with
  | result => exact ⟨[],.nil,.result,trivial⟩
  | @add Δ hs f fs a rest wf typing _ ih =>
    cases seen with
    | add later =>
      change (From A ⟨context Δ U,hs,convert a a prop⟩ ∨ rest.returns .zero) ∧
        rest.Eligible A (inside hs a) at ok
      obtain ⟨gs,changes,tail,all⟩ := ih later ok.2
      rcases ok.1 with proof | returned
      · exact ⟨{f with level := .zero} :: gs,.cons (.inr rfl) changes,
          .add (show VLevel.zero.WF U from trivial) proof tail,⟨.inl (by rfl),all⟩⟩
      · have idx := (FieldIndices.first_iff later).mp returned
        rw [changes.length_eq] at idx
        exact ⟨f :: gs,.cons (.inl rfl) changes,.add wf typing tail,⟨.inr idx,all⟩⟩

/-- Reusing the actual field witnesses is always sufficient. -/
theorem given (clean : ∀ a, A a → Separate a) (localFacts : ∀ a ∈ hs, Separate a)
    (present : hypotheses X M Δ U ⊆ hs) (j : Var (context Δ U) expr)
    {c : Spec.Constructor} (seen : Indexed c.ret env c.fields ts)
    (sorted : Sorted X M A U Δ hs c.fields ts)
    (visible : InductDecl.fieldsInRet c = true) :
    From A ⟨context Δ U,hs,Determined.ask (.var j) (ts.expression j)⟩ :=
  (Telescope.eligible_iff clean localFacts ts j).mpr
    (sufficient X M present seen sorted ((FieldIndices.fields_iff c).mp visible))

/-- The permission is exact up to the field-level witnesses. All
constructor names, parameters, field domains and types, recursion
information and return indices remain fixed. -/
theorem fixes_iff (clean : ∀ a, A a → Separate a) (localFacts : ∀ a ∈ hs, Separate a)
    (present : hypotheses X M Δ U ⊆ hs) (j : Var (context Δ U) expr)
    {c : Spec.Constructor} (seen : Indexed c.ret env c.fields ts)
    (sorted : Sorted X M A U Δ hs c.fields ts) :
    From A ⟨context Δ U,hs,Determined.ask (.var j) (ts.expression j)⟩ ↔
      ∃ gs, List.Forall₂ Lowers c.fields gs ∧ Sorted X M A U Δ hs gs ts ∧
        InductDecl.fieldsInRet {c with fields := gs} = true := by
  rw [Telescope.eligible_iff clean localFacts ts j]
  constructor
  · intro step
    obtain ⟨gs,lower,valid,ok⟩ := recover X M seen sorted step
    exact ⟨gs,lower,valid,(FieldIndices.fields_iff {c with fields := gs}).mpr ok⟩
  · rintro ⟨gs,lower,valid,allowed⟩
    exact sufficient X M present (indexed_again seen lower) valid
      ((FieldIndices.fields_iff {c with fields := gs}).mp allowed)

omit X M [DecidableEq V] in
theorem unchanged {gs : List Spec.Field} (changes : List.Forall₂ Lowers fs gs) :
    fs.map (fun f => (f.dom,f.type,f.kind)) = gs.map (fun f => (f.dom,f.type,f.kind)) := by
  induction changes with
  | nil => rfl
  | cons h _ ih => rcases h with rfl | rfl <;> simp only [List.map_cons,ih]

end EarlierFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
