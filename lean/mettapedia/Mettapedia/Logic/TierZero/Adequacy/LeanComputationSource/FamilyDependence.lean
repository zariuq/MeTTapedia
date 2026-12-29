module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursiveArguments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AtMotive
import all Init.Data.Repr
import all Lean.Level

/-!
# Distinguishing ordinary and recursive fields

Substitution into the family of a recursive field determines which
name was supplied. The property is propagated through the actual
recursor premises, even under a dependent function space.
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

namespace FamilyDependence

open Elimination (under)
open ContainerInstance (shift substitute)
open AppliedFamily (appAt field)
open UnseenValues (head const)
open ConstructorLookup (pos first following)
open InductiveAdmission (memberAt)
open ParametricSource (ParameterTerms)
open AtMotive (along)
open RecursorFacts (motive)
open RecursiveOccurrences (ask)
open Introductions (Clear)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- The declaration name occurs in the result of the field.
This is a property of the higher-order input before instantiation,
even when the target name appears elsewhere in the context. -/
def Tracks (f : T B (head :: Γ) expr) : Prop :=
  ∀ ⦃x y : T B Γ head⦄, substitute f x = substitute f y → x = y

/-- A family used by the recursor has a member at the head of
its parameter spine. The member number can itself be open. -/
inductive Root : T B (head :: Γ) expr → Prop
  | member (k : T B (head :: Γ) pos) :
      Root (const (memberAt noSorts (.var .zero) k))
  | apply {f : T B (head :: Γ) expr} (a : T B (head :: Γ) expr) :
      Root f → Root (appAt noSorts f a)

theorem Root.depends {f : T B (head :: Γ) expr} (known : Root f) : Tracks f := by
  induction known with
  | member k =>
    intro x y eq
    change const (memberAt noSorts x (substitute k x)) =
      const (memberAt noSorts y (substitute k y)) at eq
    generalize substitute k x = i at eq
    generalize substitute k y = j at eq
    cases eq
    rfl
  | @apply f a _ ih =>
    intro x y eq
    change appAt noSorts (substitute f x) (substitute a x) =
      appAt noSorts (substitute f y) (substitute a y) at eq
    exact ih (AtMotive.app_injective eq).1

theorem Root.weaken {f : T B (head :: Γ) expr} (known : Root f) :
    Root (reopenUnder expr f) := by
  induction known with
  | member k => exact .member (reopenUnder expr k)
  | @apply f a _ ih => exact .apply (reopenUnder expr a) ih

theorem Root.along_args {f : T B (head :: Γ) expr} (known : Root f)
    (xs : List (T B Γ expr)) : Root (along f xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact known
  | append_singleton ys a ih => rw [AtMotive.last]; exact .apply _ ih

theorem Root.headed {f : T B (head :: Γ) expr} (known : Root f) :
    RecursiveArguments.Headed f := by
  cases known with
  | member => exact .root _
  | apply => exact .application _ _

theorem Tracks.apart {f : T B (head :: Γ) expr} (depends : Tracks f) (d : T B Γ head) (w : T B Γ expr) :
    f ≠ shift head w := by
  intro eq
  have same (x : T B Γ head) : substitute f x = w := by
    rw [eq]
    exact inst_weaken _ _
  have impossible := depends ((same (memberAt noSorts d first)).trans
    (same (memberAt noSorts d (following first))).symm)
  cases impossible

theorem Tracks.binder {f : T B (head :: expr :: Γ) expr} (depends : Tracks f) (w : T B Γ expr) :
    Tracks (field (shift head w) (swapFirst f)) := by
  intro x y eq
  have openField (d : T B Γ head) :
      substitute (field (shift head w) (swapFirst f)) d =
      field w (substitute f (under d)) := by
    change field (inst (S := ParameterTerms Terms B) (weaken w) d)
      (Mettapedia.OSLF.Binding.bind (liftSub (extend d) [expr]) (swapFirst f)) = _
    rw [inst_weaken,fill_exchanged]
  rw [openField,openField] at eq
  have equal := depends (RecursiveOccurrences.product_injective eq).2
  exact rename_injective (Strengthener.ofWeaken (ParameterTerms Terms B) expr) equal

/-- The extra local assumptions carried when entering a field may
include motives. Their family argument must represent a member. -/
inductive Visible : J B Γ → Prop
  | other {j} : Clear (judgment% "motive") j → Visible j
  | active {d t f s p} : Root f → Visible (motive d t f s p)

def External (A : ClosedJudgment Judged B → Prop) : Prop :=
  ∀ j, A j → RecursiveOccurrences.Clear j ∧ AtMotive.Clear j ∧ Clear (judgment% "motive") j

def Local (hs : Facts Judged B Γ) : Prop :=
  ∀ j ∈ hs, RecursiveOccurrences.Clear j ∧ AtMotive.Clear j ∧ Visible j

theorem Local.weaken (ctx : Local hs) : Local (FamilyFormation.below expr hs) := by
  intro j mem
  obtain ⟨prior,here,rfl⟩ := List.mem_map.mp mem
  obtain ⟨n,m,good⟩ := ctx prior here
  refine ⟨n,m,?_⟩
  cases good with
  | other h => exact .other h
  | @active d t f s p h =>
    exact .active (d := under d) (t := under t) (s := under s) (p := under p) h.weaken

theorem Local.add_motive (ctx : Local hs) (d : T B Γ head) (t s : T B Γ expr)
    {f : T B (head :: Γ) expr} (h : Root f) :
    Local (motive (under d) (under t) (reopenUnder expr f) (under s) (.var .zero) ::
      FamilyFormation.below expr hs) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact ⟨by nofun,by nofun,.active h.weaken⟩
  · exact ctx.weaken _ old

variable [DecidableEq V] (library : External A)
include library

theorem at_family (ctx : Local hs) {f d p i} (hit : From A ⟨Γ,hs,AtMotive.ask f d p i⟩) :
    Root f := by
  obtain ⟨_,_,_,xs,known,rfl,_⟩ := (AtMotive.iff_spine
    (fun a h => (library a h).2.1) (fun a h => (ctx a h).2.1)
    (fun a h => (library a h).2.2) _ _ _ _).mp hit
  cases (ctx _ known).2.2 with
  | other bad => exact (bad rfl).elim
  | active root => exact root.along_args xs

def Condition (u : Query Judged B) : Prop :=
  Local u.hypotheses → ∀ ⦃f a d p e v⦄, u.conclusion = ask f a d p e v → Tracks f

omit library [DecidableEq V] in
theorem apart {u : Query Judged B} (away : RecursiveOccurrences.Clear u.conclusion) :
    Condition u := by
  intro _ _ _ _ _ _ _ eq
  exact (away (congrArg (fun j => j.head.index) eq)).elim

theorem step {u : Query Judged B}
    (needed : RecursiveOccurrences.Needed (fun q => From A q ∧ Condition q) u) :
    Condition u := by
  intro ctx f a d p e v same
  cases needed with
  | first _ h =>
    cases same
    exact (at_family library ctx h.1).depends
  | more _ _ _ _ h =>
    cases same
    exact (h.2 ctx.weaken rfl).binder _

theorem holds {u : Query Judged B} (shown : From A u) : Condition u := by
  refine MutualReadings.invariant ?_ ?_ ?_ shown
  · intro Ω ls a m h
    exact apart (u := ⟨Ω,ls,a⟩) (h a m).1 h
  · intro ps q rule
    rcases rule with law | line
    · cases law
      exact apart (by nofun)
    · cases line with
      | line _ hit => exact apart (library _ hit).1
  · intro q
    by_cases excluded : RecursiveOccurrences.Clear q.conclusion
    · exact .inl (apart excluded)
    · exact .inr ⟨_,_,_,not_not.mp excluded,RecursiveOccurrences.introductions,fun _ h => step library h⟩

theorem recursive (ctx : Local hs) {f a d p e v}
    (hit : From A ⟨Γ,hs,ask f a d p e v⟩) : Tracks f :=
  holds library hit ctx rfl

theorem no_constant (ctx : Local hs) (w : T B Γ expr) {a d p e v} :
    ¬ From A ⟨Γ,hs,ask (shift head w) a d p e v⟩ :=
  fun proof => (recursive library ctx proof).apart d w rfl

end FamilyDependence
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
