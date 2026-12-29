module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyDependence
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MinorInputs
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Forced choices when forming a constructor method

A recursive field depends on the abstract block name. An ordinary
field cannot do so, even if its domain is a product and the
constructor belongs to a recursive mutual group.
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

namespace MinorSteps

open Elimination (under)
open ContainerInstance (shift substitute)
open AppliedFamily (appAt field)
open UnseenValues (head)
open DeclaredFeatures (recTy recurs)
open ParametricSource (ParameterTerms)
open MotiveTelescope (applied)
open MinorInputs (ask add Clear recovers_iff)
open RecursiveOccurrences (product_injective unchanged)
open FamilyDependence (Root Tracks)
open Determined (Telescope)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- The field writer really uses its family argument. This is
independent of the number and dependencies of the field arguments. -/
theorem dependent {g : T B (head :: Γ) expr} (root : Root g) (ts : Telescope B Γ) :
    Tracks (RecursiveArguments.family ts g) := by
  induction ts with
  | result args => exact (root.along_args args).depends
  | add w rest ih => exact (ih root.weaken).binder w

theorem outer (w : T B Γ expr) : reopenUnder expr (shift head w) = shift head (under w) := by
  simp only [reopenUnder,shift,under,weaken,rename_comp]
  rfl

structure Scope (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  library : FamilyDependence.External A
  ctx : FamilyDependence.Local hs
  clean : ∀ a, A a → Clear a
  quiet : ∀ a ∈ hs, Clear a

theorem Scope.weaken (ok : Scope A hs) : Scope A (FamilyFormation.below expr hs) := by
  refine ⟨ok.library,ok.ctx.weaken,ok.clean,?_⟩
  intro _ mem
  obtain ⟨a,present,rfl⟩ := List.mem_map.mp mem
  exact ok.quiet a present

variable [DecidableEq V] (ok : Scope A hs)
include ok

theorem last (r : T B Γ recTy) (d : T B Γ head) {b : T B (head :: Γ) expr}
    (root : Root b) (t c : T B Γ expr) (h : T B (expr :: Γ) expr) (n : T B Γ expr) :
    From A ⟨Γ,hs,ask r d b t c h n⟩ ↔
      ∃ p i, From A ⟨Γ,hs,AtMotive.ask b d p i⟩ ∧ n = substitute h (MinorInputs.atIndex i p c) := by
  rw [recovers_iff ok.clean ok.quiet]
  constructor
  · intro step
    generalize initial : b = f at step
    cases step with
    | plain | recursive => exact (root.headed.distinct initial).elim
    | finish _ _ _ _ atIndex =>
      cases initial
      exact ⟨_,_,atIndex,rfl⟩
  · rintro ⟨_,_,found,rfl⟩
    exact .finish _ _ _ _ found

/-- Adding an inductive hypothesis to an ordinary field would
require an occurrence of the distinguished family where the head
parameter is unused. Even a function field cannot admit that step. -/
theorem plain (r : T B Γ recTy) (d : T B Γ head) (w : T B Γ expr)
    (f : T B (head :: expr :: Γ) expr) (t : T B (expr :: Γ) expr)
    (c : T B Γ expr) (h : T B (expr :: Γ) expr) (n : T B Γ expr) :
    From A ⟨Γ,hs,ask r d (field (shift head w) (swapFirst f)) (field w t) c h n⟩ ↔
      ∃ n', n = field w n' ∧ From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask (under r) (under d) f t (applied c) (reopenUnder expr h) n'⟩ := by
  rw [recovers_iff ok.clean ok.quiet]
  constructor
  · intro step
    generalize first : field (shift head w) (swapFirst f) = g at step
    generalize second : field w t = q at step
    cases step with
    | plain _ _ _ _ _ sub =>
      have body := unchanged (product_injective first).2
      obtain ⟨dom,tail⟩ := product_injective second
      cases dom
      cases body
      cases tail
      exact ⟨_,rfl,sub⟩
    | recursive _ _ _ _ _ _ _ recField _ =>
      have domain := (product_injective first).1
      rw [← domain,outer] at recField
      exact (FamilyDependence.no_constant ok.library ok.ctx.weaken (under w) recField).elim
    | finish _ _ _ _ atIndex =>
      exact ((FamilyDependence.at_family ok.library ok.ctx atIndex).headed.distinct first.symm).elim
  · rintro ⟨n',rfl,sub⟩
    exact .plain _ _ _ _ _ sub

/-- A field that depends on the family forces recursion and binds
an extra hypothesis at the end of the pending list. -/
theorem recursive (r : T B Γ recTy) (d : T B Γ head)
    {b : T B (head :: Γ) expr} (depends : Tracks b)
    (w : T B Γ expr) (f : T B (head :: expr :: Γ) expr) (t : T B (expr :: Γ) expr)
    (c : T B Γ expr) (h : T B (expr :: Γ) expr) (n : T B Γ expr) :
    From A ⟨Γ,hs,ask r d (field b (swapFirst f)) (field w t) c h n⟩ ↔
      r = recurs ∧ ∃ z p e v n', n = field w n' ∧
        From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          RecursiveOccurrences.ask (reopenUnder expr b) (.var .zero) (under z) (under p) e v⟩ ∧
        From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask recurs (under d) f t (applied c)
            (add (reopenUnder expr h) (substitute e (under p))) n'⟩ := by
  rw [recovers_iff ok.clean ok.quiet]
  constructor
  · intro step
    generalize first : field b (swapFirst f) = g at step
    generalize second : field w t = q at step
    cases step with
    | plain => exact (depends.apart d _ (product_injective first).1).elim
    | recursive _ _ _ _ _ _ _ recField sub =>
      obtain ⟨familyHead,rest⟩ := product_injective first
      have body := unchanged rest
      obtain ⟨dom,tail⟩ := product_injective second
      cases dom
      cases familyHead
      cases body
      cases tail
      exact ⟨rfl,_,_,_,_,_,rfl,recField,sub⟩
    | finish _ _ _ _ atIndex =>
      exact ((FamilyDependence.at_family ok.library ok.ctx atIndex).headed.distinct first.symm).elim
  · rintro ⟨rfl,_,_,_,_,_,rfl,recField,sub⟩
    exact .recursive _ _ _ _ _ _ _ recField sub

end MinorSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
