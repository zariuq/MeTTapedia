module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationInputs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSupply
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Field consumption in a constructor equation

The symbol exposed by the result of the constructor selects the
recursor. Both endpoints and the proposed type are inspected under
the same binder.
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

namespace EquationSteps

open Elimination (under)
open ContainerInstance (shift substitute applyArgs)
open AppliedFamily (appAt field)
open UnseenValues (head)
open ParametricSource (ParameterTerms)
open EquationInputs (ask add Clear recovers_iff)
open RecursiveOccurrences (product_injective unchanged)
open FamilyDependence (Root Tracks)
open Determined (Telescope)
open MotiveTable (Table member former ArgsIn)
open FieldIndices.Scope (lam)
open AtMotive (along)
open Mettapedia.Languages.Lean

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- One obligation with three outputs. In particular two unrelated
derivations for the sides of an equation cannot be spliced here. -/
structure Equation (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) where
  left : T B Γ expr
  right : T B Γ expr
  type : T B Γ expr

noncomputable section

def wrap (w : T B Γ expr) (inner : Equation B (expr :: Γ)) : Equation B Γ :=
  ⟨lam w inner.left,lam w inner.right,field w inner.type⟩

abbrev question (s f : T B (head :: Γ) expr) (t c z : T B Γ expr)
    (k : T B (expr :: Γ) expr) (eq : Equation B Γ) :=
  ask s f t c z k eq.left eq.right eq.type

def result (s : T B (head :: Γ) expr) (c z : T B Γ expr) (k : T B (expr :: Γ) expr)
    (d : T B Γ head) (p : T B Γ expr) (xs : ArgsIn B Γ) : Equation B Γ :=
  ⟨appAt noSorts (applyArgs (substitute s d) xs) c,
   substitute k z,appAt noSorts (applyArgs p xs) c⟩

end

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

theorem terminal {owner : T B Γ head} {params values : ArgsIn B Γ}
    (tab : Table hs owner params values) {j : Nat} {p : T B Γ expr} (slot : values[j]? = some p)
    (s : T B (head :: Γ) expr) (xs : ArgsIn B Γ) (w c z : T B Γ expr) (k : T B (expr :: Γ) expr)
    (eq : Equation B Γ) :
    From A ⟨Γ,hs,question s (along (former j params) xs) w c z k eq⟩ ↔
      eq = result s c z k (member owner j) p xs := by
  obtain ⟨l,r,y⟩ := eq
  unfold question
  dsimp only
  rw [recovers_iff ok.clean ok.quiet]
  have finish (u : T B Γ expr) : MinorInputs.atIndex (along (.var .zero) xs) u c =
      appAt noSorts (applyArgs u xs) c := by
    rw [MinorInputs.atIndex,substitute,RecursiveArguments.supply_args]
  constructor
  · intro step
    generalize initial : along (former j params) xs = f at step
    cases step with
    | plain | recursive =>
      exact (((MotiveTable.root j params).along_args xs).headed.distinct initial).elim
    | finish _ _ _ _ _ atIndex =>
      rw [← initial] at atIndex
      obtain ⟨rfl,chosen,rfl⟩ := (MotiveTable.select ok.library ok.ctx tab _ _).mp atIndex
      cases Option.some.inj (slot.symm.trans chosen)
      rw [finish,finish]
      rfl
  · intro matched
    cases matched
    have answer := (MotiveTable.select ok.library ok.ctx tab j xs
      (d := member owner j) (p := p) (f := along (.var .zero) xs)).mpr ⟨rfl,slot,rfl⟩
    have built := EquationInputs.Needed.finish (D := From A) s w c z k answer
    rw [finish,finish] at built
    exact built

theorem plain (s : T B (head :: Γ) expr) (w : T B Γ expr)
    (f : T B (head :: expr :: Γ) expr) (t : T B (expr :: Γ) expr)
    (c z : T B Γ expr) (k : T B (expr :: Γ) expr) (eq : Equation B Γ) :
    From A ⟨Γ,hs,question s (field (shift head w) (swapFirst f)) (field w t) c z k eq⟩ ↔
      ∃ inner, eq = wrap w inner ∧ From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          question (reopenUnder expr s) f t (MotiveTelescope.applied c) (MotiveTelescope.applied z)
            (reopenUnder expr k) inner⟩ := by
  obtain ⟨l,r,y⟩ := eq
  unfold question
  dsimp only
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
      exact ⟨⟨_,_,_⟩,rfl,sub⟩
    | recursive _ _ _ _ _ _ _ _ recField _ =>
      have domain := (product_injective first).1
      rw [← domain,MinorSteps.outer] at recField
      exact (FamilyDependence.no_constant ok.library ok.ctx.weaken (under w) recField).elim
    | finish _ _ _ _ _ atIndex =>
      exact ((FamilyDependence.at_family ok.library ok.ctx atIndex).headed.distinct first.symm).elim
  · rintro ⟨⟨l',r',y'⟩,matchEq,sub⟩
    cases matchEq
    exact .plain _ _ _ _ _ sub

theorem recursive (owner : T B Γ head) (s : T B (head :: Γ) expr) {b : T B (head :: Γ) expr} (depends : Tracks b)
    (w : T B Γ expr) (f : T B (head :: expr :: Γ) expr) (t : T B (expr :: Γ) expr)
    (c z : T B Γ expr) (k : T B (expr :: Γ) expr) (eq : Equation B Γ) :
    From A ⟨Γ,hs,question s (field b (swapFirst f)) (field w t) c z k eq⟩ ↔
      ∃ x inner, FieldSupply.SuppliedAtField A hs .call (fun d _ => substitute s d) b x ∧
        eq = wrap w inner ∧ From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          question (reopenUnder expr s) f t (MotiveTelescope.applied c) (MotiveTelescope.applied z)
            (add (reopenUnder expr k) x) inner⟩ := by
  obtain ⟨l,r,y⟩ := eq
  unfold question
  dsimp only
  rw [recovers_iff ok.clean ok.quiet]
  constructor
  · intro step
    generalize first : field b (swapFirst f) = g at step
    generalize second : field w t = q at step
    cases step with
    | plain => exact (depends.apart owner _ (product_injective first).1).elim
    | recursive _ _ _ _ _ _ d p recField sub =>
      obtain ⟨familyHead,rest⟩ := product_injective first
      have body := unchanged rest
      obtain ⟨dom,tail⟩ := product_injective second
      cases dom
      cases familyHead
      cases body
      cases tail
      exact ⟨_,⟨_,_,_⟩,⟨d,p,_,_,recField,rfl⟩,rfl,sub⟩
    | finish _ _ _ _ _ atIndex =>
      exact ((FamilyDependence.at_family ok.library ok.ctx atIndex).headed.distinct first.symm).elim
  · rintro ⟨x,⟨l',r',y'⟩,⟨d,p,e,v,recField,rfl⟩,matchEq,sub⟩
    cases matchEq
    exact .recursive _ _ _ _ _ _ _ _ recField sub

end EquationSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
