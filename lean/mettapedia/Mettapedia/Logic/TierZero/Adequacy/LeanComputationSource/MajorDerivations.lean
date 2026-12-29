module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MajorInstances
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The premises for using an equation at its major argument

The restored family case requires an instance of an earlier
container, its declaration and its own equation permission.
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

namespace MajorDerivations

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head headSays saysAt)
open InductiveAdmission (declaration declarationAt firstAt)
open ContainerInstance (beneath shift substitute)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open CopiedConstructors (nextAt)


open MajorInputs MajorInstances
open Introductions (Predicate ReadingOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

inductive Needed (D : Predicate B) : Predicate B
  | parameter {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (k : T B Ω pos)
      (a : T B Ω expr) (b : T B (expr :: Ω) block) :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,ask b (under k)⟩ →
      Needed D ⟨Ω,hs,ask (paramAt noSorts a b) k⟩
  | member {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (t : T B Ω expr) (b : T B (expr :: Ω) block) :
      Needed D ⟨Ω,hs,ask (formerAt noSorts t b) first⟩
  | next {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (t : T B Ω expr) (b : T B (expr :: Ω) block) (k : T B Ω pos) :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,ask b (under k)⟩ →
      Needed D ⟨Ω,hs,ask (formerAt noSorts t b) (following k)⟩
  | nested {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (f t : T B Ω expr) (b : T B (expr :: Ω) block)
      (g : T B Ω head) (k : T B Ω pos) (q : T B (head :: Ω) expr)
      (d : T B Ω block) (l : T B Ω level) (e : T B Ω elimination)
      (r : T B Ω recTy) (y : T B Ω block) :
      D ⟨Ω,hs,ContainerInstance.ask f g k q d⟩ →
      D ⟨Ω,hs,headSays g (declaration l e r y)⟩ →
      D ⟨Ω,hs,EquationPermission.ask e⟩ →
      Needed D ⟨Ω,hs,ask (nestedAt noSorts f t b) first⟩
  | afterNested {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (f t : T B Ω expr) (b : T B (expr :: Ω) block) (k : T B Ω pos) :
      D ⟨Ω,hs,ask (substitute b f) k⟩ →
      Needed D ⟨Ω,hs,ask (nestedAt noSorts f t b) (following k)⟩

variable [DecidableEq V]

theorem introductions : ReadingOf (B := B) (judgment% "majorEquations") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | parameter k a b entry => exact .parameter k a b (lift _ entry)
    | member t b => exact .member t b
    | next t b k entry => exact .next t b k (lift _ entry)
    | nested f t b g k q d l e r y inst line ok =>
      exact .nested f t b g k q d l e r y (lift _ inst) (lift _ line) (lift _ ok)
    | afterNested f t b k entry => exact .afterNested f t b k (lift _ entry)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨case0,case1,case2,case3,case4⟩ u step
      cases step with
      | @parameter Ω hs k a b hit =>
        exact (parameter_use hs noSorts (three (kernel! k) (kernel! a) (kernel! b))).mp (case0 _ _ _ hs) hit
      | @member Ω hs t b =>
        exact (member_use hs noSorts (two (kernel! t) (kernel! b))).mp (case1 _ _ _ hs)
      | @next Ω hs t b k hit =>
        exact (next_use hs noSorts (three (kernel! t) (kernel! b) (kernel! k))).mp (case2 _ _ _ hs) hit
      | @nested Ω hs f t b g k q d l e r y inst line ok =>
        exact (nested_use hs noSorts
          (Fin.cons (kernel! f) (Fin.cons (kernel! t)
          (Fin.cons (kernel! b) (Fin.cons (kernel! g)
          (Fin.cons (kernel! k) (Fin.cons (kernel! q)
          (Fin.cons (kernel! d) (four (kernel! l) (kernel! e) (kernel! r) (kernel! y)))))))))).mp (case3 _ _ _ hs) ⟨inst,line,ok⟩
      | @afterNested Ω hs f t b k hit =>
        exact (afterNested_use hs noSorts (four (kernel! f) (kernel! t) (kernel! b) (kernel! k))).mp (case4 _ _ _ hs) hit
    · intro use
      exact ⟨fun _ σ θ hs => (parameter_use hs σ θ).mpr (fun hit => use (.parameter _ _ _ hit)),
        fun _ σ θ hs => (member_use hs σ θ).mpr (use (.member _ _)),
        fun _ σ θ hs => (next_use hs σ θ).mpr (fun hit => use (.next _ _ _ hit)),
        fun _ σ θ hs => (nested_use hs σ θ).mpr
          (fun hit => use (.nested _ _ _ _ _ _ _ _ _ _ _ hit.1 hit.2.1 hit.2.2)),
        fun _ σ θ hs => (afterNested_use hs σ θ).mpr (fun hit => use (.afterNested _ _ _ _ hit))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "majorEquations") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (b : T B Γ block) (k : T B Γ pos) :
    From A ⟨Γ,hs,ask b k⟩ ↔ Needed (From A) ⟨Γ,hs,ask b k⟩ :=
  introductions.recover clean quiet rfl

end MajorDerivations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
