module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductJudgment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeSubstitution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Application in the source logic

The selected argument is substituted in the result type, including under further binders. The argument on the right can be supplied independently with its comparison.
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

namespace ApplicationJudgment

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open AppliedFamily (appAt field)
open UnseenValues (convert convertAt sortAt sameLevel)
open Introductions (Predicate)
open ContainerInstance (substitute)

def sites : List Nat := evaluated% [names.idxOf "App"]

noncomputable section

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("f",expr),("g",expr),("a",expr),("c",expr),("A",expr),("B",.arrow expr expr)]
    [("B",1),("B",1),("f",0),("g",0),("a",0),("c",0),("A",0),("B",0)]
  let f : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let g : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 6))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 6))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 6))) .nil
  let b {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (5 : Fin 6))) (.cons x .nil)
  .mk [] E ([premise [] (convert f g (field A (b (.var .zero)))),premise [] (convert a c A)],
    convert (appAt noSorts f a) (appAt noSorts g c) (b a))

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)
    (θ : Given clause σ B Γ) :
    let f : T B Γ expr := kernel! θ (0 : Fin 6)
    let g : T B Γ expr := kernel! θ (1 : Fin 6)
    let a : T B Γ expr := kernel! θ (2 : Fin 6)
    let c : T B Γ expr := kernel! θ (3 : Fin 6)
    let A : T B Γ expr := kernel! θ (4 : Fin 6)
    let b : T B (expr::Γ) expr := kernel! θ (5 : Fin 6)
    Goes C D hs clause σ θ ↔
      (D ⟨Γ,hs,convert f g (field A b)⟩ ∧ D ⟨Γ,hs,convert a c A⟩ →
        D ⟨Γ,hs,convert (appAt noSorts f a) (appAt noSorts g c) (substitute b a)⟩) := by
  intro f g a c A b
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written f) (written g)
      (Returned.fieldAt (image σ) (written A) (writtenAtVar b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written c) (written A)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ)
      (appAt (image σ) (written f) (written a)) (appAt (image σ) (written g) (written c))
      (writtenAt (written a) b))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAt_eq])

theorem derive (closed : (pageOf logicText).Closed B D) {hs : Facts Judged B Γ}
    {f g a c A : T B Γ expr} {b : T B (expr::Γ) expr}
    (fn : D ⟨Γ,hs,convert f g (field A b)⟩) (arg : D ⟨Γ,hs,convert a c A⟩) :
    D ⟨Γ,hs,convert (appAt noSorts f a) (appAt noSorts g c) (substitute b a)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I clause List.mem_cons_self
  let θ : Given clause noSorts B Γ := fun (i : Fin 6) => match i with
    | 0 => kernel! f
    | 1 => kernel! g
    | 2 => kernel! a
    | 3 => kernel! c
    | 4 => kernel! A
    | 5 => kernel! b
  exact (use hs noSorts θ).mp (yes _ _ _ hs) ⟨fn,arg⟩

/-- A partial application can be extended in stages. The right
endpoint of each stage is the input type to its successor. -/
inductive Feed (R : T B Γ expr → T B Γ expr → T B Γ expr → Prop) :
    T B Γ expr → List (T B Γ expr) → List (T B Γ expr) → T B Γ expr → Prop where
  | stop {A} : Feed R A [] [] A
  | pass {A b a c xs ys t} :
      R a c A → Feed R (substitute b a) xs ys t →
      Feed R (field A b) (a::xs) (c::ys) t
  | change {A B' u xs ys t} :
      R A B' (sortAt noSorts u) → Feed R B' xs ys t → Feed R A xs ys t

variable {R S : T B Γ expr → T B Γ expr → T B Γ expr → Prop}
    {A T₁ T₂ : T B Γ expr} {xs ys us vs : List (T B Γ expr)}

omit [DecidableEq V] in
theorem Feed.map (steps : Feed R A xs ys T₁)
    (send : ∀ {a c t}, R a c t → S a c t) : Feed S A xs ys T₁ := by
  induction steps with
  | stop => exact .stop
  | pass h _ ih => exact .pass (send h) ih
  | change h _ ih => exact .change (send h) ih

omit [DecidableEq V] in
theorem Feed.append (first : Feed R A xs ys T₁) (second : Feed R T₁ us vs T₂) :
    Feed R A (xs ++ us) (ys ++ vs) T₂ := by
  induction first with
  | stop => exact second
  | pass h _ ih => exact .pass h (ih second)
  | change h _ ih => exact .change h (ih second)

omit [DecidableEq V] in
theorem Feed.cut (n : Nat) :
    Feed R A xs ys T₁ ↔ ∃ U, Feed R A (xs.take n) (ys.take n) U ∧
      Feed R U (xs.drop n) (ys.drop n) T₁ := by
  constructor
  · intro steps
    induction steps generalizing n with
    | stop => simp only [List.take_nil,List.drop_nil]; exact ⟨_,.stop,.stop⟩
    | pass h tail ih =>
      cases n with
      | zero => exact ⟨_,.stop,.pass h tail⟩
      | succ n =>
        obtain ⟨_,before,after⟩ := ih n
        exact ⟨_,.pass h before,after⟩
    | change h _ ih =>
      obtain ⟨_,before,after⟩ := ih n
      exact ⟨_,.change h before,after⟩
  · rintro ⟨_,before,after⟩
    simpa only [List.take_append_drop] using before.append after

/-- Composition in any interpretation closed under the authored
logic. The function can itself be the result of earlier work. -/
theorem apply_all (closed : (pageOf logicText).Closed B D) {hs : Facts Judged B Γ}
    {f g : T B Γ expr} (fn : D ⟨Γ,hs,convert f g A⟩)
    (steps : Feed (fun x y t => D ⟨Γ,hs,convert x y t⟩) A xs ys T₁) :
    D ⟨Γ,hs,convert (Returned.indices f xs) (Returned.indices g ys) T₁⟩ := by
  induction steps generalizing f g with
  | stop => exact fn
  | pass h _ ih => exact ih (derive closed fn h)
  | change h _ ih => exact ih (FieldSorting.change_type closed h fn)

end

end ApplicationJudgment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
