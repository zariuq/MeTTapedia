module

public import Mettapedia.Logic.SaturatedModels.ObservedTypes
public import Mettapedia.Logic.SaturatedModels.ModelCompression

/-! # Two unary laws, two questions

The normal-form algebra retains both distinctions. All finite models
identify one pair, but one generated finite image separates the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObservedTypes.Exchange

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Regular

inductive Op | a | b | f | g deriving DecidableEq
open Op

abbrev sig : LPSignature.{0,0,0,0} where
  constants := Unit
  vars := Unit
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Op
  functionArity := fun _ => 1

abbrev Word := GroundTerm sig
def c : Word := .const ()
def push (s : Op) (t : Word) : Word := .app s (fun _ => t)
def letter (s : Op) (t : Term sig) : Term sig := .app s (fun _ => t)
def x : Term sig := .var ()

def cancel : Equation sig := ⟨letter g (letter f x), x⟩
def partialCancel : Equation sig :=
  ⟨letter a (letter b (letter f x)), letter f x⟩

def laws : Set (Equation sig) := {cancel, partialCancel}

structure Action (D : Type*) where
  point : D
  step : Op → D → D

variable {D : Type*}

def Action.table (A : Action D) : DTA sig D where
  constState _ := A.point
  funState s q := A.step s (q 0)
  relState r := r.elim

def Satisfies (A : Action D) : Prop :=
  (∀ t, A.step g (A.step f t) = t) ∧
  (∀ t, A.step a (A.step b (A.step f t)) = A.step f t)

theorem descends {A : Action D} (ok : Satisfies A) : Lawful A.table laws := by
  intro e he ρ _
  rcases (show e = cancel ∨ e = partialCancel from he) with rfl | rfl
  · exact ok.1 (ρ ())
  · exact ok.2 (ρ ())

/-- The extra equation needs two uses of finiteness. -/
theorem finite_forces [Finite D] {A : Action D} (ok : Satisfies A) (d : D) :
    A.step b (A.step a d) = d := by
  have onto := Finite.surjective_of_injective
    (Function.LeftInverse.injective (show Function.LeftInverse (A.step g) (A.step f) from ok.1))
  have undo : Function.LeftInverse (A.step a) (A.step b) := by
    intro t
    obtain ⟨x, rfl⟩ := onto t
    exact ok.2 x
  obtain ⟨y, rfl⟩ := Finite.surjective_of_injective undo.injective d
  rw [undo y]

def natAction : Action ℕ where
  point := 0
  step
    | a => Nat.pred
    | b => Nat.succ
    | f | g => id

def swap : Action Bool where
  point := false
  step
    | a | b => not
    | f | g => id

def one : Action Unit := ⟨(), fun _ => id⟩

theorem nat_control : Satisfies natAction ∧
    natAction.step b 0 ≠ 0 ∧ natAction.step b (natAction.step a 0) ≠ 0 :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, by decide, by decide⟩

theorem swap_laws : Satisfies swap := by
  constructor <;> decide

theorem named_controls :
    swap.table.evalGround (push b c) ≠ swap.table.evalGround c ∧
    swap.table.evalGround (push b (push a c)) = swap.table.evalGround c ∧
    Satisfies one ∧ one.table.evalGround (push b c) = one.table.evalGround c ∧
    one.table.evalGround (push b (push a c)) = one.table.evalGround c := by
  unfold Satisfies
  decide +kernel

theorem generated_image : Function.Surjective (view (descends swap_laws)) := by
  intro t
  cases t
  · exact ⟨⟦c⟧, rfl⟩
  · exact ⟨⟦push b c⟧, rfl⟩

/-- Prefix cancellation on already normalized tails. Neither b nor f
can start a redex. -/
def reduce : Op → List Op → List Op
  | g, f :: xs => xs
  | a, b :: f :: xs => f :: xs
  | s, xs => s :: xs

def nf : Action (List Op) := ⟨[], reduce⟩

theorem nf_laws : Satisfies nf := ⟨fun _ => rfl, fun _ => rfl⟩

def spell : List Op → Word
  | [] => c
  | s :: w => push s (spell w)

abbrev code := nf.table.evalGround

theorem meets (s : Op) (xs : List Op) :
    GroundCongruent laws (push s (spell xs)) (spell (reduce s xs)) := by
  cases s with
  | f | b => exact .refl _
  | g =>
    cases xs with
    | nil => exact .refl _
    | cons h t =>
      cases h with
      | f => exact .rule cancel (Or.inl rfl) (fun _ => spell t)
      | _ => exact .refl _
  | a =>
    cases xs with
    | nil => exact .refl _
    | cons h t =>
      cases h with
      | b =>
        cases t with
        | nil => exact .refl _
        | cons j ys =>
          cases j with
          | f => exact .rule partialCancel (Or.inr rfl) (fun _ => spell ys)
          | _ => exact .refl _
      | _ => exact .refl _

theorem canonical (t : Word) : GroundCongruent laws t (spell (code t)) := by
  induction t with
  | const k => cases k; exact .refl _
  | app s ts ih =>
    have h : GroundCongruent laws (.app s ts) (push s (spell (code (ts 0)))) := by
      apply GroundCongruent.app
      intro i
      have ei : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [ei]
      exact ih 0
    exact h.trans (meets s _)

theorem decide_equality (s t : Word) :
    GroundCongruent laws s t ↔ code s = code t := by
  refine ⟨(lawful_iff nf.table laws).1 (descends nf_laws) s t, fun eq => ?_⟩
  have h := canonical s
  rw [eq] at h
  exact h.trans (canonical t).symm

theorem distinguishes : ¬ GroundCongruent laws (push b c) c ∧
    ¬ GroundCongruent laws (push b (push a c)) c := by
  rw [decide_equality, decide_equality]
  decide

/-- Interpret the roles with any structure, not only generated ones. -/
def underlying (D : Type*) [S : (language sig).Structure D] : Action D where
  point := S.funMap (.constant ()) Fin.elim0
  step op t := S.funMap (.function op) (fun _ => t)

theorem satisfies_iff [S : (language sig).Structure D] :
    (∀ e ∈ laws, e.Valid D) ↔ Satisfies (underlying D) := by
  constructor
  · intro h
    exact ⟨fun y => h cancel (Or.inl rfl) (fun _ => y),
           fun y => h partialCancel (Or.inr rfl) (fun _ => y)⟩
  · intro h e he ρ
    rcases (show e = cancel ∨ e = partialCancel from he) with rfl | rfl
    · exact h.1 (ρ ())
    · exact h.2 (ρ ())

/-- The factor map of every finite target identifies the second pair.
A finite-image search that preserves this disequality can never succeed. -/
theorem every_finite_image [Finite D] [S : (language sig).Structure D]
    (valid : ∀ e ∈ laws, e.Valid D) :
    Compression.factor valid (⟦push b (push a c)⟧ : TermModel laws) =
    Compression.factor valid (⟦c⟧ : TermModel laws) :=
  finite_forces (satisfies_iff.mp valid) (underlying D).point

#print axioms every_finite_image
#print axioms named_controls
#print axioms nat_control
#print axioms decide_equality
#print axioms finite_forces
#print axioms generated_image
#print axioms distinguishes
end Mettapedia.Logic.SaturatedModels.ObservedTypes.Exchange
