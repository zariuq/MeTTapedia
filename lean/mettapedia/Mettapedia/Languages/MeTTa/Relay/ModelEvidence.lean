module

public import Mettapedia.Languages.MeTTa.Relay.ModelInterpretation

/-!
# Disjunctions as positions, conjuncts as a dependent product

A successful literal has an identity witness or a function from an
identity to the empty type. A positive row is the right-associated sum
of those types. We prove that it is equivalent to choosing a position
at which the independent interpreter reports truth. This use of
subsingleton elimination is local to numerical equality.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ModelInterpretation

open Mettapedia.Logic.LP ClauseModels
open Handler AllResults PartialInterpretation TableRequests GradualModels

variable {σ : TableRequests.Signature} {n : ℕ}

def HoldsAt (I : Interpretation σ) (ρ : σ.vars → Fin n) : Test σ → Prop
  | .inl p => I.predicate p.symbol (fun i => value I ρ (p.args i)) = 1
  | .inr (s,t) => value I ρ s = value I ρ t

def Signed (I : Interpretation σ) (ρ : σ.vars → Fin n) : Lit (Test σ) → Type
  | .pos p => PLift (HoldsAt I ρ p)
  | .neg p => PLift (HoldsAt I ρ p) → Empty

variable (I : Interpretation σ) (ρ : σ.vars → Fin n)

instance signed_subsingleton (l : Lit (Test σ)) : Subsingleton (Signed I ρ l) := by
  cases l <;> unfold Signed <;> infer_instance

theorem signed_iff (l : Lit (Test σ)) :
    Nonempty (Signed I ρ l) ↔ passes I ρ l = true := by
  have eq (p : Test σ) : HoldsAt I ρ p ↔ check I ρ p = true := by
    rcases p with a | ⟨s,t⟩ <;> simp [HoldsAt,check]
  cases l with
  | pos p => exact ⟨fun ⟨a⟩ => (eq p).mp a.down, fun h => ⟨⟨(eq p).mpr h⟩⟩⟩
  | neg p =>
    rw [passes, Bool.not_eq_true', ← Bool.not_eq_true, ← eq]
    exact ⟨fun ⟨f⟩ a => (f ⟨a⟩).elim, fun no => ⟨fun h => (no h.down).elim⟩⟩

def Disjunction : GradualModels.Row σ → Type
  | [] => Empty
  | l::ls => Signed I ρ l ⊕ Disjunction ls

def Hit (ls : GradualModels.Row σ) := {i : Position ls // passes I ρ (ls.get i) = true}

def locate : (ls : GradualModels.Row σ) → Disjunction I ρ ls → Hit I ρ ls
  | [], impossible => impossible.elim
  | l::_, .inl proof => ⟨0,(signed_iff I ρ l).mp ⟨proof⟩⟩
  | _::ls, .inr rest =>
    let later := locate ls rest
    ⟨later.val.succ,later.property⟩

theorem locate_bijective (ls : GradualModels.Row σ) : Function.Bijective (locate I ρ ls) := by
  induction ls with
  | nil =>
    constructor
    · intro a; exact a.elim
    · rintro ⟨i,_⟩; exact Fin.elim0 i
  | cons l ls ih =>
    constructor
    · intro a b h
      change Signed I ρ l ⊕ Disjunction I ρ ls at a b
      cases a with
      | inl x =>
        cases b with
        | inl y => rw [Subsingleton.elim x y]
        | inr y => exact (Fin.succ_ne_zero _ (congrArg Subtype.val h.symm)).elim
      | inr x =>
        cases b with
        | inl y => exact (Fin.succ_ne_zero _ (congrArg Subtype.val h)).elim
        | inr y =>
          have same : locate I ρ ls x = locate I ρ ls y :=
            Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h))
          rw [ih.1 same]
    · rintro ⟨i,h⟩
      cases i using Fin.cases with
      | zero =>
        obtain ⟨x⟩ := (signed_iff I ρ l).mpr h
        exact ⟨.inl x,rfl⟩
      | succ j =>
        obtain ⟨x,hx⟩ := ih.2 ⟨j,h⟩
        exact ⟨.inr x,Subtype.ext (congrArg Fin.succ (congrArg Subtype.val hx))⟩

noncomputable def disjuncts (ls : GradualModels.Row σ) : Disjunction I ρ ls ≃ Hit I ρ ls :=
  Equiv.ofBijective _ (locate_bijective I ρ ls)

variable [DecidableEq σ.vars]

def Conjunction (pos : 0 < n) (cs : Problem σ) (v : Interpretation σ) :=
  (j : Fin cs.length) → (a : Valuation n (cs.get j)) →
    Disjunction v (extend pos (support (cs.get j)) a) (cs.get j)

noncomputable def instances (pos : 0 < n) (cs : Problem σ) :
    Conjunction pos cs I ≃ Matrix pos cs I :=
  Equiv.piCongrRight fun j => Equiv.piCongrRight fun _ => disjuncts I _ (cs.get j)

noncomputable def build {pos : 0 < n} {cs : Problem σ} {w : Partial σ n}
    (proof : Affirm pos cs w) :
    ∀ v, Honors w v → Conjunction pos cs v :=
  fun v h => (instances v pos cs).symm (positive proof v h)

noncomputable def deny {pos : 0 < n} {cs : Problem σ} {w : Partial σ n}
    (proof : Against pos cs w) :
    ∀ v, Honors w v → Conjunction pos cs v → Empty :=
  fun v h term => negative proof v h (instances v pos cs term)

end Mettapedia.Languages.MeTTa.Relay.ModelInterpretation
