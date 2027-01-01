module

public import Mettapedia.GSLT.Control.QuestionBasis
public import Mettapedia.GSLT.Logic.WeightedPartitionRefinement
public import Mathlib.Data.Fintype.BigOperators

/-!
# Separating decisions and modal observations

A family of situations demanding pairwise different decisions gives
a lower bound on the number of binary observations. In a finite
weighted transition system, partition refinement also computes an
exact decision for every formula of the generated threshold logic.
An indispensable question for that decision has a modal witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.QuestionBasis

open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.WeightedAdequacy

variable {X V Q A D : Type*} [DecidableEq Q]

/-- Every decoding of a fixed additional set of binary questions
has this bound. The controller's accepted policy may vary. -/
theorem capacity {base : X → V} {ask : Q → X → Bool} {accept : (X → A) → Prop}
    {qs : Finset Q} (ok : Sufficient base ask accept qs)
    {I : Type*} [Fintype I] (sample : I → X)
    (same : ∀ i j, base (sample i) = base (sample j))
    (different : ∀ p, accept p → Function.Injective (p ∘ sample)) :
    Fintype.card I ≤ 2 ^ qs.card := by
  obtain ⟨p,h,c⟩ := ok
  let code (i : I) (q : ↥qs) := ask q.val (sample i)
  have injective : Function.Injective code := by
    intro i j eq
    apply different p h
    apply c
    exact (agree ..).mpr ⟨same i j,fun q hq => congrFun eq ⟨q,hq⟩⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code injective

section Weighted

universe uX uK uE uL uA
variable {State : Type uX} {K : Type uK} [AddCommMonoid K]
variable (W : WeightedSpan.{uX,uK,uE,uL,uA} State K)
variable [Fintype State] [DecidableEq State] [DecidableEq K] [Fintype W.span.Edge]
variable [Fintype W.Label] [DecidableEq W.Label] [Fintype W.Atom]
variable [∀ a x, Decidable (W.observes a x)]

/-- A row of the stabilized table identifies the whole block of a state. -/
def signature (s : State) := W.refine (Fintype.card (State × State)) s

theorem signature_iff (positive : Positive K) (s t : State) :
    signature W s = signature W t ↔ W.LogicallyEquivalent thresholdTest s t := by
  rw [W.logicallyEquivalent_iff_refine positive]
  have e := W.refine_equivalence (Fintype.card (State × State))
  constructor
  · intro rows
    exact (congrFun rows t).trans (e.refl t)
  · intro same
    funext x
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => e.trans (e.symm same) h,fun h => e.trans same h⟩

theorem modal_iff (positive : Positive K) (base : State → V) (ask : Q → State → D)
    (qs : Finset Q) :
    Sufficient base ask (fun p => p = signature W) qs ↔
      ∀ s t, view base ask qs s = view base ask qs t → W.LogicallyEquivalent thresholdTest s t := by
  constructor
  · rintro ⟨_,rfl,h⟩ s t same
    exact (signature_iff W positive s t).mp (h s t same)
  · exact fun h => ⟨_,rfl,fun s t same => (signature_iff W positive s t).mpr (h s t same)⟩

theorem modal_witness (positive : Positive K) {base : State → V} {ask : Q → State → D}
    {pool qs : Finset Q} (best : Minimum base ask (fun p => p = signature W) pool qs)
    {q : Q} (inside : q ∈ qs) :
    ∃ x y, view base ask (qs.erase q) x = view base ask (qs.erase q) y ∧
      ask q x ≠ ask q y ∧ ∃ φ, W.sat thresholdTest φ x ∧ ¬W.sat thresholdTest φ y := by
  classical
  obtain ⟨_,rfl,c⟩ := best.2.1
  obtain ⟨x,y,same,diff,obs⟩ := separates best inside rfl c
  have mismatch : ¬ W.LogicallyEquivalent thresholdTest x y :=
    fun h => obs ((signature_iff W positive x y).mpr h)
  obtain ⟨φ,dist⟩ := not_forall.mp mismatch
  by_cases hit : W.sat thresholdTest φ x
  · exact ⟨x,y,same,diff,φ,hit,fun other => dist (iff_of_true hit other)⟩
  · exact ⟨y,x,same.symm,Ne.symm diff,φ,by
      by_contra miss
      exact dist (iff_of_false hit miss),hit⟩

end Weighted

namespace Coordinates

inductive Question where | north | west | diagonal
  deriving DecidableEq

open Question

abbrev Room := Bool × Bool

def read : Question → Room → Bool
  | north,r => r.1
  | west,r => r.2
  | diagonal,r => r.1 == r.2

inductive Key where | nw | ne | sw | se
  deriving DecidableEq

def fits : Room → Key → Prop
  | (true,true),k => k = .nw
  | (true,false),k => k = .ne
  | (false,true),k => k = .sw
  | (false,false),k => k = .se

def unlocks (p : Room → Key) := ∀ r, fits r (p r)

theorem exact_two :
    Minimum (fun _ : Room => "room") read unlocks {north,west,diagonal} {north,west} := by
  refine ⟨by simp,?_,?_⟩
  · let choose (r : Room) : Key :=
      if r.1 then (if r.2 then .nw else .ne) else (if r.2 then .sw else .se)
    refine ⟨choose,?_,?_⟩
    · rintro ⟨a,b⟩
      cases a <;> cases b <;> rfl
    · intro x y eq
      have h := ((agree ..).mp eq).2
      exact congrArg choose (Prod.ext (h north (by simp)) (h west (by simp)))
  · intro s _ enough
    have low := capacity enough (fun x : Room => x) (fun _ _ => rfl) (by
      intro p all
      rintro ⟨a,b⟩ ⟨c,d⟩ same
      have h := all (a,b)
      have k := all (c,d)
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all only [Function.comp_apply,fits] <;> simp_all)
    rw [show Fintype.card Room = 4 by decide] at low
    change 2 ≤ s.card
    by_contra! less
    rcases (by omega : s.card = 0 ∨ s.card = 1) with zero | one
    · rw [zero] at low
      exact (by decide : ¬4 ≤ (2 : Nat)^0) low
    · rw [one] at low
      exact (by decide : ¬4 ≤ (2 : Nat)^1) low

end Coordinates
end Mettapedia.GSLT.Control.QuestionBasis
