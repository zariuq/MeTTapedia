module

public import Mathlib.Order.FixedPoints
public import Mettapedia.Logic.Derivation

/-!
# The same local inference test at two different fixed points

A finite family of equations can name its own entries. Local checking of
every entry provides a post-fixed set. An inductive interpretation also
needs a well-founded justification, whereas a coinductive interpretation
can use that post-fixed set directly. The one-element example separates
the two conclusions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph
open Mettapedia.Logic

variable {J : Type} (rules : List J → J → Prop)

/-- Immediate consequence with all premises drawn from X. -/
def consequences : Set J →o Set J where
  toFun X := {j | ∃ ps, rules ps j ∧ ∀ x ∈ ps, x ∈ X}
  monotone' := by
    rintro X Y sub j ⟨ps,step,fromX⟩
    exact ⟨ps,step,fun x mem => sub (fromX x mem)⟩

theorem inductive_iff (j : J) :
    j ∈ (consequences rules).lfp ↔ Derives rules j := by
  constructor
  · intro mem
    have closed : consequences rules {x | Derives rules x} ≤ {x | Derives rules x} := by
      rintro x ⟨ps,h,children⟩
      exact .node ps x h children
    exact (consequences rules).lfp_le closed mem
  · intro proof
    induction proof with
    | node ps x step _ ih =>
      rw [← (consequences rules).map_lfp]
      exact ⟨ps,step,ih⟩

variable {I : Type} (label : I → J) (deps : I → List I)

/-- The premises of each step are precisely its cited judgments. Their
order and multiplicity survive the passage through local names. -/
def Justified : Prop := ∀ i, rules ((deps i).map label) (label i)

/-- Valid for a logic explicitly interpreted at its greatest fixed point.
No finiteness of the ambient set of judgments is required. -/
theorem member_gfp (h : Justified rules label deps) (i : I) :
    label i ∈ (consequences rules).gfp := by
  have closed : Set.range label ≤ consequences rules (Set.range label) := by
    rintro _ ⟨j,rfl⟩
    refine ⟨_,h j,?_⟩
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨k,rfl⟩
  exact (consequences rules).le_gfp closed (Set.mem_range_self i)

/-- A rank converts the local justification into a finite proof. This
uses no rule of coinduction. -/
theorem ranked (h : Justified rules label deps) (rank : I → Nat)
    (earlier : ∀ i j, j ∈ deps i → rank j < rank i) (i : I) :
    Derives rules (label i) := by
  refine .node _ _ (h i) ?_
  intro x mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  exact ranked h rank earlier k
termination_by rank i
decreasing_by exact earlier _ _ hk

variable {rules} (w : RuleWitness.{0,0} rules)

/-- The same checkable witnesses can be used to establish the local
condition. Which observation is justified depends on the logic. -/
theorem checked (reason : I → w.W)
    (accept : ∀ i, w.isInstance (reason i) ((deps i).map label) (label i) = true) :
    Justified rules label deps :=
  fun i => w.sound _ _ _ (accept i)

def circular (ps : List Nat) (j : Nat) : Prop := ps = [j]

theorem loop_separates (j : Nat) :
    j ∈ (consequences circular).gfp ∧ j ∉ (consequences circular).lfp := by
  constructor
  · exact member_gfp circular (fun _ : Fin 1 => j) (fun i => [i]) (fun _ => rfl) 0
  · rw [inductive_iff]
    intro h
    apply Derives.least (rules := circular) (fun _ => False) _ h
    intro ps x eq below
    exact below x (by rw [show ps = [x] from eq]; simp)

end Mettapedia.Logic.TierZero.QMetagraph
