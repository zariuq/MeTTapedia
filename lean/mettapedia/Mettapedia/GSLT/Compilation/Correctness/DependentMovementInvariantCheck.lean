module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementInvariant
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementInvariantSlots

/-!
# Certifying closure at all movement declarations

A violation of closure must start at a point in the region, at one end
of an equation there, or at an excluded judgment. Each such target
supplies a concrete context, hypotheses and displayed fields. Recover the
substitution and inspect the actual ordered opening of this declaration.
An inconclusive reconstruction gives no certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

namespace Invariant

variable {ds : Signature} {n : Nat} (I : Invariant ds) (r : Scheme ds)

def testPoint (x : Endpoint r.size) (p : Point ds) : Bool :=
  Slots.test [x.type,x.value] [p.endpoint.type,p.endpoint.value] fun σ =>
    I.accepts (applyAt r p.context p.assumptions σ)

def testClaim (c : Call ds r.size) (q : Request ds) : Bool :=
  if c.index ≠ q.goal.index then true else
    Slots.test (forward c.values) (forward q.goal.values) fun σ =>
      I.accepts (applyAt r q.context q.assumptions σ)

def test : Bool :=
  match r.conclusion with
  | .judgment c => I.excluded.all (I.testClaim r c)
  | .step x _ | .path x _ => I.region.all (I.testPoint r x)
  | .equation a x y =>
    I.region.all (I.testPoint r ⟨a,x⟩) && I.region.all (I.testPoint r ⟨a,y⟩)
  | .apart .. | .absent .. => true

variable (Γ : Context n) (hs : List (Call ds n)) (σ : Assignment r.size n)

theorem at_point {x : Endpoint r.size} (tested : I.region.all (I.testPoint r x))
    (inside : Point.mk n Γ hs (x.atSub σ) ∈ I.region) :
    I.accepts (applyAt r Γ hs σ) :=
  Slots.covers [x.type,x.value] σ (fun τ => I.accepts (applyAt r Γ hs τ))
    (List.all_eq_true.mp tested _ inside)

theorem at_claim {c : Call ds r.size} (tested : I.excluded.all (I.testClaim r c))
    (inside : Request.mk n Γ hs (c.atSub σ) ∈ I.excluded) :
    I.accepts (applyAt r Γ hs σ) := by
  have seen := List.all_eq_true.mp tested _ inside
  unfold testClaim at seen
  rw [Call.forward_atSub] at seen
  rw [ite_eq_right (not_not.mpr (show c.index = (c.atSub σ).index from rfl))] at seen
  exact Slots.covers (forward c.values) σ (fun τ => I.accepts (applyAt r Γ hs τ)) seen

/-- The only possible counterexample at a tested point would have
the very substitution already inspected there. -/
theorem preserved (tested : I.test r) : I.Preserved r := by
  intro n Γ hs σ
  by_contra denied
  have result : I.permits (applyAt r Γ hs σ).result := by
    change I.permits (Sequent.mk n Γ hs (r.conclusion.atSub σ)) = true
    cases head : r.conclusion with
    | judgment c =>
      simp only [test,head] at tested
      exact decide_eq_true (fun member => denied (I.at_claim r Γ hs σ tested member))
    | step x y | path x y =>
      simp only [test,head] at tested
      exact decide_eq_true (fun inside => (denied (I.at_point r Γ hs σ tested inside)).elim)
    | equation a x y =>
      simp only [test,head,Bool.and_eq_true] at tested
      exact decide_eq_true (iff_of_false
        (fun inside => denied (I.at_point r Γ hs σ tested.1 inside))
        (fun inside => denied (I.at_point r Γ hs σ tested.2 inside)))
    | apart | absent => rfl
  exact denied (Bool.or_eq_true_iff.mpr (.inr result))

variable (T : Theory) (J : Invariant T.judgments)

def check : Bool :=
  J.excluded.all (fun q => decide (q.goal ∉ q.assumptions)) && T.sites.all J.test

theorem certified (ok : J.check T) : J.Closed T := by
  obtain ⟨hypotheses,sites⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun _ m => of_decide_eq_true (List.all_eq_true.mp hypotheses _ m),
    fun s m => J.preserved s (List.all_eq_true.mp sites _ m)⟩

theorem at_site (ok : J.check T) (i : T.Index) :
    J.Preserved (T.atIndex i) :=
  (J.certified T ok).sites _ (List.get_mem _ _)

theorem no_path (ok : J.check T) {q : Query T} {x y : Point T.judgments}
    (path : observe q = .path x y) (inside : x ∈ J.region) (outside : y ∉ J.region) :
    ¬ Derives T q := by
  intro yes
  have seen := (J.certified T ok).holds yes
  rw [Holds,permits,path,decide_eq_true_iff] at seen
  exact outside (seen inside)

theorem no_step (ok : J.check T) {q : Query T} {x y : Point T.judgments}
    (step : observe q = .step x y) (inside : x ∈ J.region) (outside : y ∉ J.region) :
    ¬ Derives T q := by
  intro yes
  have seen := (J.certified T ok).holds yes
  rw [Holds,permits,step,decide_eq_true_iff] at seen
  exact outside (seen inside)

#print axioms at_point
#print axioms at_claim
#print axioms preserved
#print axioms certified
#print axioms at_site
#print axioms no_path
#print axioms no_step

end Invariant
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
