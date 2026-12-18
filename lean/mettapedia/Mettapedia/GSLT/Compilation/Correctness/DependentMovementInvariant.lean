module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTyping

/-!
# Invariants of conditional movement

An invariant may distinguish entire dependent points. It remembers the
hypotheses and endpoint types, including at a change of sort. Equations
preserve membership in both directions. A positive step and any finite
path preserve membership forwards.

A declaration that would cross the boundary must have an outstanding
collection or a premise already excluded by the invariant. The same
condition applies to a declaration of an excluded judgment. This
mutual argument uses the least joint closure, so it covers arbitrary
proof depth and recursive premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

open Relation (EqvGen ReflTransGen)

structure Invariant (ds : Signature) where
  region : List (Point ds)
  excluded : List (Request ds)

namespace Invariant

variable {ds : Signature} (I : Invariant ds)

def localClaim (q : Sequent ds) : Bool :=
  match q.goal with
  | .judgment c => decide (Request.mk q.depth q.context q.assumptions c ∉ I.excluded)
  | _ => true

def permits (q : Sequent ds) : Bool :=
  match observe q with
  | .ordinary => I.localClaim q
  | .step x y | .path x y => decide (x ∈ I.region → y ∈ I.region)
  | .equation x y => decide (x ∈ I.region ↔ y ∈ I.region)

abbrev Holds (q : Sequent ds) : Prop := I.permits q

theorem judgment (q : Request ds) : I.Holds (ask q) ↔ q ∉ I.excluded :=
  decide_eq_true_iff

theorem edge {q : Sequent ds} {x y : Point ds} (arrow : PathPremises.step observe q = some (x,y))
    (ok : I.Holds q) : x ∈ I.region → y ∈ I.region := by
  unfold PathPremises.step at arrow
  split at arrow
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj arrow)
    simpa only [Holds,permits,h,decide_eq_true_iff] using ok
  · contradiction

theorem along {x y : Point ds} (path : ReflTransGen (PathPremises.Edge observe I.Holds) x y) :
    x ∈ I.region → y ∈ I.region := by
  induction path with
  | refl => exact id
  | tail _ step ih =>
    obtain ⟨q,arrow,h⟩ := step
    exact fun m => I.edge arrow h (ih m)

theorem conversion {x y : Point ds} (chain : EqvGen (PathConversion.equation observe I.Holds) x y) :
    x ∈ I.region ↔ y ∈ I.region := by
  induction chain with
  | rel a b h =>
    obtain ⟨q,equation,ok⟩ := h
    simpa only [Holds,permits,equation,decide_eq_true_iff] using ok
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- Only ready firings with permitted children can contribute a result.
All formal substitutions are tested, including ones whose formation
would fail independently. -/
def accepts (f : Firing ds) : Bool :=
  !f.obligations.waiting.isEmpty || !f.obligations.children.all I.permits || I.permits f.result

def Preserved (r : Scheme ds) :=
  ∀ {n : Nat} (Γ : Context n) (hs : List (Call ds n)) (σ : Assignment r.size n),
    I.accepts (applyAt r Γ hs σ)

structure Closed (T : Theory) (I : Invariant T.judgments) : Prop where
  hypotheses : ∀ q ∈ I.excluded, q.goal ∉ q.assumptions
  sites : ∀ r ∈ T.sites, I.Preserved r

namespace Closed

variable {T : Theory} {I : Invariant T.judgments} (h : I.Closed T)

include h

theorem instantiated {q : Query T} (instanceAt : InstanceAt T I.Holds q) : I.Holds q := by
  obtain ⟨i,_,Γ,hs,σ,rfl,ready,_,children⟩ := instanceAt
  have required := h.sites _ (List.get_mem T.sites (i.cast T.count)) Γ hs σ
  have checked := List.all_eq_true.mpr children
  simpa only [accepts,atIndex,ready,checked,List.isEmpty_nil,Bool.not_true,Bool.false_or] using required

theorem direct {q : Query T} (evidence : Direct T I.Holds q) : I.Holds q := by
  cases evidence with
  | source inst => exact h.instantiated inst
  | assumption Γ hs c mem _ =>
    exact (I.judgment ⟨_,Γ,hs,c⟩).mpr (fun excluded => h.hypotheses _ excluded mem)
  | structural q different _ =>
    obtain ⟨_,Γ,hs,goal⟩ := q
    cases goal <;> first | rfl | cases different
  | conversion Γ hs a x y _ chain =>
    exact decide_eq_true (I.conversion chain)

theorem advances (q : Query T) (progress : Advance T I.Holds q) : I.Holds q := by
  unfold Advance at progress
  cases seen : observe q with
  | ordinary | equation =>
    rw [seen] at progress
    exact h.direct progress
  | path x y =>
    rw [seen] at progress
    rw [Holds,permits,seen,decide_eq_true_iff]
    exact I.along progress
  | step x y =>
    rw [seen] at progress
    obtain ⟨a,b,left,⟨r,edge,site⟩,right⟩ := progress
    rw [Holds,permits,seen,decide_eq_true_iff]
    exact fun m => (I.conversion right).mp
      (I.edge edge (h.instantiated site) ((I.conversion left).mp m))

theorem holds {q : Query T} (proof : Derives T q) : I.Holds q :=
  proof I.Holds h.advances

theorem rejects {q : Request T.judgments} (blocked : q ∈ I.excluded) :
    ¬ Derives T (ask q) :=
  fun proof => (I.judgment q).mp (h.holds proof) blocked

theorem no_receipt {q : Request T.judgments} (blocked : q ∈ I.excluded) :
    ¬ ∃ witnesses log, accept T (ask q) witnesses log :=
  fun found => h.rejects blocked ((accept_iff T (ask q)).mp found).2.2

end Closed

#print axioms conversion
#print axioms along
#print axioms Closed.instantiated
#print axioms Closed.advances
#print axioms Closed.rejects
#print axioms Closed.no_receipt

end Invariant
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
