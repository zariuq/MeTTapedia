module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StepSequences
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RuleTrees

/-!
# Using an action between convertible representatives

A declared action can take conversions on both sides. A lifted action
uses those conversions at the whole term and cites the computation of
the part once. Thus a change of representatives does not introduce
extra proper actions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open DependentJudgments
open Motion (observe InstanceAt Established)
open Relation (EqvGen)

variable {P : Program} {s t x y X Y : P.State}

private theorem conversions (same : P.sourceGraph.Equiv x y) :
    EqvGen (PathConversion.equation observe (Established P)) x.val y.val := by
  obtain ⟨q,seen,proof⟩ := direct_law same
  exact .rel _ _ ⟨q.val,seen,q.property,proof⟩

theorem Framed.of_declared {q : P.Claim} (seen : observe q.val = .step x.val y.val)
    (used : InstanceAt P.root (Established P) q.val) : Framed x y := by
  intro s t left right
  have act : P.LocalEdge x y :=
    ⟨q,(P.view_step ..).mpr seen,closed_by_instance used⟩
  obtain ⟨outer,shape⟩ := aligned_step (P := P) (x := s) (y := t) ⟨x,y,left,act,right⟩
  refine ⟨outer,(P.view_step ..).mpr shape,closed_by_rule ?_⟩
  change Motion.Advance P.root (Established P) outer.val
  rw [Motion.Advance,shape]
  exact ⟨_,_,conversions left,⟨q.val,Motion.observed_step.mpr seen,used⟩,conversions right⟩

theorem Framed.of_child {q inner : P.Claim} {k : Key}
    (seen : observe q.val = .step x.val y.val)
    (part : P.child k q.val = some inner.val)
    (used : P.closed inner) : Framed x y := by
  intro s t left right
  have center : P.closed q := by
    refine closed_by_use (use := .inl (k,q,[],inner,[])) ?_ ?_
    · simp [grants,allows,permits,part]
    · intro v mem
      obtain rfl := List.mem_singleton.mp mem
      exact used
  have act : P.LocalEdge x y := ⟨q,(P.view_step ..).mpr seen,center⟩
  obtain ⟨outer,shape⟩ := aligned_step (P := P) (x := s) (y := t) ⟨x,y,left,act,right⟩
  obtain ⟨before,lhs,pre⟩ := direct_law left
  obtain ⟨after,rhs,post⟩ := direct_law right
  refine ⟨outer,(P.view_step ..).mpr shape,closed_by_use
    (use := .inl (k,q,[before],inner,[after])) ?_ ?_⟩
  · simp [grants,allows,permits,part,PathConversion.aligned,PathPremises.step,
      PathPremises.follows,PathConversion.directed,shape,seen,lhs,rhs]
  · intro p hit
    simp only [premises,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact pre
    · exact used
    · exact post

theorem Parts.framed {j : Nat} (h : Parts j X x Y y) (go : P.LocalEdge x y) : Framed X Y := by
  obtain ⟨q,r,whole,part,inside⟩ := h
  obtain ⟨p,seen,proof⟩ := go
  have same := step_question_unique ((P.view_step ..).mp seen) part
  have ready := (Motion.step_points P.root whole).mpr ⟨X.property,Y.property⟩
  exact Framed.of_child (q := ⟨q,ready⟩) whole (by rw [same]; exact inside) proof

/-- Only the result-sort compatibility of the outer pair is needed
in addition to the ordinary ability to fill the slot. -/
theorem Sequence.in_position {j : Nat} (change : P.Replaces j)
    (agree : ∀ {X x Y y : P.State}, Parts j X x Y y → SameFibre X Y)
    (part : Parts j X x Y y) (go : Sequence P.LocalEdge x y) :
    Sequence Framed X Y := by
  induction go generalizing X with
  | one edge => exact .one (part.framed edge)
  | more first level _ _ ih =>
    obtain ⟨Z,h,fit⟩ := change _ _ part.start _ level
    exact .more (fit.framed first) h (ih (fit.between part)) (agree part)

#print axioms Framed.of_declared
#print axioms Framed.of_child
#print axioms Sequence.in_position

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
