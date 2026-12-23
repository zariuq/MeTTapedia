module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathImages

/-!
# When a transported path can supply a premise

A query about reachability permits a chain of local path questions.
A rule such as Finish asks for a single path between its two displayed
arguments. To use a chain there, it suffices to work in a region closed
under the operations of the receiving presentation. No restriction is
made on paths outside that region.

In particular a change of spelling of an endpoint may involve a change
of sort. Its compatibility with the operational graph is a genuine
condition, as illustrated by `closure_too_narrow`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open DependentJudgments
open Motion (observe)
open Relation (ReflTransGen)
open PathPremises (Edge)

variable {P : Program} {U : P.State → Prop}

/-- Local laws of the receiver. An individual action modulo equations
may be used at its specified endpoints. The display condition is on
the operational graph and independent of derivability of the requested
judgment. -/
structure PathDomain (P : Program) (U : P.State → Prop) : Prop where
  next : ∀ {x y}, U x → P.sourceGraph.closure.Step x y → U y
  single : ∀ {x y}, U x → P.sourceGraph.Step x y → Edge P.view P.closed x y
  display : ∀ {r q : P.Claim} {u v x y : P.State}, Shows r q →
    observe r.val = .path u.val v.val → observe q.val = .path x.val y.val → U x →
    U u ∧ (P.sourceGraph.closure.Step u v → P.sourceGraph.closure.Step x y)

namespace PathDomain

variable (h : PathDomain P U)

include h

theorem displayed {r q : P.Claim} {u v x y : P.State}
    (chain : ReflTransGen Shows r q) (first : observe r.val = .path u.val v.val)
    (last : observe q.val = .path x.val y.val) (inside : U x)
    (go : P.sourceGraph.closure.Step u v) : P.sourceGraph.closure.Step x y := by
  induction chain generalizing x y with
  | refl =>
    obtain ⟨a,b⟩ := PathPremises.Shape.path.inj (first.symm.trans last)
    rwa [Subtype.ext a,Subtype.ext b] at go
  | @tail mid _ _ next ih =>
    obtain ⟨fuel,shown⟩ := next
    obtain ⟨s,t,old⟩ := Motion.Display.shows_path shown last
    obtain ⟨formedS,formedT⟩ := (Motion.path_points old).mp mid.property
    obtain ⟨begin,pass⟩ := h.display (u := ⟨s,formedS⟩) (v := ⟨t,formedT⟩)
      ⟨fuel,shown⟩ old last inside
    exact pass (ih old begin)

theorem one_path {q : P.Claim} {x y : P.State}
    (seen : observe q.val = .path x.val y.val) (inside : U x) (done : P.closed q) :
    P.sourceGraph.closure.Step x y := by
  obtain ⟨r,u,v,chain,first,run⟩ := (closed_path_iff seen).mp done
  apply h.displayed chain first seen inside
  rcases run with steps | same
  · exact links_iff.mp (ReflTransGen.mono (fun _ _ edge => Or.inr edge) _ _ steps)
  · exact ⟨_,.refl _,same⟩

theorem operational {x y : P.State} (inside : U x) (go : P.Reaches x y) :
    P.sourceGraph.closure.Step x y := by
  induction go with
  | refl => exact ⟨_,.refl _,.refl _⟩
  | tail _ edge ih =>
    obtain ⟨q,seen,proof⟩ := edge
    exact GSLT.closure_step_trans ih (h.one_path seen (h.next inside ih) proof)

theorem literal {x y : P.State} (inside : U x)
    (steps : ReflTransGen P.sourceGraph.Step x y) :
    ReflTransGen (Edge P.view P.closed) x y := by
  induction steps with
  | refl => exact .refl
  | @tail m _ before last ih =>
    have toMiddle : P.sourceGraph.closure.Step x m :=
      ⟨m,(Meredith.multiStep_iff_reflTransGen _ _ _).mpr before,.refl _⟩
    exact ih.tail (h.single (h.next inside toMiddle) last)

theorem use_path {q : P.Claim} {x y : P.State}
    (seen : observe q.val = .path x.val y.val) (inside : U x) (go : P.Reaches x y) :
    P.closed q := by
  obtain ⟨endPoint,steps,last⟩ := h.operational inside go
  apply (P.found_iff q).mp
  have path : ReflTransGen P.sourceGraph.Step x endPoint :=
    (Meredith.multiStep_iff_reflTransGen _ _ _).mp steps
  cases path with
  | refl => exact P.path_of_equation q seen last
  | tail before step =>
    exact P.path_of_steps q seen
      (h.literal inside (before.tail (P.sourceGraph.rewrites_resp_right step last)))

end PathDomain

#print axioms PathDomain.use_path

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
