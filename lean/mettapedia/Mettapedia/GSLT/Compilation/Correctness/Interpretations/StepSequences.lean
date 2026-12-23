module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathImages

/-!
# Nonempty images of operational steps

A position can transmit a sequence with typed intermediate states.
A projected judgment, by contrast, may specifically need a single
action. Distinguish such projections by their two result sorts.

All joins before the last step use the original displayed sort. If the
sequence contains several steps, its two outer sorts must be convertible.
A single step may change sort freely.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open Motion (observe Query Endpoint)
open PathPremises (Edge)
open Relation (ReflTransGen)

variable {P : Program} {s t x y z : P.State}

def SameFibre (x y : P.State) : Prop :=
  ∃ (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n)) (a b : Endpoint n),
    x.val = ⟨n,Γ,hs,a⟩ ∧ y.val = ⟨n,Γ,hs,b⟩ ∧
    Conv Tower.rules.headEq a.type b.type Tower.rules.computation

theorem sameFibre_iff {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {a b : Endpoint n} (left : x.val = ⟨n,Γ,hs,a⟩) (right : y.val = ⟨n,Γ,hs,b⟩) :
    SameFibre x y ↔ Conv Tower.rules.headEq a.type b.type Tower.rules.computation := by
  constructor
  · rintro ⟨m,Δ,ks,u,v,one,two,eq⟩
    cases left.symm.trans one
    cases right.symm.trans two
    exact eq
  · exact fun eq => ⟨_,_,_,_,_,left,right,eq⟩

theorem Level.compatible (same : Level x y) : SameFibre x y := by
  obtain ⟨w,seen⟩ := same
  exact ⟨_,_,_,x.val.endpoint,⟨_,w⟩,rfl,seen,.refl _⟩

theorem SameFibre.trans (first : SameFibre x y) (last : SameFibre y z) : SameFibre x z := by
  obtain ⟨n,Γ,hs,a,b,l,m,h⟩ := first
  obtain ⟨k,Δ,ks,c,d,m',r,g⟩ := last
  cases m.symm.trans m'
  exact ⟨_,_,_,_,_,l,r,.trans _ _ _ h g⟩

abbrev LocalEdge (P : Program) := Edge P.view P.closed

/-- An application at a declaration or at a position can be used
between any two convertible representatives. -/
def Framed (x y : P.State) : Prop :=
  ∀ ⦃s t⦄, P.sourceGraph.Equiv s x → P.sourceGraph.Equiv y t → P.LocalEdge s t

inductive Sequence (R : P.State → P.State → Prop) : P.State → P.State → Prop
  | one {x y : P.State} (step : R x y) : Sequence R x y
  | more {x y z : P.State} (first : R x y) (sort : Level x y)
      (rest : Sequence R y z) (compatible : SameFibre x z) : Sequence R x z

namespace Sequence

variable {R : P.State → P.State → Prop}

theorem single (diff : ¬ SameFibre x y) (travel : Sequence R x y) : R x y := by
  cases travel with
  | one e => exact e
  | more _ _ _ same => exact (diff same).elim

theorem steps (go : Sequence P.LocalEdge x y) : ReflTransGen P.LocalEdge x y := by
  induction go with
  | one h => exact .single h
  | more e _ _ _ ih => exact .head e ih

theorem surround (go : Sequence Framed x y) (left : P.sourceGraph.Equiv s x)
    (right : P.sourceGraph.Equiv y t) : Sequence P.LocalEdge s t := by
  induction go generalizing s with
  | one h => exact .one (h left right)
  | more first sort _ compatible ih =>
    have before := Level.of_conversion left
    exact .more (first left (.refl _)) (before.trans sort) (ih (.refl _) right)
      (before.compatible.trans (compatible.trans (Level.of_conversion right).compatible))

theorem localSteps (go : Sequence Framed x y) : Sequence P.LocalEdge x y :=
  go.surround (.refl _) (.refl _)

end Sequence

theorem step_written (go : P.LocalEdge x y) :
    ∃ (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n)) (a b : Endpoint n),
      x.val = ⟨n,Γ,hs,a⟩ ∧ y.val = ⟨n,Γ,hs,b⟩ := by
  obtain ⟨⟨⟨n,Γ,hs,g⟩,ok⟩,seen,_⟩ := go
  have shape := (P.view_step ..).mp seen
  cases g <;> try contradiction
  obtain ⟨l,r⟩ := PathPremises.Shape.step.inj shape
  exact ⟨_,_,_,_,_,l.symm,r.symm⟩

theorem edge_closed {q : P.Claim} (seen : observe q.val = .step x.val y.val)
    (go : P.LocalEdge x y) : P.closed q := by
  obtain ⟨e,step,proof⟩ := go
  have same : e = q := Subtype.ext (step_question_unique ((P.view_step ..).mp step) seen)
  exact same ▸ proof

theorem aligned_step (go : P.sourceGraph.Step x y) :
    ∃ q : P.Claim, observe q.val = .step x.val y.val := by
  obtain ⟨⟨n,Γ,hs,a⟩,ox⟩ := x
  obtain ⟨⟨m,Δ,ks,b⟩,oy⟩ := y
  obtain ⟨d,c,members⟩ := P.same_context go
  change n = m at d
  subst m
  have ctx : Γ = Δ := eq_of_heq c
  have facts : hs = ks := eq_of_heq members
  subst Δ; subst ks
  have ok : Motion.Typed P.root ⟨n,Γ,hs,.step a b⟩ :=
    (Motion.step_points P.root rfl).mpr ⟨ox,oy⟩
  exact ⟨⟨_,ok⟩,rfl⟩

/-- A closed equation at exactly the endpoints of a conversion. -/
theorem direct_law (eq : P.sourceGraph.Equiv x y) :
    ∃ q : P.Claim, observe q.val = .equation x.val y.val ∧ P.closed q := by
  obtain ⟨z,right⟩ := Level.of_conversion eq
  obtain ⟨ok,seen⟩ := equation_question (x := x) (y := y) (a := x.val.endpoint)
    (b := ⟨x.val.endpoint.type,z⟩) rfl right rfl
  exact ⟨⟨_,ok⟩,seen,(P.law_iff _ seen).mp eq⟩

#print axioms Sequence.single
#print axioms Sequence.surround

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
