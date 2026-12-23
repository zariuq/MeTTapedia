module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EmbeddingProofs

/-!
# A fresh context preserves the scale of a movement

An injective change of variables preserves each individual edge,
including all intermediate terms of a sequence. It sends a
zero-action path to another zero-action path.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open Motion (Endpoint AtPoint Query observe Goal Point Sequent)
open FormationSensitive (ContextFormation)
open FamilyReading.Receiving
open PathPremises (Shape)

open Program (Level SameFibre Stationary Segment Sequence)
variable {n : Nat} {P : Program} {x y : P.State} {Γ : Context n} (f : Reopening P)

theorem action (h : Admissible P) (edge : P.LocalEdge x y) :
    P.LocalEdge (f.state x) (f.state y) := by
  obtain ⟨q,seen,proof⟩ := edge
  have arrow := (P.view_step ..).mp seen
  refine ⟨f.claim q,(P.view_step ..).mpr ?_,stable h proof f⟩
  rw [claim,shape,arrow]; rfl

theorem level (yes : Level x y) : Level (f.state x) (f.state y) := by
  obtain ⟨v,last⟩ := yes
  exact ⟨subst (f.atContext x.val.context).sub v,by change f.point y.val = _; rw [last]; rfl⟩

theorem fibre (yes : SameFibre x y) : SameFibre (f.state x) (f.state y) := by
  obtain ⟨n,Γ,hs,a,b,hx,hy,types⟩ := yes
  let e := f.atContext Γ
  refine ⟨_,e.target,e.assumptions hs,a.atSub e.sub,b.atSub e.sub,?_,?_,types.substitute e.sub⟩
  · change f.point x.val = _
    rw [hx]; rfl
  · change f.point y.val = _
    rw [hy]; rfl

theorem stationary (h : Admissible P) (yes : Stationary x y) :
    Stationary (f.state x) (f.state y) := by
  obtain ⟨n,Γ,hs,a,b,hx,hy,types,ok,eq⟩ := yes
  let e := f.atContext Γ
  refine ⟨_,e.target,e.assumptions hs,a.atSub e.sub,b.atSub e.sub,?_,?_,?_,?_⟩
  · change f.point x.val = _
    rw [hx]; rfl
  · change f.point y.val = _
    rw [hy]; rfl
  · simpa only [e,Endpoint.atSub,Embedding.sub,subst_renSub] using types.scoped h.plain e.names
  · exact ⟨f.typed ok,stable h eq f⟩

theorem segment (h : Admissible P) (yes : Segment x y) :
    Segment (f.state x) (f.state y) := by
  rcases yes with steps | quiet
  · left
    induction steps with
    | one e => exact .one (f.action h e)
    | more e l _ common ih => exact .more (f.action h e) (f.level l) ih (f.fibre common)
  · exact .inr (f.stationary h quiet)

theorem permits (h : Admissible P) (x y : P.State) {active : Bool} :
    Passage active x y (f.state x) (f.state y) :=
  ⟨f.stationary h,fun _ => f.segment h⟩

/-- To move a proof in a single context one only needs the embedding
at that context. Other contexts can use the identity. -/
theorem at_context (e : Embedding P Γ) : ∃ f : Reopening P, f.atContext Γ = e := by
  classical
  let elsewhere : ∀ s : Σ n, Context n, Embedding P s.2 := fun s => .stay P s.2
  let atOne := Function.update elsewhere ⟨n,Γ⟩ e
  exact ⟨⟨fun {_} Δ => atOne ⟨_,Δ⟩⟩,Function.update_self ..⟩

variable {hs : List (Call P.root.judgments n)} {a b : Endpoint n}
    {s : AtPoint P.root ⟨n,Γ,hs,a⟩} {t : AtPoint P.root ⟨n,Γ,hs,b⟩}

/-- The endpoint descriptions are explicit so that this lemma can be
used at a newly introduced binder in an operator template. -/
theorem at_opening (h : Admissible P) (e : Embedding P Γ) {active : Bool}
    (l : AtPoint P.root ⟨_,e.target,e.assumptions hs,a.atSub e.sub⟩)
    (r : AtPoint P.root ⟨_,e.target,e.assumptions hs,b.atSub e.sub⟩) :
    Passage (P := P) active ⟨_,s⟩ ⟨_,t⟩ ⟨_,l⟩ ⟨_,r⟩ := by
  obtain ⟨f,rfl⟩ := at_context e
  exact f.permits h ⟨_,s⟩ ⟨_,t⟩

#print axioms permits
#print axioms at_opening

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening
