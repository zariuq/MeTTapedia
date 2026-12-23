module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StepConversions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequenceDisplays
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadRuleActions

/-!
# Nonempty open rule interpretations

An open path through declared actions has at least one action. If
there are several, every intermediate point and the end have the
initial sort. All incoming questions are kept in the original order.
The proof of specialization works for an arbitrary caller telescope.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual
open Program (Framed Sequence)

variable {m n : Nat} {B : Program} {Δ : Context m} {Γ : Context n}
    {hs : List (Call B.root.judgments n)} {σ : Assignment m n}
    {inputs : List (Goal B.root.judgments m)}

/-- Path questions can be supplied as premises. A proper action in
a rule image must have a declaration of its own. -/
def noSteps {ds : DependentJudgments.Signature} (ps : List (Goal ds m)) :=
  ∀ p ∈ ps, ∀ x y, p ≠ .step x y

theorem RuleTree.starts {x y : Endpoint m} (tree : RuleTree B Δ inputs (.step x y))
    (formed : B.root.Formed) (plain : noSteps inputs)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) :
    InstanceAt B.root (Established B) ⟨_,Γ,hs,(Goal.step x y).atSub σ⟩ := by
  generalize eq : (Goal.step x y : Goal B.root.judgments m) = g at tree ⊢
  cases tree with
  | input i => exact (plain _ (List.get_mem _ i) _ _ eq.symm).elim
  | identical | reverse | compose => cases eq
  | guard q _ stable =>
    cases eq
    exact False.elim (by have no := stable Γ hs σ call; cases no)
  | use i args ps written fields children =>
    let actual := fun j => subst σ (args j)
    rw [Goal.specialize_twice]
    refine ⟨i,n,Γ,hs,actual,rfl,
      written.instantiate (D := Established B) (formed.sites i) (call.compose fields) ?_⟩
    intro p member
    have result := (children p member).specialize formed call prior
    rw [Goal.specialize_twice] at result
    exact result

abbrev here (Γ : Context n) (hs : List (Call B.root.judgments n)) (σ : Assignment m n)
    (x : Endpoint m) : Point B.root.judgments := ⟨n,Γ,hs,x.atSub σ⟩

theorem Expansion.specialize {x y : Endpoint m} (d : Expansion B Δ inputs x y)
    (formed : B.root.Formed) (plain : noSteps inputs)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) :
    ∃ (hx : AtPoint B.root (here (B := B) Γ hs σ x))
      (hy : AtPoint B.root (here (B := B) Γ hs σ y)),
      Sequence (P := B) Framed ⟨_,hx⟩ ⟨_,hy⟩ := by
  have act {x y : Endpoint m} (step : RuleTree B Δ inputs (.step x y)) :
      ∃ (hx : AtPoint B.root (here (B := B) Γ hs σ x))
        (hy : AtPoint B.root (here (B := B) Γ hs σ y)), Framed (P := B) ⟨_,hx⟩ ⟨_,hy⟩ := by
    have used := step.starts formed plain call prior
    have ok := (opened_children B.root _ used).1
    have seen : observe (⟨_,Γ,hs,(Goal.step x y).atSub σ⟩ : Query B.root) =
        .step (here (B := B) Γ hs σ x) (here (B := B) Γ hs σ y) := rfl
    obtain ⟨l,r⟩ := (step_points B.root seen).mp ok
    exact ⟨l,r,Framed.of_declared (q := ⟨_,ok⟩) seen used⟩
  induction d with
  | one step =>
    obtain ⟨l,r,hit⟩ := act step
    exact ⟨l,r,.one hit⟩
  | @more x y z step first last _ ih =>
    obtain ⟨l,m,hit⟩ := act step
    obtain ⟨_,r,tail⟩ := ih
    refine ⟨l,r,.more hit ?_ tail ?_⟩
    · exact (Program.level_iff (P := B) (x := ⟨_,l⟩) (y := ⟨_,m⟩) rfl rfl).mpr
        (congrArg (subst σ) first)
    · exact (Program.level_iff (P := B) (x := ⟨_,l⟩) (y := ⟨_,r⟩) rfl rfl).mpr
        (congrArg (subst σ) last) |>.compatible

/-- Only steps can expand into a nonempty sequence. An equation, a
judgment or a path used as a premise retains a proof in the receiver. -/
inductive Result (B : Program) (q : B.Claim) : Prop where
  | named (used : InstanceAt B.root (Established B) q.val)
  | ordinary (kind : ∀ x y, observe q.val ≠ .step x y) (established : B.closed q)
  | longer {x y : B.State} (seen : observe q.val = .step x.val y.val)
      (run : Sequence Framed x y)

theorem Result.surround {x y : B.State} {q : B.Claim} (h : Result B q)
    (shape : observe q.val = .step x.val y.val) : Sequence Framed x y := by
  cases h with
  | named used => exact .one (Framed.of_declared shape used)
  | ordinary no => exact (no _ _ shape).elim
  | longer seen go =>
    obtain ⟨first,last⟩ := PathPremises.Shape.step.inj (shape.symm.trans seen)
    rwa [Subtype.ext first,Subtype.ext last]

theorem Result.produced {q : B.Claim} (h : Result B q) : Program.Produced B q := by
  cases h with
  | named used => exact .direct (Program.closed_by_instance used)
  | ordinary _ proof => exact .direct proof
  | longer seen go => exact .sequence seen (.inl go.localSteps)

#print axioms RuleTree.starts
#print axioms Expansion.specialize

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
