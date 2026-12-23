module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RuleSpecialization

/-!
# Open derivations in the receiving presentation

An open derivation names the declarations to use. Each use has one
substitution in the original telescope. The nodes below it establish
the target premises at that substitution. A leaf names the position of
a source premise, so equal premises can be cited separately.

A path is built from such derivations at consecutive endpoints. A
reflexive path has no root action. The theorem specializes the entire
path at once, including all its intermediate points.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open IndCompiler.Contextual
open Program (Reads)

variable {m n : Nat} {B : Program} {Δ : Context m} {Γ : Context n}
    {hs : List (Call B.root.judgments n)} {σ : Assignment m n}
    {inputs : List (Goal B.root.judgments m)}

/-- This is an open derivation in the mathematical presentation.
All the obligations on a use of a declaration are on its formal terms. -/
inductive RuleTree (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m)) :
    Goal B.root.judgments m → Prop where
  | input (i : Fin inputs.length) : RuleTree B Δ inputs (inputs.get i)
  | use (i : B.root.Index) (args : Assignment (B.root.atIndex i).size m)
      (ps : List (Goal B.root.judgments (B.root.atIndex i).size))
      (written : HasRequests (B.root.atIndex i) ps)
      (fields : FormationSensitive.CtxMor (rules B.root.entry)
        (B.root.atIndex i).telescope Δ args)
      (children : ∀ p ∈ ps, RuleTree B Δ inputs (p.atSub args)) :
      RuleTree B Δ inputs ((B.root.atIndex i).conclusion.atSub args)
  | identical (t x : Term m) (typed : Valid B.root.entry
      ((Goal.equation t x x : Goal B.root.judgments m).requirements Δ)) :
      RuleTree B Δ inputs (.equation t x x)
  | reverse {t x y : Term m} (use : RuleTree B Δ inputs (.equation t x y)) :
      RuleTree B Δ inputs (.equation t y x)
  | compose {t x y z : Term m} (l : RuleTree B Δ inputs (.equation t x y))
      (r : RuleTree B Δ inputs (.equation t y z)) : RuleTree B Δ inputs (.equation t x z)
  | guard (q : Goal B.root.judgments m) (valid : Valid B.root.entry (q.requirements Δ))
      (stable : ∀ {k} (context : Context k) (localFacts : List (Call B.root.judgments k))
        (assignment : Assignment m k),
        Caller B.root.entry B.root.judgments Δ context localFacts assignment →
        separated ⟨_,context,localFacts,q.atSub assignment⟩) :
      RuleTree B Δ inputs q

def Established (B : Program) (q : Query B.root) := ∃ ok, B.closed ⟨q,ok⟩

def GivenGoals (B : Program) (ps : List (Goal B.root.judgments m)) (Γ : Context n)
    (hs : List (Call B.root.judgments n)) (σ : Assignment m n) : Prop :=
  ∀ p ∈ ps, Established B ⟨_,Γ,hs,p.atSub σ⟩

theorem Established.equation {t x y : Term n} :
    Established B ⟨_,Γ,hs,.equation t x y⟩ ↔
      ∃ (l : AtPoint B.root ⟨_,Γ,hs,⟨t,x⟩⟩) (r : AtPoint B.root ⟨_,Γ,hs,⟨t,y⟩⟩),
        B.sourceGraph.Equiv ⟨_,l⟩ ⟨_,r⟩ := by
  constructor
  · rintro ⟨ok,done⟩
    obtain ⟨l,r⟩ := equation_points B.root (q := ⟨_,Γ,hs,.equation t x y⟩) rfl ok
    exact ⟨l,r,(B.law_iff _ rfl).mpr done⟩
  · rintro ⟨l,r,eq⟩
    obtain ⟨ok,kind⟩ := Program.equation_question (P := B) (x := ⟨_,l⟩) (y := ⟨_,r⟩) rfl rfl rfl
    exact ⟨ok,(B.law_iff _ kind).mp eq⟩

theorem RuleTree.specialize {g : Goal B.root.judgments m}
    (proof : RuleTree B Δ inputs g) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) :
    Established B ⟨_,Γ,hs,g.atSub σ⟩ := by
  induction proof with
  | input i => exact prior _ (List.get_mem _ i)
  | identical t x ok =>
    have ready := call.question ok
    obtain ⟨l,r⟩ := equation_points B.root (q := ⟨_,Γ,hs,(Goal.equation t x x).atSub σ⟩) rfl ready
    exact Established.equation.mpr ⟨l,r,.refl _⟩
  | reverse _ ih =>
    obtain ⟨l,r,law⟩ := Established.equation.mp ih
    exact Established.equation.mpr ⟨r,l,.symm _ _ law⟩
  | compose _ _ first second =>
    obtain ⟨l,_,before⟩ := Established.equation.mp first
    obtain ⟨_,r,after⟩ := Established.equation.mp second
    exact Established.equation.mpr ⟨l,r,.trans _ _ _ before after⟩
  | guard q valid stable =>
    exact ⟨call.question valid,Program.closed_of_separated (stable Γ hs σ call)⟩
  | use i args ps written fields _ ih =>
    let actual := fun j => subst σ (args j)
    have ready := written.instantiate (D := Established B)
      (formed.sites i) (call.compose fields)
      (fun p member => by
        have result := ih p member
        rw [Goal.specialize_twice] at result
        exact result)
    rw [Goal.specialize_twice]
    have used : InstanceAt B.root (Established B)
        ⟨_,Γ,hs,(B.root.atIndex i).conclusion.atSub actual⟩ :=
      ⟨i,n,Γ,hs,actual,rfl,ready⟩
    exact ⟨(opened_children B.root _ used).1,Program.closed_by_instance used⟩

/-- A chain may contain changes of type. At each joint the actual
endpoint, including its type, occurs on both sides. -/
inductive RulePath (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m)) :
    Endpoint m → Endpoint m → Prop where
  | refl (x : Endpoint m) : RulePath B Δ inputs x x
  | step {x y z : Endpoint m}
      (earlier : RulePath B Δ inputs x y)
      (edge : RuleTree B Δ inputs (.step y z)) : RulePath B Δ inputs x z
  | equation {x : Endpoint m} {ty y z : Term m}
      (earlier : RulePath B Δ inputs x ⟨ty,y⟩)
      (law : RuleTree B Δ inputs (.equation ty y z)) : RulePath B Δ inputs x ⟨ty,z⟩

theorem RulePath.specialize {x y : Endpoint m}
    (route : RulePath B Δ inputs x y) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ)
    (source : AtPoint B.root ⟨n,Γ,hs,x.atSub σ⟩) :
    ∃ target, B.Reaches ⟨⟨_,Γ,hs,x.atSub σ⟩,source⟩ ⟨⟨_,Γ,hs,y.atSub σ⟩,target⟩ := by
  induction route with
  | refl => exact ⟨source,.refl⟩
  | @step y z _ edge ih =>
    obtain ⟨ok,done⟩ := edge.specialize formed call prior
    obtain ⟨middle,path⟩ := ih
    let q : B.Claim := ⟨⟨_,Γ,hs,(Goal.step y z).atSub σ⟩,ok⟩
    have seen : observe q.val = .step ⟨_,Γ,hs,y.atSub σ⟩ ⟨_,Γ,hs,z.atSub σ⟩ := rfl
    have last := ((step_points B.root seen).mp ok).2
    exact ⟨last,path.trans (Program.Reaches.of_step (q := q)
      (x := ⟨_,middle⟩) (y := ⟨_,last⟩) seen done)⟩
  | @equation ty y z _ law ih =>
    obtain ⟨ok,done⟩ := law.specialize formed call prior
    obtain ⟨middle,path⟩ := ih
    let q : B.Claim := ⟨⟨_,Γ,hs,(Goal.equation ty y z).atSub σ⟩,ok⟩
    have seen : observe q.val = .equation
        ⟨_,Γ,hs,(Endpoint.mk ty y).atSub σ⟩ ⟨_,Γ,hs,(Endpoint.mk ty z).atSub σ⟩ := rfl
    have last := (equation_points B.root seen ok).2
    exact ⟨last,path.trans (Program.Reaches.of_conversion
      ((B.law_iff (x := ⟨_,middle⟩) (y := ⟨_,last⟩) q seen).mpr done))⟩

theorem RulePath.reads {x y : Endpoint m}
    (route : RulePath B Δ inputs x y) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ)
    (ok : Typed B.root ⟨n,Γ,hs,.step (x.atSub σ) (y.atSub σ)⟩) :
    Reads (.any B) ⟨⟨_,Γ,hs,.step (x.atSub σ) (y.atSub σ)⟩,ok⟩ := by
  have source := ((step_points B.root (q := ⟨n,Γ,hs,.step (x.atSub σ) (y.atSub σ)⟩) rfl).mp ok).1
  obtain ⟨target,go⟩ := route.specialize formed call prior source
  exact .step (x := ⟨_,source⟩) (y := ⟨_,target⟩) rfl go

#print axioms RuleTree.specialize
#print axioms RulePath.reads

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
