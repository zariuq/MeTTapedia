module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictChecks
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequenceServices

/-!
# Paths through equations, actions and supplied subpaths

An operator can be interpreted by a term with open slots. At a
declaration its application is a beta redex. Match the body in the
formal telescope and use substitution stability to pass from the
applied body to the requested endpoints at every caller.

Each intermediate link is justified either by a rule in the receiving
language, by an equation in either direction, or by a path available
as a premise. The result is a path. Lifting it to a single step or
to an arbitrary computational context needs stronger conditions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Interleaved

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Motion (Caller Goal GivenGoals RuleTree)
open Motion.OpenSearch (search fits_tree tree sound conversion conversion_sound)


variable {m n : Nat} {B : Program} {Δ : Context m} {inputs : List (Goal B.root.judgments m)}

/-- Specialize an actual target declaration by matching its head.
Any assignment guessed for a field missing from the head is checked
by the same caller and premise checks as an enumerated assignment. -/
def candidate (B : Program) (g : Goal B.root.judgments m) (i : B.root.Index) :
    Option (Motion.Listing.RuleAt B.root m) := do
  let f ← Matching.goal (B.root.atIndex i).conclusion g 0
    (fun _ => none : Matching.Found (B.root.atIndex i).size m)
  return ⟨i,fun j => (f j).getD
    (if l : j.val < m then .var ⟨j.val,l⟩ else .const .anonymous)⟩

def fires (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m)) (k : Nat)
    (g : Goal B.root.judgments m) : Bool :=
  ((List.finRange B.root.source.sites.length).any fun i =>
    (candidate B g i).any (Motion.OpenSearch.fits B Δ k (search B Δ inputs k) g)) ||
    search B Δ inputs k g

theorem fired {k : Nat} {g : Goal B.root.judgments m}
    (seen : fires B Δ inputs k g) : RuleTree B Δ inputs g := by
  rcases Bool.or_eq_true_iff.mp seen with matching | listed
  · obtain ⟨_,_,test⟩ := List.any_eq_true.mp matching
    obtain ⟨_,_,ok⟩ := (Option.any_eq_true ..).mp test
    exact fits_tree ok (fun _ h => tree (sound h))
  · exact tree (sound listed)

def edge (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m))
    (k : Nat) (x y : Endpoint m) : Bool :=
  decide (x = y) || decide (Goal.path x y ∈ inputs) || fires B Δ inputs k (.step x y) ||
    decide (x.type = y.type) && conversion B Δ inputs k x.type x.value y.value

def connect (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m))
    (k : Nat) (x y : Endpoint m) : Bool :=
  let interior := (Motion.OpenSearch.conclusions B inputs k).flatMap fun
    | .step s t | .path s t => [s,t]
    | .equation t u v => [⟨t,u⟩,⟨t,v⟩]
    | _ => []
  Motion.OpenSearch.walk (edge B Δ inputs k) (fun _ _ => true) interior.eraseDups y k [] x

variable {Γ : Context n} {hs : List (Call B.root.judgments n)} {σ : Assignment m n}
    {x y : Endpoint m} {k : Nat}

abbrev atCall (B : Program) (Γ : Context n) (hs : List (Call B.root.judgments n))
    (σ : Assignment m n) (x : Endpoint m) : Motion.Point B.root.judgments :=
  ⟨_,Γ,hs,x.atSub σ⟩

/-- An edge supplies its own target, including the target formation.
There is no type assumption on the proposals in the interior list. -/
theorem traverse (seen : edge B Δ inputs k x y) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) (hx : AtPoint B.root (atCall B Γ hs σ x)) :
    ∃ hy, B.Reaches ⟨_,hx⟩ ⟨atCall B Γ hs σ y,hy⟩ := by
  simp only [edge,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at seen
  rcases seen with ((rfl | path) | step) | ⟨types,law⟩
  · exact ⟨hx,.refl⟩
  · obtain ⟨ok,done⟩ := prior _ path
    let q : B.Claim := ⟨⟨_,Γ,hs,(Goal.path x y).atSub σ⟩,ok⟩
    have read : observe q.val = .path (atCall B Γ hs σ x) (atCall B Γ hs σ y) := rfl
    exact ⟨((Motion.path_points read).mp ok).2,Program.Reaches.of_path read done⟩
  · exact (Motion.RulePath.step (.refl x) (fired step)).specialize formed call prior hx
  · rcases x with ⟨t,u⟩
    rcases y with ⟨s,v⟩
    change t = s at types
    subst s
    exact (Motion.RulePath.equation (.refl _) (conversion_sound law)).specialize formed call prior hx

theorem travel (seen : connect B Δ inputs k x y) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) :
    ∀ hx, ∃ hy, B.Reaches ⟨atCall B Γ hs σ x,hx⟩ ⟨atCall B Γ hs σ y,hy⟩ := by
  refine Motion.OpenSearch.walk_induction
    (P := fun s => ∀ h, ∃ h', B.Reaches ⟨atCall B Γ hs σ s,h⟩ ⟨atCall B Γ hs σ y,h'⟩)
    seen (fun _ ok => traverse ok formed call prior) ?_
  intro u v _ one rest hx
  obtain ⟨hv,go⟩ := traverse one formed call prior hx
  obtain ⟨hy,tail⟩ := rest hv
  exact ⟨hy,go.trans tail⟩

def reduce (x : Endpoint m) : Endpoint m := ⟨x.type,Motion.applySlots x.value⟩

theorem applied (B : Program) (σ : Assignment m n) (s : Term m) :
    ConversionCoherence.StepStar (rules B.root.entry) (subst σ s) (subst σ (Motion.applySlots s)) :=
  Relation.ReflTransGen.lift (p := StepCore Tower.rules.computation Tower.rules.headEq) (subst σ)
    (fun _ _ h => h.substitute _) _ _ (Motion.applySlots_steps _)

theorem at_reduction (hx : AtPoint B.root (atCall B Γ hs σ x)) :
    AtPoint B.root (atCall B Γ hs σ (reduce x)) := by
  obtain ⟨facts,context,typed⟩ := formed_iff.mp hx
  exact formed_iff.mpr ⟨facts,context,OperatorSubstitution.preserves typed (applied B σ x.value)⟩

theorem related (B : Program) (σ : Assignment m n) (s : Term m) :
    Motion.Display.Related B.root (subst σ (Motion.applySlots s)) (subst σ s) := by
  apply Motion.Display.Related.symm
  apply Motion.Display.Related.computation
  have conv {u v : Term n} (go : ConversionCoherence.StepStar (rules B.root.entry) u v) :
      Conv Tower.rules.headEq u v Tower.rules.computation := by
    induction go with
    | refl => exact .refl _
    | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)
  exact conv (applied B σ s)

theorem answer (seen : connect B Δ inputs k (reduce x) (reduce y)) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : GivenGoals B inputs Γ hs σ) (q : B.Claim)
    (read : q.val = ⟨_,Γ,hs,(Goal.step x y).atSub σ⟩) :
    Program.Reads (.any B) q := by
  obtain ⟨v,ok⟩ := q
  change v = _ at read
  subst v
  obtain ⟨hx,hy⟩ := (Motion.step_points B.root (x := atCall B Γ hs σ x)
    (y := atCall B Γ hs σ y) rfl).mp ok
  have first := at_reduction hx
  have last := at_reduction hy
  let r : B.Claim := ⟨⟨_,Γ,hs,(Goal.step (reduce x) (reduce y)).atSub σ⟩,
    (Motion.step_points B.root rfl).mpr ⟨first,last⟩⟩
  obtain ⟨_,reached⟩ := travel seen formed call prior first
  have yes : Program.Reads (.any B) r :=
    .step (x := ⟨_,first⟩) (y := ⟨_,last⟩) rfl reached
  apply Program.Reads.displayed_any _ yes
  apply Motion.Display.agrees_complete _ (fun _ => Iff.rfl) rfl
  simp only [Endpoint.atSub,reduce,List.forall_mem_cons]
  exact ⟨.same _,related B σ _,.same _,related B σ _,by simp⟩

#print axioms answer

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Interleaved
