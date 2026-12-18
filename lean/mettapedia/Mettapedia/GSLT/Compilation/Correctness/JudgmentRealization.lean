module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentInterpretation
public import Mettapedia.GSLT.Core.InferenceAssumptions

/-!
# Reduction commutes with filtered realization

One construction gathers all local inference rules and hypotheses,
derives judgments there, then selects the declared equation and
reduction heads. The other compiles at each stage, observes the calls
and takes the operational colimit. They give the same equations and
the same single steps on the common carrier of terms.

A judgment can begin in a smaller vocabulary, use assumptions from
another branch and be recognized as a move only after a further
interpretation. The stage in its finite witness can be later than all
these observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open ContextualPresentation
open IndexedOperational.OperationalColimits (inject inject_along Equation Equivalent StageStep
  Reduction reduction_iff_has_stage_reduction)

variable (X : IndDiagram JudgmentReduction)

abbrev inference := X.F ⋙ forgetReduction ⋙ ContextualPresentation.source
abbrev computation := X.F ⋙ compiled
abbrev State := IndexedOperational.OperationalColimits.Term (computation X)

def hypotheses (i : X.I) (x : ((inference X).obj i).Judgment) : Prop :=
  x ∈ Open.inputs (X.F.obj i).language (X.F.obj i).assumptions

theorem carries {i j : X.I} (u : i ⟶ j) (x : ((inference X).obj i).Judgment)
    (given : hypotheses X i x) :
    ((inference X).obj j).Derives (hypotheses X j) (((inference X).map u).map x) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp given
  exact (X.F.map u).assumptions _ hp

/-- Derive the indicated judgment after collecting the entire diagram
of source inferences and all the hypotheses it makes available. -/
def fact (i : X.I) (j : (X.F.obj i).language.Fact) : Prop :=
  (InferenceTheory.ambient (inference X)).Derives
    (InferenceTheory.assumptions (inference X) (hypotheses X))
    (InferenceTheory.inject (inference X) i (j,()))

theorem fact_iff (i : X.I) (j : (X.F.obj i).language.Fact) :
    fact X i j ↔ ∃ (k : X.I) (u : i ⟶ k),
      (X.F.obj k).sourceProof ((X.F.map u).hom.judgment j) :=
  InferenceTheory.finite_stage (inference X) (hypotheses X) (carries X) (i := i) (j,())

theorem introduced {i : X.I} {j : (X.F.obj i).language.Fact} (p : (X.F.obj i).sourceProof j) :
    fact X i j := by
  refine (fact_iff X i j).mpr ⟨i,𝟙 _,?_⟩
  rw [X.F.map_id]
  exact (Interpretation.judgment_ident j).symm ▸ p

/-- Pick a role in a signature where both endpoints can be named,
while allowing its proof to use the whole realized language. -/
def selected (roles : ∀ R : JudgmentReduction, List R.Query) (x y : State X) : Prop :=
  ∃ (i : X.I) (a b : (X.F.obj i).State),
    inject (computation X) i a = x ∧ inject (computation X) i b = y ∧
      (X.F.obj i).selected (fact X i) (roles (X.F.obj i)) a b

/-- A selected proof that combines stages can be witnessed locally after
further transport if the chosen query heads survive every interpretation. -/
theorem localize (roles : ∀ R : JudgmentReduction, List R.Query)
    (carry : ∀ {R S : JudgmentReduction} (f : R ⟶ S),
      respects f.hom f.context f.sort (roles R) (roles S))
    (x y : State X) :
    selected X roles x y ↔ ∃ (i : X.I) (a b : (X.F.obj i).State),
      inject (computation X) i a = x ∧ inject (computation X) i b = y ∧
        (X.F.obj i).selected (X.F.obj i).sourceProof (roles (X.F.obj i)) a b := by
  constructor
  · rintro ⟨i,a,b,rfl,rfl,n,h⟩
    obtain ⟨k,u,proof⟩ := (fact_iff X _ _).mp h
    let f := X.F.map u
    obtain ⟨q,member,eq⟩ := carry f _ (List.get_mem _ n)
    obtain ⟨m,rfl⟩ := List.mem_iff_get.mp member
    refine ⟨k,f.value a,f.value b,(inject_along (computation X) u a).symm,
      (inject_along (computation X) u b).symm,m,?_⟩
    exact (eq a b) ▸ proof
  · rintro ⟨i,a,b,p,q,n,h⟩
    exact ⟨i,a,b,p,q,n,introduced X h⟩

abbrev converted := Relation.EqvGen (selected X equations)

def move (x y : State X) : Prop :=
  ∃ a b, converted X x a ∧ selected X steps a b ∧ converted X b y

theorem local_conversion (i : X.I) {x y : (X.F.obj i).State}
    (h : (X.F.obj i).source.Equiv x y) :
    converted X (inject (computation X) i x) (inject (computation X) i y) := by
  change (X.F.obj i).converts (X.F.obj i).sourceProof x y at h
  induction h with
  | rel x y p =>
    obtain ⟨n,proof⟩ := p
    exact .rel _ _ ⟨i,x,y,rfl,rfl,n,introduced X proof⟩
  | refl _ => exact .refl _
  | symm _ _ _ a => exact .symm _ _ a
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

/-- The equation closure generated from proofs in the ambient inference
theory is exactly the equation relation of the compiled colimit. -/
theorem conversion_iff (x y : State X) :
    converted X x y ↔ Equivalent (computation X) x y := by
  constructor
  · intro h
    induction h with
    | rel x y p =>
      obtain ⟨i,a,b,rfl,rfl,localProof⟩ :=
        (localize X equations (fun f => f.laws) x y).mp p
      exact .rel _ _ (.stage i (((X.F.obj i).conversion_iff a b).mpr (.rel a b localProof)))
    | refl _ => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b
  · intro h
    induction h with
    | rel x y p =>
      cases p with
      | stage i eq => exact local_conversion X i (((X.F.obj i).conversion_iff _ _).mp eq)
    | refl _ => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

/-- The central judgment can involve an arbitrarily large proof, but
at the reduction observation it contributes exactly one move. -/
theorem move_iff (x y : State X) :
    move X x y ↔ (IndexedOperational.OperationalColimits.theory (computation X)).Step x y := by
  constructor
  · rintro ⟨u,v,before,selectedStep,after⟩
    obtain ⟨i,a,b,rfl,rfl,localProof⟩ :=
      (localize X steps (fun f => f.transitions) u v).mp selectedStep
    exact ⟨_,_,(conversion_iff X _ _).mp before,
      .stage i (((X.F.obj i).step_iff a b).mpr ⟨a,b,.refl _,localProof,.refl _⟩),
      (conversion_iff X _ _).mp after⟩
  · intro step
    obtain ⟨i,a,b,rfl,rfl,proof⟩ :=
      (reduction_iff_has_stage_reduction (computation X)).mp step
    obtain ⟨u,v,before,⟨n,fire⟩,after⟩ := ((X.F.obj i).step_iff a b).mp proof
    exact ⟨_,_,local_conversion X i before,⟨i,u,v,rfl,rfl,n,introduced X fire⟩,
      local_conversion X i after⟩

#print axioms fact_iff
#print axioms conversion_iff
#print axioms move_iff

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization
