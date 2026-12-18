module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction

/-!
# Proof-relevant reduction at open endpoints

An occurrence contains its chosen reduction head, its derivation,
the endpoints before and after the contraction, and its two conversions.
Conversions record the particular equation, evidence and orientation
of every use. The comparison keeps this entire object.

Two observations are provided. Ordered call traces expose visits to
hypotheses and rule sites. A numbered proof graph also specifies the
assignments and sharing of subproofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction

open ContextualPresentation
open Mettapedia.GSLT.ProofRelevant (ProofRelevantGSLT ExactTranslation)
open Hosting.Premises.CallReturn (OrderedRuleSystem Walk)

variable (R : JudgmentReduction) (L : Type)

inductive Conversion : R.State → R.State → Type
  | apply (x y : R.State) (index : Fin R.equations.length) (label : L) : Conversion x y
  | same (x y : R.State) : Conversion x y
  | inverse {x y : R.State} : Conversion x y → Conversion y x
  | chain {x y z : R.State} : Conversion x y → Conversion y z → Conversion x z

structure Occurrence (x y : R.State) where
  left : R.State
  right : R.State
  before : R.Conversion L x left
  index : Fin R.steps.length
  label : L
  after : R.Conversion L right y

variable {L} (valid : R.language.Fact → L → Prop)

def proves : {x y : R.State} → R.Conversion L x y → Prop
  | _,_,.apply x y i l => valid ((R.equations.get i).claim x y) l
  | _,_,.same x y => x = y
  | _,_,.inverse p => proves p
  | _,_,.chain p q => proves p ∧ proves q

def accepted {x y : R.State} (p : R.Occurrence L x y) : Prop :=
  R.proves valid p.before ∧ valid ((R.steps.get p.index).claim p.left p.right) p.label ∧
    R.proves valid p.after

variable (holds : R.language.Fact → Prop)
  (labels : ∀ j, (∃ l, valid j l) ↔ holds j)

include labels in
theorem conversion_labels (x y : R.State) :
    (∃ p : R.Conversion L x y, R.proves valid p) ↔ R.converts holds x y := by
  constructor
  · rintro ⟨p,h⟩
    induction p with
    | apply x y index label => exact .rel x y ⟨index,(labels _).mp ⟨label,h⟩⟩
    | same x y => exact (show x = y from h) ▸ Relation.EqvGen.refl _
    | inverse p ih => exact .symm _ _ (ih h)
    | chain p q left right => exact .trans _ _ _ (left h.1) (right h.2)
  · intro eq
    induction eq with
    | rel x y hit =>
      obtain ⟨i,proof⟩ := hit
      obtain ⟨l,ok⟩ := (labels _).mpr proof
      exact ⟨.apply x y i l,ok⟩
    | refl x => exact ⟨.same x x,rfl⟩
    | symm _ _ _ ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨.inverse p,h⟩
    | trans _ _ _ _ _ first second =>
      obtain ⟨p,h⟩ := first
      obtain ⟨q,g⟩ := second
      exact ⟨.chain p q,h,g⟩

def observable (labels : ∀ j, (∃ l, valid j l) ↔ holds j) : ProofRelevantGSLT where
  theory := R.theory holds
  steps :=
    { Evidence := fun x y => {p : R.Occurrence L x y // R.accepted valid p}
      erases_iff := by
        intro x y
        constructor
        · rintro ⟨⟨p,left,step,right⟩⟩
          exact ⟨p.left,p.right,(R.conversion_labels valid holds labels _ _).mp ⟨p.before,left⟩,
            ⟨p.index,(labels _).mp ⟨p.label,step⟩⟩,
            (R.conversion_labels valid holds labels _ _).mp ⟨p.after,right⟩⟩
        · rintro ⟨a,b,left,⟨i,step⟩,right⟩
          obtain ⟨p,before⟩ := (R.conversion_labels valid holds labels _ _).mpr left
          obtain ⟨q,after⟩ := (R.conversion_labels valid holds labels _ _).mpr right
          obtain ⟨l,ok⟩ := (labels _).mpr step
          exact ⟨⟨⟨a,b,p,i,l,q⟩,before,ok,after⟩⟩ }

/-- The two methods of establishing a judgment must agree on each
individual label. This suffices at all intermediate representatives. -/
def exactObservation (check run : R.language.Fact → L → Prop)
    (left : ∀ j, (∃ l, check j l) ↔ R.sourceProof j)
    (right : ∀ j, (∃ l, run j l) ↔ R.answer j)
    (same : ∀ j l, check j l ↔ run j l) :
    ExactTranslation (R.observable check R.sourceProof left) (R.observable run R.answer right) := by
  have equally {x y} (p : R.Occurrence L x y) : R.accepted check p ↔ R.accepted run p := by
    rw [show check = run from funext fun j => funext fun l => propext (same j l)]
  let carry (x y : R.State) :
      {p : R.Occurrence L x y // R.accepted check p} ≃
      {p : R.Occurrence L x y // R.accepted run p} :=
    { toFun := fun p => ⟨p.1,(equally p.1).mp p.2⟩
      invFun := fun p => ⟨p.1,(equally p.1).mpr p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact
    { mapTerm := id
      mapEquiv := (R.conversion_iff _ _).mpr
      mapEvidence := fun {x y} e => carry x y e
      liftEvidence := fun {x y} e => ⟨y,(carry x y).symm e,⟨⟨rfl⟩⟩⟩
      evidenceEquiv := carry
      evidenceEquiv_agrees := fun _ _ _ => rfl }

abbrev Log := OrderedRuleSystem.Trace R.language.Fact Unit
  (Fin (Open.inputs R.language R.assumptions).length ⊕ R.language.rules.Site)

def recorded (j : R.language.Fact) (path : R.Log) :=
  ∃ p : (Open.derivations R.language R.assumptions).Derivation j (),
    OrderedRuleSystem.Derivation.trace _ p = path

def visited (j : R.language.Fact) (path : R.Log) :=
  Walk (Open.firings R.language R.assumptions).calls ⟨.call j,[]⟩ path ⟨.returned (),[]⟩

theorem same_trace (j : R.language.Fact) (path : R.Log) :
    R.recorded j path ↔ R.visited j path :=
  (Open.trace_iff _ _ j path).symm.trans
    (OrderedRuleSystem.walk_iff_derivation_trace _ _ _ _).symm

theorem records (j : R.language.Fact) : (∃ p, R.recorded j p) ↔ R.sourceProof j := by
  unfold recorded sourceProof
  rw [← Open.witness_iff]
  constructor
  · rintro ⟨l,p,eq⟩
    obtain ⟨q,other⟩ := (Open.trace_iff _ _ _ l).mpr ⟨p,eq⟩
    exact ⟨p,q,eq.trans other.symm⟩
  · rintro ⟨p,_,_⟩
    exact ⟨_,p,rfl⟩

theorem visits (j : R.language.Fact) : (∃ p, R.visited j p) ↔ R.answer j :=
  (exists_congr fun p => (R.same_trace j p).symm).trans
    ((R.records j).trans (R.answer_iff j).symm)

def traces :=
  R.exactObservation R.recorded R.visited R.records R.visits R.same_trace

section Graph

variable (read : Enumeration R.language)

def graph (j : R.language.Fact) (code : PresentationSearch.Code) :=
  read.check R.assumptions j code = true

def executes (j : R.language.Fact) (code : PresentationSearch.Code) :=
  ∃ cache, read.Execution R.assumptions #[] code.2 cache ∧ cache[code.1]? = some j

theorem graphs (j : R.language.Fact) :
    (∃ code, R.graph read j code) ↔ R.sourceProof j :=
  (read.certificate_iff R.assumptions j).trans (Open.witness_iff _ _ _)

theorem executions (j : R.language.Fact) :
    (∃ code, R.executes read j code) ↔ R.answer j :=
  (exists_congr fun code => (read.graph_iff R.assumptions j code).symm).trans
    ((R.graphs read j).trans (R.answer_iff j).symm)

def proofGraphs :=
  R.exactObservation (R.graph read) (R.executes read) (R.graphs read) (R.executions read)
    (read.graph_iff R.assumptions)

end Graph

#print axioms traces
#print axioms proofGraphs

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction
