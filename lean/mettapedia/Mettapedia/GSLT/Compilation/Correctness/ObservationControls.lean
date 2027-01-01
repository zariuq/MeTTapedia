module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mettapedia.GSLT.Compilation.Correctness.IndWeights
public import Mettapedia.GSLT.Compilation.Correctness.ScopedDiagrams

/-!
# Controls for observations of scoped programs

The examples use the actual scoped compiler on the rules for B to C,
a duplicate occurrence, and a conditional premise using A = B. They
separate path closure from a single move, lifting of successors from
lifting of predecessors, and endpoint support from event weights.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ObservationControls

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open DerivedContexts (OneHoleContext)
open IndexedOperational
open InevitableObservation (Inevitable maximal_runs_iff)
open ScopedPremiseCorrespondence.Controls (atom)
open CallConversion.Examples (first)
open StagePredicates.Examples (stepOnly copies atTerm)
open IndExecution (Language)
open ScopedObservations (steps outgoing_iff pull)
open ScopedHistories (Fired Source fired_iff executed compiledCost)
open ScopedWeights (Occurrence Decoration)

abbrev single : Language := ⟨stepOnly, fun _ => true⟩
abbrev b := atom "B"
abbrev c := atom "C"

lemma bc : b ≠ c := by decide +kernel

theorem edge : (steps single).Step b c := by
  apply (outgoing_iff single b c).mpr
  exact ⟨b, c, single.stage.source.equations.iseqv.refl _,
    ⟨.rule 0 [] [], .rule (rule := first) (final := []) (by decide +kernel)
      (by decide +kernel) (.nil _) (by decide +kernel)⟩,
    single.stage.source.equations.iseqv.refl _⟩

lemma literal {x y : Pattern} (e : single.stage.source.Equiv x y) : x = y :=
  (StagePredicates.local_invariant copies (fun _ z => z = y) (atTerm y) 0 e).mpr rfl

theorem ends_at_c {x y : Pattern} (h : (steps single).Step x y) : y = c := by
  obtain ⟨a, z, _, ⟨w, step⟩, post⟩ := (outgoing_iff single x y).mp h
  have eq := literal post
  change StepValid _ _ a w z .presentation at step
  cases step with
  | @rule _ _ i r initial final ps atSite hit _ out =>
    change [first][i]? = some r at atSite
    cases i with
    | succ i => simp at atSite
    | zero =>
      obtain rfl := Option.some.inj atSite
      have ez : c = z := Option.some.inj out
      exact eq.symm.trans ez.symm

theorem deadlock : (steps single).IsNormalForm c := by
  rintro ⟨z, h⟩
  obtain ⟨a, _, before, ⟨w, step⟩, _⟩ := (outgoing_iff single c z).mp h
  obtain rfl := literal before
  change StepValid _ _ c w _ .presentation at step
  cases step with
  | @rule _ _ i r _ _ _ atSite hit _ _ =>
    change [first][i]? = some r at atSite
    cases i with
    | succ i => simp at atSite
    | zero =>
      obtain rfl := Option.some.inj atSite
      have none : Inputs.schematic.matchLeft first c = [] := by decide +kernel
      rw [none] at hit
      cases hit

/-- Only one state is stuck in the primitive graph. Both can always
stutter once finite paths are treated as the edges. -/
theorem closure_hides_deadlock :
    ¬ (steps single).Bisimilar b c ∧ single.runs.Bisimilar b c := by
  constructor
  · rintro ⟨R, ⟨forth, _⟩, related⟩
    obtain ⟨z, h, _⟩ := forth related edge
    exact deadlock ⟨z, h⟩
  · refine ⟨fun _ _ => True, ⟨?_, ?_⟩, trivial⟩
    · exact fun {_ y} _ {_} _ => ⟨y, Relation.ReflTransGen.refl, trivial⟩
    · exact fun {x _} _ {_} _ => ⟨x, Relation.ReflTransGen.refl, trivial⟩

def finished : EquationPredicate (steps single) :=
  pull single ⟨fun x => x = c, fun {_ _} e => by rw [literal e]⟩

theorem may_and_must :
    (semanticReach (steps single) finished).val b ∧ (mustReach finished).val b ∧
      ¬ Inevitable single.runs.Step (fun z => z = c) b := by
  refine ⟨⟨c, .step edge (.refl _), rfl⟩,
    .progress ⟨c, edge⟩ (fun _ h => .hit (ends_at_c h)), ?_⟩
  intro h
  exact ((maximal_runs_iff _).mp h).1
    ⟨fun _ => b, rfl, fun _ => ⟨bc, Relation.ReflTransGen.refl⟩⟩

def terminal := equalityGSLT Unit (fun _ _ => False)

def terminalMap : CoveredTranslation terminal (steps single) where
  mapTerm _ := c
  mapEquiv _ := (steps single).equations.iseqv.refl _
  cover :=
    { mapStep := fun h => False.elim h
      liftStep := fun h => False.elim (deadlock ⟨_, h⟩) }

/-- A singleton terminal subsystem covers outgoing behavior exactly,
while its image in the full language has a predecessor. -/
theorem outgoing_without_incoming :
    ¬ LiftsPredecessors terminalMap.toOperational := by
  intro h
  obtain ⟨_, step, _⟩ := h () b edge
  exact False.elim step

def bind : OneHoleContext := .lambda (some "x") .hole

theorem alias_under_binder :
    let A : Language := ⟨FilteredExecution.Examples.late, fun _ => false⟩
    (steps A).Equiv (bind.fill (atom "A")) (bind.fill (atom "B")) ∧
      ¬ EquationInvariant (steps A) (fun x => x = bind.fill (atom "A")) := by
  intro A
  have same := (ScopedObservations.context A bind).map_equiv
    ((A.converts _ _).mpr FilteredExecution.Examples.alias_equivalent)
  refine ⟨same, fun h => ?_⟩
  have e : bind.fill (atom "B") = bind.fill (atom "A") := (h same).mp rfl
  exact (by decide +kernel : bind.fill (atom "B") ≠ bind.fill (atom "A")) e

abbrev duplicate : Language :=
  ⟨⟨LanguageDef.Source.ofRows "Repeated" [] [] [] [first, first], Engine.RelationEnv.empty, .presentation⟩,
    fun _ => false⟩

def occurrence : ScopedHistories.Instance := ⟨b, c, [], []⟩

theorem fired (i : Nat) (site : [first, first][i]? = some first) :
    Fired duplicate i b c occurrence :=
  (fired_iff _ _ _ _ _).mpr ⟨duplicate.stage.source.equations.iseqv.refl _,
    .rule (rule := first) (final := []) site (by decide +kernel) (.nil _) (by decide +kernel),
    duplicate.stage.source.equations.iseqv.refl _⟩

def charge (i : Nat) (_ : ScopedHistories.Instance) := i + 1

/-- Costs cannot be reconstructed from the endpoint trace. -/
theorem parallel_costs :
    ¬ (compiledCost duplicate charge).FactorsThroughEndpoints :=
  (compiledCost duplicate charge).not_factorsThroughEndpoints_of_parallel_costs
    (firstSite := (0 : Nat)) (secondSite := (1 : Nat)) (source := b) (target := c)
    ⟨occurrence, fired 0 rfl⟩ ⟨occurrence, fired 1 rfl⟩ (by decide +kernel)

def weighted : Decoration duplicate Unit Unit Nat where
  atom _ := saturatePredicate duplicate.stage.source (fun x => x = c)
  label _ _ := ()
  weight := charge

def one : weighted.computed.span.Edge := ⟨⟨b, c, 0, occurrence⟩, fired 0 rfl⟩
def two : weighted.computed.span.Edge := ⟨⟨b, c, 1, occurrence⟩, fired 1 rfl⟩

lemma distinct : one ≠ two := by
  intro h
  have e : (0 : Nat) = 1 := congrArg (fun z : weighted.computed.span.Edge => z.val.site) h
  cases e

/-- Two distinct parallel occurrences jointly meet a threshold that no
single occurrence meets. A set of endpoint pairs loses this observation. -/
theorem aggregate :
    weighted.computed.Reaches WeightedAdequacy.atLeastTest () b (fun x => x = c) 3 ∧
      ∀ e : weighted.computed.span.Edge, weighted.computed.weight e < 3 := by
  classical
  constructor
  · refine ⟨{one, two}, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with h | h
      · subst e
        exact ⟨rfl, rfl, rfl⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact ⟨rfl, rfl, rfl⟩
    · rw [Finset.sum_insert (by simpa using distinct), Finset.sum_singleton]
      exact WeightedAdequacy.naturalLE_refl 3
  · intro e
    have firedAt : Fired duplicate e.val.site e.val.start e.val.finish e.val.event := e.property
    have valid := ((fired_iff _ _ _ _ _).mp firedAt).2.1
    change StepValid _ _ _ (.rule e.val.site _ _) _ .presentation at valid
    cases valid with
    | rule atSite _ _ _ =>
      have bound : e.val.site < 2 := (List.getElem?_eq_some_iff.mp atSite).choose
      exact Nat.succ_lt_succ bound

namespace Change

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open FilteredExecution.Examples (early_no_step late_step growing)
open IndexedOperational.OperationalColimits
open ScopedMaps.Forward (atStage system program data)

theorem carries {i j : ℕ} (u : i ⟶ j) {x y : Pattern}
    (h : (growing.stage i).source.Step x y) :
    (growing.stage j).source.Step ((growing.arrow u).mapTerm x) ((growing.arrow u).mapTerm y) := by
  cases i with
  | zero => exact (early_no_step h).elim
  | succ i =>
    cases j with
    | zero => exact (Nat.not_succ_le_zero _ (leOfHom u)).elim
    | succ j => exact h

abbrev X := ScopedMaps.Forward.ofDiagram growing (fun _ _ => true) carries

abbrev ask := atom "Ask"
abbrev doneTerm := atom "Done"

theorem appears :
    Reduction (system X) (atStage X 0 ask) (atStage X 0 doneTerm) := by
  let f : (0 : X.I) ⟶ 1 := homOfLE (Nat.zero_le _)
  have s : (program.obj (X.F.obj 1)).theory.Step ask doneTerm :=
    (outgoing_iff _ _ _).mpr late_step
  exact (reduction_from_stage_iff (system X) (site := 0) ask _).mpr
    ⟨1,f,doneTerm,s,(inject_along (system X) f doneTerm).symm⟩

/-- The arrow out of the empty stage fails even the equation-class
cover test. The identity of the entire growing language still lifts.
Coverage of every arrow would lose this example. -/
theorem later_rules :
    ¬ (inclusion (system X) 0).CoversClasses ∧ ScopedMaps.Forward.Lifts (𝟙 X.value) := by
  constructor
  · intro lift
    obtain ⟨_,h,_⟩ := lift ask _ appears
    exact early_no_step ((outgoing_iff (data (X.F.obj 0)) _ _).mp h)
  · apply (ScopedMaps.Forward.lifts_iff _).mpr
    intro x y h
    obtain ⟨z,s,rfl⟩ := (iso_cover program (Iso.refl X.value)).liftStep (sourceTerm := x) h
    exact ⟨z,s,(theory (system X)).equations.iseqv.refl _⟩

/-- The initial spelling test already fails before considering
the newly admitted contraction. -/
theorem no_spelling :
    ¬ ∃! P : EquationPredicate (theory (system X)),
      ∀ i x, P.val (atStage X i x) ↔ x = atom "A" := by
  intro h
  have compatible := (ScopedMaps.Forward.descends_iff X (fun _ x => x = atom "A")).mp h
  have same := StagePredicates.local_invariant _ _ compatible 1 FilteredExecution.Examples.alias_equivalent
  exact (by decide +kernel : atom "B" ≠ atom "A") (same.mp rfl)

/-- A branching presentation can skip the initial object entirely. -/
theorem diagonal : Monotone (fun u : ℕ × ℕ => u.1 + u.2 + 1) :=
  fun _ _ h => Nat.succ_le_succ (Nat.add_le_add h.1 h.2)

local instance : SmallCategory (ℕ × ℕ) := Preorder.smallCategory _

theorem branching :
    let p : (ℕ × ℕ) ⥤ ℕ := diagonal.functor
    let Y := X.reindex p
    Reduction (system Y) (atStage Y (1,0) ask) (atStage Y (0,1) doneTerm) := by
  let _ : diagonal.functor.Final :=
    diagonal.final_functor_iff.mpr (fun k => ⟨(k,0), Nat.le_succ k⟩)
  apply (ScopedMaps.Forward.reindex_iff X diagonal.functor (1,0) (0,1) ask doneTerm).mpr
  exact (inclusion (system X) 2).mapStep ((outgoing_iff (data (X.F.obj 2)) _ _).mpr late_step)

open WeightedAdequacy (supportTest Formula)

def counting (i : X.I) : Decoration (data (X.F.obj i)) Empty Unit ℕ where
  atom := Empty.elim
  label _ _ := ()
  weight := charge

def enabled : Formula Empty Unit Unit := .test () () .top

theorem counted (i : X.I) (x : Pattern) :
    (counting i).computed.sat supportTest enabled x ↔
      (program.obj (X.F.obj i)).theory.IsRedex x := by
  apply ((counting i).support_iff (fun n _ _ _ _ => Nat.succ_ne_zero n) () x
    ((counting i).computed.sat supportTest .top)).trans
  constructor
  · rintro ⟨y,⟨k,w,h,_⟩,_⟩
    exact ⟨y,ScopedHistories.fired_step _ h⟩
  · rintro ⟨y,h⟩
    obtain ⟨⟨k,e⟩⟩ := (ScopedMaps.Forward.event_iff _ _ _).mp h
    exact ⟨y,⟨k,e.val,e.property,rfl⟩,trivial⟩

/-- An authored alias first enables a nonzero weight. Reading this
test through representatives fails on the whole chain. After skipping
the initial stage the *same* local observation does descend. -/
theorem counted_growth :
    let Y := X.reindex diagonal.functor
    (¬ ∃! P : EquationPredicate (theory (system X)), ∀ i x,
      P.val (atStage X i x) ↔ (counting i).computed.sat supportTest enabled x) ∧
    (∃! P : EquationPredicate (theory (system Y)), ∀ i x,
      P.val (atStage Y i x) ↔ (counting (diagonal.functor.obj i)).computed.sat supportTest enabled x) := by
  intro Y
  constructor
  · intro existsP
    have commute := (IndWeights.descends_iff supportTest X counting enabled).mp existsP
      (homOfLE (Nat.zero_le 1)) ask
    have last := (counted 1 ask).mpr
      ⟨doneTerm,(outgoing_iff (data (X.F.obj 1)) _ _).mpr late_step⟩
    have first := commute.mpr last
    obtain ⟨y,h⟩ := (counted 0 ask).mp first
    exact early_no_step ((outgoing_iff (data (X.F.obj 0)) _ _).mp h)
  · apply (IndWeights.descends_iff supportTest Y
      (fun i => counting (diagonal.functor.obj i)) enabled).mpr
    intro i j f x
    exact Iff.rfl

/-- A constant interpretation preserves bisimilarity while discarding
the only available move at the selected input. -/
theorem behavior_only :
    let A : ScopedMaps.Behavior.Language := single
    ∃ f : A ⟶ A, ¬ (ScopedMaps.Behavior.program.obj A).Step (f.hom.toFun b) (f.hom.toFun c) ∧
      (ScopedMaps.Behavior.program.obj A).Step b c := by
  intro A
  exact ⟨InducedCategory.homMk ⟨fun _ => c, fun _ => single.stage.source.bisimilar_refl c⟩,
    fun h => deadlock ⟨c,h⟩,edge⟩

section

open SemanticCoveredTranslation.QuotientCanary (semantic source target no_literal_cover_with_some_map)

/-- A fresh alias of a final state breaks literal lifting and keeps all
universal successor tests of semantic predicates valid. -/
theorem alias_cover :
    (¬ ∃ f : CoveredTranslation source target, f.mapTerm = some) ∧
    ∀ (P : EquationPredicate target) x,
      allNext (semantic.toOperational.equationMap.pullback P) x →
        allNext P (semantic.mapTerm x) :=
  ⟨no_literal_cover_with_some_map, semantic.toOperational.universal_iff.mpr
    (fun _ _ h => semantic.liftStep h)⟩

end
end Change

end Mettapedia.GSLT.Compilation.Correctness.ObservationControls
