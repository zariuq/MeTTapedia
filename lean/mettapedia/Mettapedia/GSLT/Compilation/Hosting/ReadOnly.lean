module

public import Mettapedia.GSLT.Compilation.Hosting.Measures
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreOutcomes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreGrowthControls

/-!
# Read-only rules on the set store: one firing per ground instance, quiescence at the least model

The source class is positive range-restricted Horn rules: rules of a program that take nothing, tell nothing, make only
terms their reads bind, and check only equalities between such terms (`SetStoreSyntax.Propagates`). A rule is read as
its ground instances (`SetStoreSyntax.GroundMatch`): an assignment that grounds the read terms and satisfies the
checks. The source step adds the made terms of one instance whose read terms are all present
(`SetStoreClosure.Step`); only a change is a step. This is the standard fact-at-a-time reading of a Datalog program.

The target is the step of the same program on the set store, which holds each fact once, with one member per firing
(`SetStoreSyntax.DisciplinedStep .one`): admission of the firing at the state and a total unifier of its information.

* **The target step is the source step** on ground states (`step_iff`). A one-member firing settles to a ground
  instance whose reads are present, and its result adds exactly that instance's made terms (`result_single`).
  Conversely every enabled instance that adds a fact is one admitted firing.
* **The hosting** (`correspondence`) relates a set of facts to the state that holds exactly those facts. It is strict.
* **Footprint**: a firing takes nothing (`no_takes`).
* **Persistence and interchange**: an instance enabled at a state stays enabled after every step (`persistent`), and
  two steps from one state are joined by at most one step each (`subcommutative`, `target_subcommutative`). Reads
  never conflict.
* **Quiescence is the least model**: a state reached from a ground seed is terminal exactly when it is the least
  closure of the seed under the instances (`quiescent_iff`). Every firing discipline reaches the same completed
  outcome (`SetStoreSyntax.completed_outcomes_agree`).
* **Union and residue**: the union of two hosting states hosts the union of their facts (`parallelIsUnion`), and no
  hosting state holds residue (`no_residue`).
* **Controls.**
  - Positive: a one-rule program whose read is a ground fact makes a new fact by one firing at every stage
    (`Controls.grows_one`), so the hypotheses of the hosting are met together and the target has steps.
  - The least closure is monotone in the seed, so no read-only program makes a fact exactly when another is absent
    (`Controls.cannot_read_absence`).
  - Termination needs a finite closed carrier: the same one-rule program has finite input and no finite closed
    carrier (`SetStoreGrowthControls.finite_input_no_closed_carrier`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.ReadOnly

open Mettapedia.Logic.LP
open Mettapedia.GSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings
open OneFrame (Terms frames ext)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

variable {signature : LPSignature} [DecidableEq signature.vars] [DecidableEq signature.constants]
  [DecidableEq signature.functionSymbols] {P : Program (Terms (Term signature))}

/-! ## The source and the target -/

/-- **The source**: sets of facts, and the step that adds the made terms of one ground instance whose reads are
present. -/
def source (P : Program (Terms (Term signature))) : GSLT :=
  equalityGSLT (Finset (Term signature)) (SetStoreClosure.Step (consequence (P := P)))

/-- **The target**: the set-store step of the program, one member per firing. -/
def target (timing : SetStore.AskTiming) (P : Program (Terms (Term signature))) : GSLT :=
  equalityGSLT (Finset (Term signature)) (DisciplinedStep .one timing P)

/-- A set of facts is hosted by the state that holds exactly those facts, all ground. -/
def Related (facts state : Finset (Term signature)) : Prop := facts = state ∧ GroundRows state

/-! ## A one-member firing is one ground instance -/

/-- **The result of a one-member firing** adds the made terms of the ground instance its member settles to. -/
theorem result_single (rows : Finset (Term signature)) (ground : GroundRows rows)
    (pure : ∀ rule ∈ P, Propagates rule) (bag : SetStore.Candidate P)
    (yes : bag.Admits X (SetStore.represent rows)) (answer : Subst signature)
    (solved : X.Models (a := PUnit.unit) (b := PUnit.unit) answer (bag.information X (SetStore.represent rows)))
    (m : OneMember (FirstOrder.action signature) (Term signature × ℕ) P) (single : bag.members = [m])
    (inside : m ∈ bag.members) :
    SetStore.setResult rows bag answer =
      rows ∪ (consequence (settledMember rows ground pure bag yes answer solved m inside)).made := by
  have takes := propagation_no_takes rows pure bag yes
  ext value
  simp only [SetStore.setResult, takes, List.toFinset_nil, Finset.image_empty, SetStore.update,
    Finset.sdiff_empty, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨term, old, rfl⟩ | ⟨term, made, rfl⟩)
    · left
      rw [FirstOrder.ground_fixed answer term (ground term old)]
      exact old
    · right
      obtain ⟨m', inside', produced⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp made)
      rw [single] at inside'
      obtain rfl := List.mem_singleton.mp inside'
      obtain ⟨source, sourceMade, rfl⟩ := List.mem_map.mp produced
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨source, sourceMade, Subst.applyTerm_comp _ _ _⟩)
  · rintro (old | made)
    · exact Or.inl ⟨value, old, FirstOrder.ground_fixed answer value (ground value old)⟩
    · right
      obtain ⟨source, sourceMade, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp made)
      refine ⟨m.opening.applyTerm source, ?_, (Subst.applyTerm_comp _ _ _).symm⟩
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨m, inside, List.mem_map.mpr ⟨source, sourceMade, rfl⟩⟩)

/-- **The target step is the source step** at every ground state. -/
theorem step_iff (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule)
    {rows after : Finset (Term signature)} (ground : GroundRows rows) :
    DisciplinedStep .one timing P rows after ↔ SetStoreClosure.Step (consequence (P := P)) rows after := by
  constructor
  · rintro ⟨bag, -, admitted, one, answer, accepted, result, changed⟩
    have yes := SetStore.admitted_after admitted
    have solved : X.Models (a := PUnit.unit) (b := PUnit.unit) answer
        (bag.information X (SetStore.represent rows)) := unifyTotal_sound _ _ accepted
    obtain ⟨m, single⟩ := List.length_eq_one_iff.mp one
    have inside : m ∈ bag.members := by
      rw [single]
      exact List.mem_singleton_self m
    refine ⟨settledMember rows ground pure bag yes answer solved m inside,
      settledMember_enabled rows ground pure bag yes answer solved m inside, ?_, ?_⟩
    · rw [result, result_single rows ground pure bag yes answer solved m single inside]
      simp [SetStore.update]
    · intro same
      apply changed
      rw [same]
      exact SetStore.sameRows_refl rows
  · rintro ⟨match_, enabled, result, changed⟩
    have added : after = rows ∪ (consequence match_).made := by
      rw [result]
      simp [SetStore.update]
    have outside : ¬ (consequence match_).made ⊆ rows := by
      intro inside
      apply changed
      rw [added]
      exact Finset.union_eq_left.mpr inside
    obtain ⟨answer, accepted, nonempty, admitted, notSame⟩ :=
      single_progress_witness timing rows ground match_ enabled outside
    have problemAccepted : unifyTotal (problem match_) = some answer := by
      have accepted' := accepted
      simp only [Bag.single, Bag.information_single, Member.firing_ofFiring] at accepted'
      rwa [firing_information] at accepted'
    have lifted := lifted_result match_ rows ground answer (unifyTotal_sound _ _ problemAccepted)
    have equal : after = SetStore.setResult rows (Bag.single match_.firing) answer := by
      rw [lifted, added]
    exact ⟨Bag.single match_.firing, nonempty, admitted, rfl, answer, accepted, equal, equal ▸ notSame⟩

/-! ## The hosting -/

/-- **The hosting of read-only rules on the set store.** A set of facts is related to the state that holds exactly those
facts; every firing is observed, as the step of the instance it settles to. -/
def correspondence (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule) :
    WeakCorrespondence (source P) (target timing P) :=
  strictOfObservedSteps Related Eq (fun {_ _ _} first second => first.trans second.symm)
    (by
      rintro a s s' ⟨rfl, ground⟩ stepped
      exact ⟨s', (step_iff timing pure ground).mp stepped,
        ⟨rfl, actual_step_preserves_ground pure ground (disciplined_is_step stepped)⟩, rfl⟩)
    (by
      rintro a b s ⟨rfl, ground⟩ stepped
      exact ⟨b, (step_iff timing pure ground).mpr stepped, ⟨rfl, step_preserves_ground ground stepped⟩, rfl⟩)

/-- **Strict**: one firing for one source step. -/
theorem strict (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule) :
    Strict (correspondence timing pure) :=
  fun _ _ _ => rfl

/-- **State structure**: a set of facts is hosted by the ground state that holds exactly those facts. -/
theorem related_iff (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule)
    {facts state : Finset (Term signature)} :
    (correspondence timing pure).related facts state ↔ facts = state ∧ GroundRows state :=
  Iff.rfl

/-! ## Footprint, persistence and interchange -/

/-- **Footprint**: an admitted firing of a read-only program takes no occurrence. -/
theorem no_takes (pure : ∀ rule ∈ P, Propagates rule) (rows : Finset (Term signature))
    (bag : SetStore.Candidate P) (yes : bag.Admits X (SetStore.represent rows)) : bag.selection.taken = [] :=
  propagation_no_takes rows pure bag yes

/-- **Persistence**: an instance enabled at a state stays enabled after every step. -/
theorem persistent {rows after : Finset (Term signature)}
    (stepped : SetStoreClosure.Step (consequence (P := P)) rows after) (match_ : GroundMatch P)
    (enabled : (consequence match_).read ⊆ rows) : (consequence match_).read ⊆ after :=
  enabled.trans (SetStoreClosure.step_subset stepped)

/-- **Interchange**: two steps from one state are joined by at most one step each. -/
theorem subcommutative {rows first second : Finset (Term signature)}
    (one : SetStoreClosure.Step (consequence (P := P)) rows first)
    (other : SetStoreClosure.Step (consequence (P := P)) rows second) :
    ∃ joined, Relation.ReflGen (SetStoreClosure.Step (consequence (P := P))) first joined ∧
      Relation.ReflGen (SetStoreClosure.Step (consequence (P := P))) second joined := by
  obtain ⟨i, enabledI, resultI, -⟩ := one
  obtain ⟨j, enabledJ, resultJ, -⟩ := other
  have firstEq : first = rows ∪ (consequence i).made := by
    rw [resultI]
    simp [SetStore.update]
  have secondEq : second = rows ∪ (consequence j).made := by
    rw [resultJ]
    simp [SetStore.update]
  have extend : ∀ {before : Finset (Term signature)} (k : GroundMatch P), (consequence k).read ⊆ before →
      Relation.ReflGen (SetStoreClosure.Step (consequence (P := P))) before (before ∪ (consequence k).made) := by
    intro before k enabled
    by_cases same : before ∪ (consequence k).made = before
    · rw [same]
    · exact Relation.ReflGen.single ⟨k, enabled, by simp [SetStore.update], same⟩
  refine ⟨rows ∪ (consequence i).made ∪ (consequence j).made, ?_, ?_⟩
  · rw [firstEq]
    exact extend j (enabledJ.trans Finset.subset_union_left)
  · have reordered : rows ∪ (consequence i).made ∪ (consequence j).made =
        rows ∪ (consequence j).made ∪ (consequence i).made := by
      rw [Finset.union_assoc, Finset.union_comm (consequence i).made, ← Finset.union_assoc]
    rw [secondEq, reordered]
    exact extend i (enabledI.trans Finset.subset_union_left)

/-- **Interchange on the target**: two firings from one ground state are joined by at most one firing each. -/
theorem target_subcommutative (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule)
    {rows first second : Finset (Term signature)} (ground : GroundRows rows)
    (one : DisciplinedStep .one timing P rows first) (other : DisciplinedStep .one timing P rows second) :
    ∃ joined, Relation.ReflGen (DisciplinedStep .one timing P) first joined ∧
      Relation.ReflGen (DisciplinedStep .one timing P) second joined := by
  have sourceOne := (step_iff timing pure ground).mp one
  have sourceOther := (step_iff timing pure ground).mp other
  obtain ⟨joined, left, right⟩ := subcommutative sourceOne sourceOther
  have lift : ∀ {start : Finset (Term signature)}, GroundRows start →
      Relation.ReflGen (SetStoreClosure.Step (consequence (P := P))) start joined →
        Relation.ReflGen (DisciplinedStep .one timing P) start joined := by
    intro start startGround path
    cases path with
    | refl => exact Relation.ReflGen.refl
    | single stepped => exact Relation.ReflGen.single ((step_iff timing pure startGround).mpr stepped)
  exact ⟨joined, lift (step_preserves_ground ground sourceOne) left,
    lift (step_preserves_ground ground sourceOther) right⟩

/-! ## Quiescence is the least model -/

/-- A run of the target from a ground state is a run of the source. -/
theorem run_source (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule)
    {seed after : Finset (Term signature)} (ground : GroundRows seed)
    (run : Relation.ReflTransGen (DisciplinedStep .one timing P) seed after) :
    Relation.ReflTransGen (SetStoreClosure.Step (consequence (P := P))) seed after ∧ GroundRows after := by
  induction run with
  | refl => exact ⟨.refl, ground⟩
  | tail _ stepped reached =>
    exact ⟨reached.1.tail ((step_iff timing pure reached.2).mp stepped),
      actual_step_preserves_ground pure reached.2 (disciplined_is_step stepped)⟩

/-- At a ground state the target is terminal exactly when the source is. -/
theorem terminal_iff (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule)
    {rows : Finset (Term signature)} (ground : GroundRows rows) :
    TerminalWith .one timing P rows ↔ SetStoreClosure.Terminal (consequence (P := P)) rows :=
  ⟨fun terminal after stepped => terminal after ((step_iff timing pure ground).mpr stepped),
    fun terminal after stepped => terminal after ((step_iff timing pure ground).mp stepped)⟩

/-- **Quiescence is the least model**: a state reached from a ground seed is terminal exactly when its facts are the
least closure of the seed. -/
theorem quiescent_iff (timing : SetStore.AskTiming) (pure : ∀ rule ∈ P, Propagates rule)
    {seed after : Finset (Term signature)} (ground : GroundRows seed)
    (run : Relation.ReflTransGen (DisciplinedStep .one timing P) seed after) :
    TerminalWith .one timing P after ↔
      (after : Set (Term signature)) = SetStoreClosure.closure (consequence (P := P)) seed := by
  obtain ⟨sourceRun, afterGround⟩ := run_source timing pure ground run
  rw [terminal_iff timing pure afterGround, SetStoreClosure.terminal_iff_closed]
  constructor
  · intro closed
    exact SetStoreClosure.terminal_eq_closure _ seed sourceRun
      ((SetStoreClosure.terminal_iff_closed _ _).mpr closed)
  · intro least
    apply (SetStoreClosure.closed_action_iff _ _).mpr
    intro i
    rw [least]
    exact SetStoreClosure.closure_closed _ seed i

/-! ## Union and residue -/

/-- **Parallel composition is union**: the union of two hosting states hosts the union of their facts. -/
theorem parallelIsUnion :
    ParallelIsUnion (Related (signature := signature)) (· ∪ ·) (· ∪ ·) (fun _ _ => True) := by
  rintro a a' s s' ⟨rfl, ground⟩ ⟨rfl, ground'⟩ -
  refine ⟨rfl, ?_⟩
  intro term inside
  rcases Finset.mem_union.mp inside with left | right
  · exact ground term left
  · exact ground' term right

omit [DecidableEq signature.vars] [DecidableEq signature.constants] [DecidableEq signature.functionSymbols] in
/-- **No residue**: no proper part of a hosting state hosts its facts. -/
theorem no_residue {facts state : Finset (Term signature)} (related : Related facts state) :
    ¬ HoldsResidue Related (fun part whole : Finset (Term signature) => part ⊂ whole) facts state := by
  rintro ⟨part, smaller, rfl, -⟩
  obtain ⟨rfl, -⟩ := related
  exact (lt_irrefl _) smaller

/-! ## Controls -/

namespace Controls

open SetStoreGrowthControls (matchAt rows rows_ground tower tower_ground tower_injective program program_pure)

/-- **One rule makes a new fact at every stage**, as a source step. -/
theorem grows_source (n : ℕ) :
    SetStoreClosure.Step (consequence (P := program)) (rows n) (rows (n + 1)) := by
  have enabled : (consequence (matchAt n)).read ⊆ rows n := by
    change {tower n} ⊆ rows n
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
  have outside : ¬ (consequence (matchAt n)).made ⊆ rows n := by
    intro all
    have made : tower (n + 1) ∈ (consequence (matchAt n)).made := by
      simp [consequence, matchAt, SetStoreGrowthControls.rule, tower, SetStoreGrowthControls.next,
        Subst.applyTerm]
    obtain ⟨i, bounded, same⟩ := Finset.mem_image.mp (all made)
    have indices := tower_injective same
    have bound := Finset.mem_range.mp bounded
    omega
  have target : rows n ∪ (consequence (matchAt n)).made = rows (n + 1) := by
    simp only [consequence, matchAt, SetStoreGrowthControls.rule, List.map_cons, List.map_nil, Subst.applyTerm,
      List.toFinset_cons, List.toFinset_nil]
    change rows n ∪ {tower (n + 1)} = rows (n + 1)
    simp only [rows, Finset.range_add_one, Finset.image_insert, Finset.union_singleton]
  refine ⟨matchAt n, enabled, ?_, ?_⟩
  · simpa [SetStore.update] using target.symm
  · intro same
    apply outside
    intro term made
    have member : term ∈ rows n ∪ (consequence (matchAt n)).made := Finset.mem_union_right _ made
    rwa [target, same] at member

/-- **Positive control**: the hypotheses of the hosting hold together, and the target has a firing at every stage. -/
theorem grows_one (timing : SetStore.AskTiming) (n : ℕ) :
    DisciplinedStep .one timing program (rows n) (rows (n + 1)) :=
  (step_iff timing program_pure (rows_ground n)).mpr (grows_source n)

/-- The least closure is monotone in the seed. -/
theorem closure_mono {seed seed' : Finset (Term signature)} (included : seed ⊆ seed') :
    SetStoreClosure.closure (consequence (P := P)) seed ⊆ SetStoreClosure.closure (consequence (P := P)) seed' :=
  (Mettapedia.GSLT.OpenEnded.ChaoticIteration.isLeast_target
      (fun m => SetStoreClosure.action (consequence m)) (seed : Set (Term signature))).2
    ⟨(Finset.coe_subset.mpr included).trans (SetStoreClosure.seed_subset_closure _ seed'),
      fun m => SetStoreClosure.closure_closed _ seed' m⟩

/-- **Negative control: read-only rules cannot read absence.** No program's least closure contains a fact exactly when
another fact is absent from the seed. -/
theorem cannot_read_absence (absent present : Term signature) :
    ¬ ∀ seed : Finset (Term signature),
      present ∈ SetStoreClosure.closure (consequence (P := P)) seed ↔ absent ∉ seed := by
  intro reads
  have atEmpty := (reads ∅).mpr (Finset.notMem_empty absent)
  have atSingleton := closure_mono (P := P) (Finset.empty_subset {absent}) atEmpty
  exact ((reads {absent}).mp atSingleton) (Finset.mem_singleton_self absent)

end Controls

#print axioms result_single
#print axioms step_iff
#print axioms correspondence
#print axioms strict
#print axioms no_takes
#print axioms persistent
#print axioms subcommutative
#print axioms target_subcommutative
#print axioms terminal_iff
#print axioms quiescent_iff
#print axioms parallelIsUnion
#print axioms no_residue
#print axioms Controls.grows_one
#print axioms Controls.cannot_read_absence

end Mettapedia.GSLT.Compilation.Hosting.ReadOnly
