module

public import Mettapedia.Logic.Relation.KeyedInterleaving
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Union

/-!
# Parallel execution over independent keys

One wave runs a finite nonempty family of workers. Each owns a key,
performs a positive finite path of its local relation, and returns the
new value. The keys and the types of their values are arbitrary. A
worker may implement a higher-order relation with its own local races.

These waves are exactly the positive transitive closure of interleaving.
In particular a wave which returns to its starting state still accounts
for work, whereas allowing an empty wave would introduce a cycle. Only
finitely many cells can change on a path. This restriction matters even
for a family of individually terminating cells.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.KeyedInterleaving

open _root_.Relation
open StrategyNeed (Terminates results)
open IndependentNormalization (Cyclic)

universe u v
variable {Key : Type u} {Cell : Key → Type v}
  {move : ∀ i, Cell i → Cell i → Prop} {s t r : ∀ i, Cell i}

/-- Local executions for a finite set of keys. Keys outside the set are
framed. A selected worker may have a nonempty computation back to itself. -/
def Batch (move : ∀ i, Cell i → Cell i → Prop) (s t : ∀ i, Cell i) (keys : Finset Key) : Prop :=
  (∀ i ∈ keys, TransGen (move i) (s i) (t i)) ∧ ∀ i ∉ keys, t i = s i

def Wave (move : ∀ i, Cell i → Cell i → Prop) (s t : ∀ i, Cell i) : Prop :=
  ∃ keys : Finset Key, keys.Nonempty ∧ Batch move s t keys

theorem single_wave (h : Step move s t) : Wave move s t := by
  obtain ⟨i, changed, frame⟩ := h
  refine ⟨{i}, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro j inJ
    obtain rfl := Finset.mem_singleton.mp inJ
    exact .single changed
  · simpa using frame

theorem Wave.trans (left : Wave move s t) (right : Wave move t r) : Wave move s r := by
  classical
  obtain ⟨A, nonempty, first, frameA⟩ := left
  obtain ⟨B, _, second, frameB⟩ := right
  refine ⟨A ∪ B, nonempty.mono Finset.subset_union_left, ?_, ?_⟩
  · intro i active
    by_cases inA : i ∈ A
    · by_cases inB : i ∈ B
      · exact (first i inA).trans (second i inB)
      · rw [frameB i inB]
        exact first i inA
    · rw [← frameA i inA]
      exact second i ((Finset.mem_union.mp active).resolve_left inA)
  · intro i idle
    obtain ⟨noA, noB⟩ := not_or.mp (mt Finset.mem_union.mpr idle)
    exact (frameB i noB).trans (frameA i noA)

theorem wave_of_path (h : TransGen (Step move) s t) : Wave move s t := by
  induction h with
  | single step => exact single_wave step
  | tail _ step ih => exact ih.trans (single_wave step)

private theorem update_step [DecidableEq Key] (base : ∀ i, Cell i) (i : Key)
    {x y : Cell i} (localStep : move i x y) :
    Step move (Function.update base i x) (Function.update base i y) := by
  refine ⟨i, by simpa, ?_⟩
  intro j diff
  simp [Function.update_of_ne diff]

private theorem at_key [DecidableEq Key] (i : Key) (x : ∀ i, Cell i) (y : Cell i)
    (action : TransGen (move i) (x i) y) :
    TransGen (Step move) x (Function.update x i y) := by
  have lifted := TransGen.lift (p := Step move) (Function.update x i)
    (fun _ _ h => update_step x i h) _ _ action
  simpa only [Function.onFun, Function.update_eq_self] using lifted

/-- Concatenation is an admissible interleaving. The order chosen in
this proof cannot affect the reported final store. -/
theorem Wave.expand (wave : Wave move s t) : TransGen (Step move) s t := by
  classical
  obtain ⟨keys, nonempty, h⟩ := wave
  induction keys using Finset.induction_on generalizing s with
  | empty => simp at nonempty
  | @insert i keys fresh ih =>
    let middle := Function.update s i (t i)
    have first : TransGen (Step move) s middle := at_key i _ _ (h.1 i (Finset.mem_insert_self ..))
    have rest : Batch move middle t keys := by
      constructor
      · intro j inside
        have different : j ≠ i := fun same => fresh (same ▸ inside)
        rw [show middle j = s j from Function.update_of_ne different ..]
        exact h.1 j (Finset.mem_insert_of_mem inside)
      · intro j outside
        by_cases same : j = i
        · subst j
          exact (Function.update_self ..).symm
        · exact (h.2 j (by simp [same, outside])).trans (Function.update_of_ne same ..).symm
    by_cases pending : keys.Nonempty
    · exact first.trans (ih pending rest)
    · have eq : t = middle := funext fun j => rest.2 j fun inside => pending ⟨j, inside⟩
      rw [eq]
      exact first

theorem wave_iff : Wave move s t ↔ TransGen (Step move) s t :=
  ⟨Wave.expand, wave_of_path⟩

/-- Every local path is reachable in the product exactly when only
finitely many keys must change. -/
theorem reachable_iff : ReflTransGen (Step move) s t ↔
    (∃ keys : Finset Key, ∀ i ∉ keys, t i = s i) ∧
    ∀ i, ReflTransGen (move i) (s i) (t i) := by
  classical
  constructor
  · intro path
    rcases path.cases_head with rfl | ⟨u, edge, rest⟩
    · exact ⟨⟨∅, fun _ _ => rfl⟩, fun _ => .refl⟩
    obtain ⟨keys, _, changed, frame⟩ := wave_of_path (.head' edge rest)
    refine ⟨⟨keys, frame⟩, fun i => ?_⟩
    by_cases hi : i ∈ keys
    · exact (changed i hi).to_reflTransGen
    · rw [frame i hi]
  · rintro ⟨⟨keys, frame⟩, localSteps⟩
    by_cases eq : s = t
    · subst t
      exact .refl
    let used := keys.filter (fun i => s i ≠ t i)
    have outside : ∀ i ∉ used, t i = s i := by
      intro i idle
      by_cases inside : i ∈ keys
      · exact (by simpa [used, inside] using idle : s i = t i).symm
      · exact frame i inside
    have nonempty : used.Nonempty := by
      by_contra empty
      exact eq (funext fun i => (outside i fun h => empty ⟨i,h⟩).symm)
    apply TransGen.to_reflTransGen
    apply Wave.expand
    refine ⟨used, nonempty, ?_, outside⟩
    intro i member
    obtain ⟨_, different⟩ := Finset.mem_filter.mp member
    obtain ⟨x, start, rest⟩ := (localSteps i).cases_head.resolve_left different
    exact .head' start rest

theorem normal_iff : IsNormal (Step move) s ↔ ∀ i, IsNormal (move i) (s i) := by
  classical
  constructor
  · intro stop i y localStep
    have h := update_step s i localStep
    rw [Function.update_eq_self] at h
    exact stop _ h
  · rintro all u ⟨i, action, _⟩
    exact all i _ action

/-- Finitely many sites are enabled at the start. Inactive sites
cannot be activated by actions at other keys. -/
def FiniteActive (move : ∀ i, Cell i → Cell i → Prop) (s : ∀ i, Cell i) : Prop :=
  ∃ keys : Finset Key, ∀ i ∉ keys, IsNormal (move i) (s i)

theorem outcome_iff : t ∈ results (Step move) s ↔
    FiniteActive move s ∧ ∀ i, t i ∈ results (move i) (s i) := by
  change IsNormalFormOf _ _ _ ↔ _
  rw [IsNormalFormOf, reachable_iff, normal_iff]
  constructor
  · rintro ⟨⟨⟨keys, frame⟩, each⟩, stop⟩
    refine ⟨⟨keys, fun i outside => ?_⟩, fun i => ⟨each i, stop i⟩⟩
    rw [← frame i outside]
    exact stop i
  · rintro ⟨⟨keys, idle⟩, each⟩
    refine ⟨⟨⟨keys, fun i outside => ?_⟩, fun i => (each i).1⟩, fun i => (each i).2⟩
    rcases (each i).1.cases_head with eq | ⟨u, step, _⟩
    · exact eq.symm
    · exact (idle i outside u step).elim

/-- A nonempty global cycle exists precisely when one cell can cycle.
Idle keys may be left untouched, even if they number infinitely many. -/
theorem cyclic_iff : Cyclic (Step move) s ↔ ∃ i, Cyclic (move i) (s i) := by
  classical
  constructor
  · rintro ⟨t, start, cycle⟩
    obtain ⟨_, ⟨i, member⟩, paths, _⟩ := wave_of_path cycle
    exact ⟨i, t i, (reachable_iff.mp start).2 i, paths i member⟩
  · rintro ⟨i, z, path, cycle⟩
    refine ⟨Function.update s i z, ?_, TransGen.lift (p := Step move)
      (Function.update s i) (fun _ _ h => update_step s i h) _ _ cycle⟩
    have lifted := ReflTransGen.lift (p := Step move) (Function.update s i)
      (fun _ _ h => update_step s i h) _ _ path
    simpa only [Function.onFun, Function.update_eq_self] using lifted

private theorem termination_pullback {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y) (map : ∀ ⦃x y⦄, R x y → S (f x) (f y)) {x : X} (finite : Terminates S (f x)) :
    Terminates R x :=
  Subrelation.accessible (fun step => map step) (InvImage.accessible f finite)

private theorem has_outcome {X : Type*} {R : X → X → Prop} {x : X}
    (finite : Terminates R x) : ∃ t, t ∈ results R x := by
  unfold Terminates at finite
  induction finite with
  | intro x _ ih =>
    by_cases active : ∃ y, R x y
    · obtain ⟨y, step⟩ := active
      obtain ⟨t, path, halted⟩ := ih y step
      exact ⟨t, .head step path, halted⟩
    · exact ⟨x, .refl, fun y step => active ⟨y, step⟩⟩

private def onKeys (move : ∀ i, Cell i → Cell i → Prop) (keys : Finset Key)
    (s t : ∀ i, Cell i) : Prop :=
  ∃ i ∈ keys, move i (s i) (t i) ∧ ∀ j, j ≠ i → t j = s j

/-- Isolating one cell gives a decreasing map into the asynchronous
product of that cell and the store with that coordinate frozen. -/
private theorem onKeys_terminates (finite : ∀ i, Terminates (move i) (s i)) (keys : Finset Key) :
    Terminates (onKeys move keys) s := by
  classical
  induction keys using Finset.induction_on with
  | empty =>
    refine Acc.intro s ?_
    rintro u ⟨i, active, _⟩
    simp at active
  | @insert i keys fresh ih =>
    let pair := fun t : ∀ j, Cell j => (t i, Function.update t i (s i))
    have paired : Terminates (Prod.GameAdd (move i) (onKeys move keys)) (pair s) := by
      simp only [pair, Function.update_eq_self]
      exact IndependentProduct.terminates_iff.mpr ⟨finite i, ih⟩
    refine termination_pullback pair ?_ paired
    rintro t u ⟨j, inside, action, frame⟩
    rw [Prod.gameAdd_iff]
    rcases Finset.mem_insert.mp inside with rfl | inKeys
    · refine .inl ⟨action, ?_⟩
      funext k
      by_cases same : k = j
      · subst k
        simp [pair]
      · simp [pair, Function.update_of_ne same, frame k same]
    · have diff : j ≠ i := fun same => fresh (same ▸ inKeys)
      refine .inr ⟨⟨j, inKeys, ?_, ?_⟩, (frame i diff.symm).symm⟩
      · simpa only [pair, Function.update_of_ne diff] using action
      · intro k other
        by_cases same : k = i
        · subst k
          simp [pair]
        · simp [pair, Function.update_of_ne same, frame k other]

theorem terminates_iff : Terminates (Step move) s ↔
    FiniteActive move s ∧ ∀ i, Terminates (move i) (s i) := by
  classical
  constructor
  · intro finite
    obtain ⟨_, result⟩ := has_outcome finite
    refine ⟨(outcome_iff.mp result).1, fun i => ?_⟩
    refine termination_pullback (Function.update s i) (fun _ _ h => update_step s i h) ?_
    rwa [Function.update_eq_self]
  · rintro ⟨⟨keys, idle⟩, localFin⟩
    have bounded := onKeys_terminates localFin keys
    unfold Terminates at *
    generalize initial : s = x at bounded ⊢
    have fixed : ∀ i ∉ keys, x i = s i := fun i _ => (congrFun initial i).symm
    clear initial localFin
    induction bounded with
    | intro x _ ih =>
      refine Acc.intro x ?_
      rintro y ⟨i, edge, frame⟩
      by_cases inside : i ∈ keys
      · refine ih y ⟨i, inside, edge, frame⟩ ?_
        intro j outside
        exact (frame j fun same => outside (same.symm ▸ inside)).trans (fixed j outside)
      · rw [fixed i inside] at edge
        exact (idle i inside _ edge).elim

/-- A policy may group independent steps in any way. For this
equivalence every single firing remains available. A policy that
selects a single order needs an additional uniqueness argument. -/
structure Grouping (move : ∀ i, Cell i → Cell i → Prop)
    (scheduled : (∀ i, Cell i) → (∀ i, Cell i) → Prop) : Prop where
  singles : ∀ {s t}, Step move s t → scheduled s t
  batches : ∀ {s t}, scheduled s t → Wave move s t

theorem all_waves (move : ∀ i, Cell i → Cell i → Prop) : Grouping move (Wave move) :=
  ⟨single_wave, fun h => h⟩

namespace Grouping

variable {scheduled : (∀ i, Cell i) → (∀ i, Cell i) → Prop}
    (policy : Grouping move scheduled)
include policy

theorem paths : TransGen scheduled s t ↔ TransGen (Step move) s t := by
  constructor
  · intro path
    induction path with
    | single e => exact (policy.batches e).expand
    | tail _ e ih => exact ih.trans (policy.batches e).expand
  · exact TransGen.mono (fun _ _ => policy.singles) _ _

theorem reaches : ReflTransGen scheduled s t ↔ ReflTransGen (Step move) s t := by
  constructor
  · intro path
    rcases path.cases_head with rfl | ⟨_, e, tail⟩
    · exact .refl
    · exact (policy.paths.mp (.head' e tail)).to_reflTransGen
  · exact ReflTransGen.mono (fun _ _ => policy.singles) _ _

theorem normal : IsNormal scheduled s ↔ IsNormal (Step move) s := by
  constructor
  · exact fun halt _ step => halt _ (policy.singles step)
  · intro halt t e
    obtain ⟨u, step, _⟩ := TransGen.head'_iff.mp (policy.batches e).expand
    exact halt u step

theorem outcomes : results scheduled s = results (Step move) s := by
  ext t
  exact and_congr policy.reaches policy.normal

theorem cycles : Cyclic scheduled s ↔ Cyclic (Step move) s := by
  unfold Cyclic
  exact exists_congr fun _ => and_congr policy.reaches policy.paths

theorem terminates : Terminates scheduled s ↔ Terminates (Step move) s := by
  constructor
  · exact StrategyNeed.IsStrategy.terminates policy.singles
  · intro h
    unfold Terminates at *
    refine Subrelation.accessible ?_ h.transGen
    exact fun e => transGen_swap.mpr (policy.batches e).expand

/-- Componentwise normalization suffices to select a single final
state for the family. The finite-activity condition cannot be dropped. -/
theorem recombine (active : FiniteActive move s)
    (finite : ∀ i, Terminates (move i) (s i))
    (unique : ∀ i, results (move i) (s i) = {t i}) :
    results scheduled s = {t} ∧ Terminates scheduled s ∧ ¬ Cyclic scheduled s := by
  have terminating := policy.terminates.mpr (terminates_iff.mpr ⟨active, finite⟩)
  refine ⟨?_, terminating, IndependentProduct.acyclic terminating⟩
  ext u
  rw [policy.outcomes, outcome_iff, Set.mem_singleton_iff]
  simp only [unique, Set.mem_singleton_iff, active, true_and, funext_iff]

end Grouping

/-- Freezing the unselected coordinates and running a finite collection of
local paths is safe even if the remaining coordinates are nondeterministic.
This is the product form used for reporting all final states. -/
theorem compose_after {keys : Finset Key} (active : FiniteActive move s)
    (chosen : ∀ i ∈ keys, results (move i) (s i) = {t i})
    (unchanged : ∀ i ∉ keys, t i = s i) :
    r ∈ results (Step move) s ↔
      (∀ i ∈ keys, r i = t i) ∧ (∀ i ∉ keys, r i ∈ results (move i) (t i)) := by
  classical
  rw [outcome_iff]
  constructor
  · rintro ⟨_, each⟩
    constructor
    · intro i inside
      simpa only [chosen i inside, Set.mem_singleton_iff] using each i
    · intro i outside
      rw [unchanged i outside]
      exact each i
  · rintro ⟨agree, rest⟩
    refine ⟨active, fun i => ?_⟩
    by_cases inside : i ∈ keys
    · rw [chosen i inside, agree i inside]
      exact Set.mem_singleton _
    · rw [← unchanged i inside]
      exact rest i inside

variable {scheduled : (∀ i, Cell i) → (∀ i, Cell i) → Prop}

/-- No termination measure or precomputed normal form is needed if
the local diamond property has been established and the workers
have actually reached a terminal report. -/
theorem Grouping.unique_of_completed (policy : Grouping move scheduled)
    (diamonds : ∀ i, IndependentNormalization.OneStepDiamond (move i))
    (report : t ∈ results scheduled s) :
    results scheduled s = {t} ∧ Terminates scheduled s ∧ ¬ Cyclic scheduled s := by
  rw [policy.outcomes, outcome_iff] at report
  have each := fun i =>
    IndependentNormalization.OneStepDiamond.results_of_path (diamonds i) (report.2 i)
  exact policy.recombine report.1 (fun i => (each i).2) (fun i => (each i).1)

end Mettapedia.Logic.Relation.KeyedInterleaving
