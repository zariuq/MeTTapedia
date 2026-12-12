module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.IndexedOccurrences
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Enumeration
public import Mettapedia.Machines.TIsa.Derivation.Contents

/-!
# Closed-atom rules on the conditions machine

A supplied ordinary rule runs the existing premise search and publication
instructions. The local term language has equality and no unknowns.
The theorem compares bags, not private identities or search order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.GroundAtomFiring

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi
open MeTTaCalculus.OccurrenceCommits (labels labels_mono labels_sdiff_of_subset)
open Derivation

universe u
variable {T : Type u} [DecidableEq T]

def matcher (T : Type u) [DecidableEq T] : Matcher T T Unit :=
  ⟨(), fun b a c => if a = c then some b else none, fun _ a => some a⟩

def semantics (T : Type u) [DecidableEq T] :
    Semantics (GroundAtomEffects.action T) (matcher T) where
  embed := id
  reflects := fun _ _ => Iff.rfl
  fixed := fun _ _ => rfl
  Denotes := Eq
  denotes_empty := fun σ => Subsingleton.elim _ σ
  extend_iff := by
    intro b a c σ
    change (∃ b', (if a = c then some b else none) = some b' ∧ b' = σ) ↔ b = σ ∧ a = c
    by_cases equal : a = c <;> simp [equal]
  extend_inhabited := fun _ _ _ b' _ => ⟨b', rfl⟩
  instantiate_sound := by
    intro b t a σ inst _
    exact Option.some.inj inst

/-- No computed relation call is required to run an ordinary rule. -/
def answers (T : Type u) : Answers Empty T T Unit where
  table := ⟨fun name => nomatch name⟩
  list := fun condition => nomatch condition.name

def asRule (rule : RuleInstance T) : Rule T := ⟨PUnit.unit, rule, []⟩

def program (rule : RuleInstance T) := [plain (F := Empty) (asRule rule)]

theorem store_labels (s : Store T) (distinct : s.Distinct) :
    labels Prod.snd s.occurrences.toFinset = s.values :=
  GuardedMultisetRewriting.labels_toFinset _ (List.Nodup.of_map Prod.fst distinct)

omit [DecidableEq T] in
private theorem mem_values (s : Store T) (a : T) : a ∈ s.values ↔ ∃ o, (o, a) ∈ s.occurrences := by
  simp only [Store.values, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro ⟨⟨o, x⟩, here, rfl⟩
    exact ⟨o, here⟩
  · rintro ⟨o, here⟩
    exact ⟨(o, a), here, rfl⟩

private theorem checks (s : Store T) (b : Unit) (check : Check T) :
    passes (matcher T) s b check = true ↔ GroundAtomEffects.holds s.values check := by
  cases check with
  | equal => simp [passes, agree, matcher, GroundAtomEffects.holds]
  | predicate q a =>
    cases q with
    | any => exact (Store.any_iff a).trans (mem_values s a).symm
    | none =>
      simp only [passes, matcher, GroundAtomEffects.holds, Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr ((Store.any_iff a).trans (mem_values s a).symm)
  | count a n =>
    simp only [passes, matcher, GroundAtomEffects.holds, Store.values, Multiset.coe_count,
      List.count_eq_countP, List.countP_map, decide_eq_true_eq]
    have same : (fun x : ℕ × T => decide (x.2 = a)) = (fun x => x.2 == a) := by
      funext x
      by_cases equal : x.2 = a <;> simp [equal]
    simp only [same, Function.comp_def]

private theorem remainder {s : Store T} (distinct : s.Distinct) {xs : List (Nat × T)}
    (inside : ∀ x ∈ xs, x ∈ s.occurrences) (nodup : (xs.map Prod.fst).Nodup) :
    labels Prod.snd (s.occurrences.toFinset \ xs.toFinset) =
      s.values - (xs.map Prod.snd : Multiset T) := by
  have subset : xs.toFinset ⊆ s.occurrences.toFinset :=
    fun _ h => List.mem_toFinset.mpr (inside _ (List.mem_toFinset.mp h))
  rw [labels_sdiff_of_subset _ subset, store_labels _ distinct,
    GuardedMultisetRewriting.labels_toFinset _ (List.Nodup.of_map Prod.fst nodup)]

theorem firing_sound {rule : RuleInstance T} {s : Store T} (distinct : s.Distinct)
    {m : Match T Unit} (found : (asRule rule, m) ∈ Derivation.firings (matcher T) [asRule rule] s) :
    GroundAtomEffects.Admits rule s.values ∧
      (publish s m).values = GroundAtomEffects.output rule s.values := by
  obtain ⟨_, solved⟩ := (Derivation.mem_firings _ s _ m).mp found
  let start := Match.start (matcher T)
  obtain ⟨xs, ys, one, two, inTakes, inReads, takes, reads, dets⟩ :=
    (Derivation.mem_solve_goals s (asRule rule) m).mp solved
  obtain ⟨takeIds, _, _, madeBefore, nodup, _⟩ := attemptAll_take _ start _ xs takes
  obtain ⟨_, readTakeIds, _, readMade, apart⟩ := attemptAll_read _ one _ ys reads
  obtain ⟨agrees, passes, cs, ws, _, produced, rfl⟩ :=
    (applyAll_determinates_iff s (asRule rule) two m).mp dets
  have takenIds : one.taken = xs.map Prod.fst := takeIds
  have takenNodup : (xs.map Prod.fst).Nodup := takenIds ▸ nodup (by simp [start, Match.start])
  have embed : (semantics T).embed = id := rfl
  have takenLabels : xs.map Prod.snd = rule.take := by
    apply (semantics T).ground_words ()
    simpa only [embed, List.map_id, asRule] using
      (((semantics T).attemptAll_denotes .take _ _ _ xs takes ()).mp (Subsingleton.elim _ _)).2
  have readLabels : ys.map Prod.snd = rule.read := by
    apply (semantics T).ground_words ()
    simpa only [embed, List.map_id, asRule] using
      (((semantics T).attemptAll_denotes .read _ _ _ ys reads ()).mp (Subsingleton.elim _ _)).2
  have wsEq : ws = rule.produce :=
    (semantics T).ground_values (σ := ()) (Subsingleton.elim _ _) _
      ws (by simpa only [embed, List.map_id, asRule] using produced)
  let receipt := Match.record two (cs.map (fun w => (s.carrying w).toFinset)) ws
  have consumed : receipt.taken = xs.map Prod.fst := readTakeIds.trans takenIds
  have made : receipt.made = rule.produce := by
    change two.made ++ ws = _
    rw [readMade, madeBefore, wsEq]
    rfl
  have part : xs.toFinset ⊆ s.occurrences.toFinset :=
    fun _ h => List.mem_toFinset.mpr (inTakes _ (List.mem_toFinset.mp h))
  have enough : (rule.take : Multiset T) ≤ s.values := by
    rw [← store_labels _ distinct, ← takenLabels,
      ← GuardedMultisetRewriting.labels_toFinset Prod.snd (List.Nodup.of_map Prod.fst takenNodup)]
    exact labels_mono part
  refine ⟨⟨enough, ?_, ?_, fun c h => (checks s two.bindings c).mp (passes c h)⟩, ?_⟩
  · intro a member
    rw [← readLabels] at member
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp member
    rw [← takenLabels, ← remainder distinct inTakes takenNodup]
    apply (GroundAtomEffects.mem_labels _ _).mpr
    refine ⟨y, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (inReads _ hy), ?_⟩, rfl⟩
    intro consumed
    apply apart y.1 (List.mem_map_of_mem hy)
    rw [takenIds]
    exact List.mem_map_of_mem (List.mem_toFinset.mp consumed)
  · intro e member
    simpa [agree, matcher, GroundAtomEffects.action, SubstitutionAction.Solves] using agrees e member
  · change (publish s receipt).values = _
    have law := values_publishWith s receipt (freshIds s receipt.made.length) (by simp [freshIds])
    rw [← publish_eq_publishWith, consumed,
      Multiset.coe_eq_coe.mpr ((taken_perm distinct xs inTakes takenNodup).map Prod.snd),
      takenLabels, made] at law
    apply add_right_cancel (b := (rule.take : Multiset T))
    rw [law, GroundAtomEffects.output, add_right_comm, tsub_add_cancel_of_le enough]

theorem firing_complete {rule : RuleInstance T} {s : Store T} (distinct : s.Distinct)
    (admitted : GroundAtomEffects.Admits rule s.values) :
    ∃ m : Match T Unit, (asRule rule, m) ∈ Derivation.firings (matcher T) [asRule rule] s := by
  let before : Configuration T (Nat × T) := ⟨[], s.occurrences.toFinset⟩
  have present : labels Prod.snd before.present = s.values := store_labels _ distinct
  obtain ⟨picked, valid⟩ := GroundAtomEffects.valid_of_admits Prod.snd before rule
    ⟨(), by simp [before]⟩ (fun used a => IndexedOccurrences.supply used a) (present.symm ▸ admitted)
  have takeInside : ∀ x ∈ picked.taken, x ∈ s.occurrences :=
    fun x here => List.mem_toFinset.mp (valid.occurrences.taken_subset (List.mem_toFinset.mpr here))
  have readInside : ∀ x ∈ picked.read, x ∈ s.occurrences :=
    fun x here => List.mem_toFinset.mp (valid.occurrences.kept_subset (List.mem_toFinset.mpr here))
  obtain ⟨⟨⟩, solved⟩ := valid.consistent
  obtain ⟨_, takePremises, readPremises, _⟩ := Selection.models_problem _ valid solved
  let start := Match.start (matcher T)
  obtain ⟨one, take⟩ := (semantics T).attemptAll_take_complete rule.take start picked.taken ()
    (by exact valid.take_distinct.map_on (fun x hx y hy equal =>
      List.inj_on_of_nodup_map distinct (takeInside x hx) (takeInside y hy) equal))
    (by simp [start, Match.start]) rfl takePremises
  have isTaken : one.taken = picked.taken.map Prod.fst := (attemptAll_take _ _ _ _ take).1
  have apart : ∀ o ∈ picked.read.map Prod.fst, o ∉ one.taken := by
    intro o read taken
    rw [isTaken] at taken
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp read
    obtain ⟨y, hy, same⟩ := List.mem_map.mp taken
    have equal := List.inj_on_of_nodup_map distinct (takeInside y hy) (readInside x hx) same
    subst y
    exact Finset.disjoint_left.mp valid.occurrences.apart (List.mem_toFinset.mpr hy) (List.mem_toFinset.mpr hx)
  obtain ⟨two, read⟩ := (semantics T).attemptAll_read_complete rule.read one picked.read () apart
    (Subsingleton.elim _ _) readPremises
  let m := Match.record two [] rule.produce
  refine ⟨m, (Derivation.mem_firings _ s _ m).mpr ⟨List.mem_singleton_self _, (Derivation.mem_solve_goals s _ m).mpr
    ⟨picked.taken, picked.read, one, two, takeInside, readInside, take, read, ?_⟩⟩⟩
  apply (applyAll_determinates_iff s (asRule rule) two m).mpr
  refine ⟨?_, fun c hc => (checks s two.bindings c).mpr (admitted.checks c hc), [], rule.produce, .nil, ?_, rfl⟩
  · intro e member
    simpa [agree, matcher, GroundAtomEffects.action, SubstitutionAction.Solves] using admitted.tells e member
  · change List.Forall₂ (fun t w : T => some t = some w) rule.produce rule.produce
    induction rule.produce with
    | nil => exact .nil
    | cons a tail ih => exact .cons rfl ih

/-- Firing the closed rule with the shared machine is exactly its
occurrence-multiset effect. The resulting machine store is well formed. -/
theorem fires_exact {rule : RuleInstance T} {s : Store T} (valid : s.WellFormed)
    (out : Multiset T) :
    (∃ next, Fires (matcher T) (answers T) (program rule) s next ∧
      next.WellFormed ∧ next.values = out) ↔
      GroundAtomEffects.Admits rule s.values ∧ out = GroundAtomEffects.output rule s.values := by
  have iffFire (next : Store T) :
      Fires (matcher T) (answers T) (program rule) s next ↔
      ∃ m, (asRule rule, m) ∈ Derivation.firings (matcher T) [asRule rule] s ∧ next = publish s m := by
    rw [Conditions.fires_iff]
    change (∃ f ∈ Conditions.firings (matcher T) (answers T) ([asRule rule].map plain) s,
      next = publish s f.2.base) ↔ _
    rw [Conditions.firings_plain]
    simp only [List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨⟨r, m⟩, found, rfl⟩
      have same : r = asRule rule := List.mem_singleton.mp ((Derivation.mem_firings _ s _ m).mp found).1
      exact ⟨m, same ▸ found, rfl⟩
    · rintro ⟨m, found, rfl⟩
      exact ⟨(asRule rule, m), found, rfl⟩
  constructor
  · rintro ⟨next, step, _, values⟩
    obtain ⟨m, found, rfl⟩ := (iffFire next).mp step
    obtain ⟨allowed, exactValues⟩ := firing_sound valid.1 found
    exact ⟨allowed, values.symm.trans exactValues⟩
  · rintro ⟨allowed, rfl⟩
    obtain ⟨m, found⟩ := firing_complete valid.1 allowed
    exact ⟨_, (iffFire _).mpr ⟨m, found, rfl⟩, publish_wellFormed valid m, (firing_sound valid.1 found).2⟩

end Mettapedia.Machines.TIsa.Derivation.Conditions.GroundAtomFiring
