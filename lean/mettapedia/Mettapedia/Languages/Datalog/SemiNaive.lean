module

public import Mettapedia.Languages.Datalog.ClosureCompletion
public import Mettapedia.Languages.Datalog.SpaceOutput
public import Mettapedia.Machines.BoundedPositiveClosure
public import Mettapedia.Machines.DeltaWindows

/-!
# Positive Datalog as propagation over fact sets

A positive source firing is eligible when all its premises are present.
The complete finite grounding below specifies the eligible instances. An
indexed implementation can construct them on demand. Only the fact set is
observed. A key, proof history or order observer requires more information.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Datalog.Propagation

open Mettapedia.Logic
open Mettapedia.Machines.RecursiveInsert.SemiNaive
open Closure (firings factUniverse)

/-- A read of the same fact twice may use a single occurrence. -/
def rule (f : Closure.Firing) : LP.PropRule GroundFact :=
  ⟨f.1.positivePremises.toFinset, f.2⟩

/-- The order chosen for the finite reference grounding has no bearing on
membership. The executable step below uses the current list of facts. -/
noncomputable def rules (policy : Comparisons.Policy) (p : Program) (seeds : List GroundFact) :
    LP.PropProgram GroundFact :=
  ((firings policy p (factUniverse p seeds).toList).map rule).toFinset

/-- Looking up instances over the live snapshot gives exactly the enabled
part of the finite grounding. In particular, grounding on a larger vocabulary
cannot enable a rule whose premises are missing here. -/
theorem fired_iff (policy : Comparisons.Policy) (p : Program) (seeds known : List GroundFact)
    (bounded : known.toFinset ⊆ factUniverse p seeds) (fact : GroundFact) :
    fact ∈ LP.fired (rules policy p seeds) known.toFinset ↔
      ∃ key, (key, fact) ∈ firings policy p known := by
  rw [LP.mem_fired_iff]
  constructor
  · rintro ⟨_, member, enabled, rfl⟩
    obtain ⟨⟨k, head⟩, included, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have auth := (Closure.mem_firings_iff policy p _ k head).mp included
    have localAuth := Closure.authorized_on_premises _ _ _ _ auth
    refine ⟨k, (Closure.mem_firings_iff _ _ _ _ _).mpr ?_⟩
    exact Closure.authorized_mono policy p _ known
      (fun _ h => List.mem_toFinset.mp (enabled (List.mem_toFinset.mpr h))) _ localAuth
  · rintro ⟨k, included⟩
    have whole := Closure.firings_mono _ _ known (factUniverse p seeds).toList
      (fun _ h => Finset.mem_toList.mpr (bounded (List.mem_toFinset.mpr h))) _ included
    refine ⟨rule (k, fact), List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, whole, rfl⟩), ?_, rfl⟩
    intro x h
    have auth := (Closure.mem_firings_iff policy p known k fact).mp included
    exact List.mem_toFinset.mpr
      (Closure.source_firing_premises auth x (List.mem_toFinset.mp h))

/-- Use only the current snapshot and its delta. No enumeration of the
active-domain product or of all possible facts is required. -/
def liveHeads (policy : Comparisons.Policy) (p : Program) (known : List GroundFact)
    (delta : Finset GroundFact) : Finset GroundFact :=
  (((firings policy p known).filter fun f => decide (hot (rule f) delta)).map Prod.snd).toFinset

/-- An eligible head is exactly a ground firing with a premise in the
delta, or a fact with no premises. This also covers repeated premises. -/
theorem liveHeads_exact (policy : Comparisons.Policy) (p : Program) (seeds known : List GroundFact)
    (bounded : known.toFinset ⊆ factUniverse p seeds) (delta : Finset GroundFact) :
    liveHeads policy p known delta =
      heads (rules policy p seeds) ⟨known.toFinset, delta⟩ := by
  ext fact
  rw [mem_heads]
  simp only [liveHeads, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, y⟩, ⟨member, recent⟩, rfl⟩
    have whole := Closure.firings_mono _ _ known (factUniverse p seeds).toList
      (fun _ h => Finset.mem_toList.mpr (bounded (List.mem_toFinset.mpr h))) _ member
    refine ⟨rule (k, y), List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, whole, rfl⟩), ?_, recent, rfl⟩
    intro x h
    exact List.mem_toFinset.mpr (Closure.source_firing_premises
      ((Closure.mem_firings_iff policy p known k y).mp member) x (List.mem_toFinset.mp h))
  · rintro ⟨_, member, enabled, recent, rfl⟩
    obtain ⟨⟨k, head⟩, included, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have auth := (Closure.mem_firings_iff policy p _ k head).mp included
    have localAuth := Closure.authorized_on_premises _ _ _ _ auth
    refine ⟨(k, head), ⟨(Closure.mem_firings_iff _ _ _ _ _).mpr ?_, recent⟩, rfl⟩
    exact Closure.authorized_mono policy p _ known
      (fun _ h => List.mem_toFinset.mp (enabled (List.mem_toFinset.mpr h))) _ localAuth

/-- Attribute a ground match to its first new premise in the written order.
The remaining probes can run in any order. Keep the contributing instances
until the final set projection. -/
def windowedHeads (policy : Comparisons.Policy) (p : Program) (known : List GroundFact)
    (delta : Finset GroundFact) : Finset GroundFact :=
  (((firings policy p known).filter fun f =>
    visits ⟨known.toFinset, delta⟩ f.1.positivePremises == 1).map Prod.snd).toFinset

/-- The disjoint occurrence windows used by the join admit exactly the
enabled heads of a semi-naive round, including repeated reads and seeds. -/
theorem windowedHeads_exact (policy : Comparisons.Policy) (p : Program)
    (seeds known : List GroundFact) (bounded : known.toFinset ⊆ factUniverse p seeds)
    (delta : Finset GroundFact) (within : delta ⊆ known.toFinset) :
    windowedHeads policy p known delta =
      heads (rules policy p seeds) ⟨known.toFinset, delta⟩ := by
  rw [← liveHeads_exact policy p seeds known bounded]
  unfold windowedHeads liveHeads
  have same : ∀ f ∈ firings policy p known,
      (visits ⟨known.toFinset, delta⟩ f.1.positivePremises == 1) =
        decide (hot (rule f) delta) := by
    rintro ⟨key, fact⟩ member
    have auth := (Closure.mem_firings_iff policy p known key fact).mp member
    have enabled : (rule (key, fact)).premises ⊆ known.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (Closure.source_firing_premises auth x (List.mem_toFinset.mp hx))
    rw [visits_exact _ _ within (rule (key, fact)) rfl enabled]
    by_cases active : hot (rule (key, fact)) delta <;> simp [active]
  rw [List.filter_congr same]

/-- Each observation includes the initial facts and all conclusions up to
this many rounds. Proof multiplicities are internal to the source run. -/
theorem prefix_exact (policy : Comparisons.Policy) (p : Program)
    (seeds : List GroundFact) (n : Nat) :
    (rounds (rules policy p seeds) seeds.toFinset n).known =
      (Closure.run policy p n (Closure.initial seeds)).facts.toFinset := by
  induction n with
  | zero =>
    ext x
    simp [rounds, Closure.run, Closure.initial]
  | succ n ih =>
    rw [rounds, round_known _ _ (rounds_invariant _ _ _), ih, Closure.run_succ]
    ext x
    rw [LP.step, Finset.mem_union, fired_iff _ _ _ _ (Closure.run_facts_bounded _ _ _ _) x,
        List.mem_toFinset, List.mem_toFinset, Closure.mem_step_facts]

/-- Stop as soon as the fact set is stable, even if a new proof of an
already known fact would still be found. -/
theorem settled_exact (policy : Comparisons.Policy) (p : Program) (seeds : List GroundFact)
    (n : Nat) (stable : (rounds (rules policy p seeds) seeds.toFinset (n + 1)).known =
                          (rounds (rules policy p seeds) seeds.toFinset n).known)
    (x : GroundFact) :
    x ∈ (rounds (rules policy p seeds) seeds.toFinset n).known ↔
      Closure.Derives policy p seeds x := by
  rw [prefix_exact, prefix_exact, Closure.run_succ] at stable
  rw [prefix_exact, List.mem_toFinset]
  apply Closure.settled_facts_exact
  apply (Closure.factsComplete_iff ..).mpr
  intro fact
  simpa only [List.mem_toFinset] using (Finset.ext_iff.mp stable fact)

theorem bounded_exact (policy : Comparisons.Policy) (p : Program) (seeds : List GroundFact)
    (x : GroundFact) :
    x ∈ (rounds (rules policy p seeds) seeds.toFinset (factUniverse p seeds).card).known ↔
      Closure.Derives policy p seeds x := by
  rw [prefix_exact, List.mem_toFinset]
  exact Closure.settled_facts_exact _ _ _ _ (Closure.factClosure_by_bound policy p seeds) x

section FactInitialization

variable {α : Type} [DecidableEq α]

def withAxioms (P : LP.PropProgram α) (seeds : Finset α) : Finset α :=
  seeds ∪ LP.fired P ∅

def dependentRules (P : LP.PropProgram α) : LP.PropProgram α :=
  P.filter fun r => r.premises.Nonempty

/-- After inserting the axioms, reconsidering an empty-premise rule can
only rediscover its head. -/
theorem dependent_step (P : LP.PropProgram α) (known : Finset α)
    (seeded : LP.fired P ∅ ⊆ known) :
    LP.step (dependentRules P) known = LP.step P known := by
  ext x
  simp only [LP.step, Finset.mem_union, LP.mem_fired_iff, dependentRules, Finset.mem_filter]
  constructor
  · rintro (old | ⟨r, ⟨present, _⟩, enabled, produced⟩)
    · exact Or.inl old
    · exact Or.inr ⟨r, present, enabled, produced⟩
  · rintro (old | ⟨r, present, enabled, produced⟩)
    · exact Or.inl old
    · by_cases used : r.premises.Nonempty
      · exact Or.inr ⟨r, ⟨present, used⟩, enabled, produced⟩
      · refine Or.inl (seeded ((LP.mem_fired_iff ..).mpr ⟨r, present, ?_, produced⟩))
        rw [Finset.not_nonempty_iff_eq_empty.mp used]

/-- Fusing empty-premise rules into the initial store can save one round.
No intermediate state can jump over a second round. -/
theorem fused_bounds (P : LP.PropProgram α) (seeds : Finset α) (n : Nat) :
    let actual := (rounds (dependentRules P) (withAxioms P seeds) n).known
    LP.iterate P seeds n ⊆ actual ∧ actual ⊆ LP.iterate P seeds (n+1) := by
  dsimp only
  rw [rounds_eq_iterate]
  induction n with
  | zero =>
    simp only [LP.iterate, withAxioms]
    refine ⟨Finset.subset_union_left, Finset.union_subset (LP.step_inflationary ..) ?_⟩
    exact Finset.Subset.trans Finset.subset_union_right
      (LP.step_monotone P (Finset.empty_subset seeds) : LP.step P ∅ ⊆ LP.step P seeds)
  | succ n ih =>
    have initial : LP.fired P ∅ ⊆ withAxioms P seeds := Finset.subset_union_right
    have seeded := Finset.Subset.trans initial
      (LP.iterate_mono (dependentRules P) (withAxioms P seeds) (Nat.zero_le n))
    change LP.step P (LP.iterate P seeds n) ⊆
        LP.step (dependentRules P) (LP.iterate (dependentRules P) (withAxioms P seeds) n) ∧
        LP.step (dependentRules P) (LP.iterate (dependentRules P) (withAxioms P seeds) n) ⊆
        LP.step P (LP.iterate P seeds (n + 1))
    rw [dependent_step P _ seeded]
    exact ⟨LP.step_monotone _ ih.1, LP.step_monotone _ ih.2⟩

/-- The empty delta check is an observation of a whole round.
A pause before that check cannot justify publishing a negative answer. -/
theorem stable_contains_all (P : LP.PropProgram α) (seeds : Finset α)
    (known : Finset α) (initial : seeds ⊆ known) (stable : LP.step P known = known)
    (n : Nat) : LP.iterate P seeds n ⊆ known := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [LP.iterate]
    exact (LP.step_monotone _ ih).trans (le_of_eq stable)

end FactInitialization

/-- The window join may skip the empty-premise instances after seeding.
Its results for both the retained store and the next frontier are exact at
every cut. Any list enumerating the current store suffices. -/
theorem windowed_step (policy : Comparisons.Policy) (p : Program)
    (seeds known : List GroundFact) (n : Nat) :
    let P := rules policy p seeds
    let plan := dependentRules P
    let initial := withAxioms P seeds.toFinset
    let current := rounds plan initial n
    known.toFinset = current.known →
      let added := windowedHeads policy p known current.delta \ known.toFinset
      rounds plan initial (n + 1) = ⟨known.toFinset ∪ added, added⟩ := by
  intro P plan initial current presents
  have inv : Invariant plan current := rounds_invariant ..
  have bounded : known.toFinset ⊆ factUniverse p seeds := by
    rw [presents]
    refine Finset.Subset.trans (fused_bounds P seeds.toFinset n).2 ?_
    unfold P
    rw [← rounds_eq_iterate, prefix_exact]
    exact Closure.run_facts_bounded ..
  have seeded : LP.fired P ∅ ⊆ current.known := by
    unfold current
    rw [rounds_eq_iterate]
    exact Finset.Subset.trans Finset.subset_union_right
      (LP.iterate_mono plan initial (Nat.zero_le n))
  have same : heads plan current \ current.known = heads P current \ current.known := by
    ext x
    simp only [Finset.mem_sdiff, mem_heads, plan, dependentRules, Finset.mem_filter]
    constructor
    · rintro ⟨⟨r, ⟨included, _⟩, enabled, recent, produced⟩, new⟩
      exact ⟨⟨r, included, enabled, recent, produced⟩, new⟩
    · rintro ⟨⟨r, included, enabled, recent, produced⟩, new⟩
      refine ⟨⟨r, ⟨included, ?_⟩, enabled, recent, produced⟩, new⟩
      by_contra empty
      apply new
      apply seeded
      refine (LP.mem_fired_iff ..).mpr ⟨r, included, ?_, produced⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp empty]
  have within : current.delta ⊆ known.toFinset := presents.symm ▸ inv.delta_known
  rw [windowedHeads_exact _ _ _ _ bounded _ within, presents]
  change round plan current = _
  unfold round
  rw [same]

theorem fused_settled_exact (policy : Comparisons.Policy) (p : Program)
    (seeds : List GroundFact) (n : Nat) (x : GroundFact) :
    let P := rules policy p seeds
    let current := rounds (dependentRules P) (withAxioms P seeds.toFinset) n
    (round (dependentRules P) current).known = current.known →
      (x ∈ current.known ↔ Closure.Derives policy p seeds x) := by
  intro P current stable
  have inv : Invariant (dependentRules P) current := rounds_invariant _ _ _
  rw [round_known _ _ inv] at stable
  have seeded : withAxioms P seeds.toFinset ⊆ current.known := by
    unfold current
    rw [rounds_eq_iterate]
    exact LP.iterate_mono _ _ (Nat.zero_le n)
  rw [dependent_step P _ (Finset.Subset.trans Finset.subset_union_right seeded)] at stable
  constructor
  · intro h
    have prefixFacts := (fused_bounds P seeds.toFinset n).2 h
    rw [← rounds_eq_iterate] at prefixFacts
    unfold P at prefixFacts
    rw [prefix_exact, List.mem_toFinset] at prefixFacts
    exact (Closure.run_initial_sound _ _ _ _).1 _ prefixFacts
  · intro derived
    have exactBound := (bounded_exact policy p seeds x).mpr derived
    rw [rounds_eq_iterate] at exactBound
    exact stable_contains_all P seeds.toFinset current.known
      (Finset.Subset.trans Finset.subset_union_left seeded) stable _ exactBound

/-- A new fact may be required twice, once in each of two reads. -/
theorem repeated_read (x y : GroundFact) :
    y ∈ (rounds {rule (⟨0, [], [x, x]⟩, y)} {x} 1).known := by
  rw [rounds_eq_iterate, LP.iterate, LP.iterate, LP.step]
  apply Finset.mem_union_right
  exact (LP.mem_fired_iff ..).mpr ⟨_, Finset.mem_singleton_self _, by simp [rule], rfl⟩

/-- The same optimization loses source identities if they are observed. -/
theorem two_firings_one_rule (x y : GroundFact) :
    ∃ a b : Closure.Firing, a.1 ≠ b.1 ∧ rule a = rule b ∧ (rule a).head = y ∧
      (rule a).premises = {x} := by
  exact ⟨(⟨0, [], [x]⟩, y), (⟨1, [], [x]⟩, y), by simp, rfl, rfl, by simp [rule]⟩

section Publication

open Mettapedia.Machines.SetOutputPublication

variable {α : Type*} [DecidableEq α]

/-- Restrict to the requested relations and map their rows into the observer's
domain. This map can identify values and can rename two relations alike. -/
noncomputable def projected (p : Program) (observe : GroundFact → α)
    (facts : Finset GroundFact) : Finset α :=
  ((SpaceOutput.select p facts.toList).map observe).toFinset

/-- Only the image of the completed set is observable. No injectivity of
the output vocabulary or of the relation names is required. -/
theorem projected_exact (policy : Comparisons.Policy) (p : Program)
    (seeds : List GroundFact) (n : Nat) (observe : GroundFact → α) (y : α) :
    let P := rules policy p seeds
    let current := rounds (dependentRules P) (withAxioms P seeds.toFinset) n
    (round (dependentRules P) current).known = current.known →
      (y ∈ projected p observe current.known ↔
       ∃ x, Closure.Derives policy p seeds x ∧ x.relation ∈ SpaceOutput.relations p ∧ observe x = y) := by
  intro P current stable
  simp only [projected, List.mem_toFinset, List.mem_map, SpaceOutput.mem_select, Finset.mem_toList]
  constructor
  · rintro ⟨x, ⟨present, visible⟩, rfl⟩
    exact ⟨x, (fused_settled_exact policy p seeds n x stable).mp present, visible, rfl⟩
  · rintro ⟨x, proof, visible, rfl⟩
    exact ⟨x, ⟨(fused_settled_exact policy p seeds n x stable).mpr proof, visible⟩, rfl⟩

private theorem published_once (dest rows : List α) (y : α)
    (absent : y ∉ dest) (found : y ∈ rows) : (publish dest rows).count y = 1 := by
  induction rows generalizing dest with
  | nil => simp at found
  | cons z rest ih =>
    rw [publish]
    by_cases same : y = z
    · subst z
      rw [publish_existing_count _ _ _ ((mem_insertFresh _ _ _).mpr (Or.inr rfl))]
      simp [insertFresh, absent, List.count_eq_zero_of_not_mem absent]
    · apply ih
      · simp [absent, same]
      · simpa [same] using found

/-- Splitting publication at any point preserves all previous occurrences
and adds precisely one copy of each newly observed fact. The output list
can have any order that enumerates the projected set. -/
theorem resumed_publication_exact (policy : Comparisons.Policy) (p : Program)
    (seeds : List GroundFact) (n : Nat) (observe : GroundFact → α)
    (dest rows : List α) (first second : Nat) (y : α) :
    let P := rules policy p seeds
    let current := rounds (dependentRules P) (withAxioms P seeds.toFinset) n
    let final := advance second (advance first ⟨dest, rows⟩)
    (round (dependentRules P) current).known = current.known →
    rows.toFinset = projected p observe current.known →
    first + second = rows.length →
    final.pending = [] ∧
    (y ∈ final.store ↔ y ∈ dest ∨
      ∃ x, Closure.Derives policy p seeds x ∧ x.relation ∈ SpaceOutput.relations p ∧ observe x = y) ∧
    (y ∈ dest → final.store.count y = dest.count y) ∧
    (y ∉ dest → y ∈ final.store → final.store.count y = 1) := by
  intro P current final stable order split
  have reached : final = ⟨publish dest rows, []⟩ := by
    unfold final
    rw [← advance_add, split, advance_all]
  rw [reached]
  refine ⟨rfl, ?_, publish_existing_count _ _ _, ?_⟩
  · change y ∈ publish dest rows ↔ _
    have shown := projected_exact policy p seeds n observe y stable
    rw [← order, List.mem_toFinset] at shown
    rw [mem_publish, shown]
  · intro absent found
    exact published_once dest rows y absent (((mem_publish _ _ _).mp found).resolve_left absent)

open Mettapedia.Machines.BoundedPositiveClosure

/-- After any pause, use the still missing conclusions as a bound
and one inspection for closure. A second pause during delivery leaves
exactly the remaining rows to publish. Neither phase needs an a priori
bound on the ambient type of facts or on the number of proofs. -/
theorem finish_from_prefix (policy : Comparisons.Policy) (p : Program)
    (seeds : List GroundFact) (used cut : Nat) (observe : GroundFact → α)
    (dest : List α) (y : α) :
    let P := rules policy p seeds
    let plan := dependentRules P
    let initial := withAxioms P seeds.toFinset
    let saved := rounds plan initial used
    let extra := (remainingHeads plan saved.known).card
    let done := (round plan)^[extra + 1] saved
    let rows := (projected p observe done.known).toList
    let sent := min cut rows.length
    let final := advance (rows.length - sent) (advance sent ⟨dest, rows⟩)
    done.delta = ∅ ∧ final.pending = [] ∧
    (y ∈ final.store ↔ y ∈ dest ∨
      ∃ x, Closure.Derives policy p seeds x ∧ x.relation ∈ SpaceOutput.relations p ∧ observe x = y) ∧
    (y ∈ dest → final.store.count y = dest.count y) ∧
    (y ∉ dest → y ∈ final.store → final.store.count y = 1) := by
  intro P plan initial saved extra done rows sent final
  obtain ⟨empty, unchanged⟩ := resumed_delta_bound plan initial used
  have reached : done = round plan (rounds plan initial (used + extra)) := by
    unfold done saved
    rw [Function.iterate_succ_apply', resume_rounds]
  change (round plan ((round plan)^[extra] saved)).known = _ at unchanged
  have same := resume_rounds plan initial used extra
  change (round plan)^[extra] saved = _ at same
  rw [same] at unchanged empty
  refine ⟨reached ▸ empty, ?_⟩
  have cover : rows.toFinset = projected p observe (rounds plan initial (used + extra)).known := by
    unfold rows
    rw [Finset.toList_toFinset, reached, unchanged]
  exact resumed_publication_exact policy p seeds (used + extra) observe dest rows sent
    (rows.length - sent) y unchanged cover (Nat.add_sub_of_le (Nat.min_le_right ..))


/-- Set formation before a change of vocabulary is insufficient. Here
two different exported ground facts become the very same visible value. -/
theorem merged_heads :
    let left : GroundFact := ⟨["Left"], [.symbol "a"]⟩
    let right : GroundFact := ⟨["Right"], [.symbol "a"]⟩
    let p : Program := ⟨[.output ["Left"], .output ["Right"]]⟩
    let inputs := [left, right]
    inputs.Nodup ∧ ((SpaceOutput.select p inputs).map GroundFact.values).length = 2 ∧
      ((SpaceOutput.select p inputs).map GroundFact.values).toFinset.card = 1 := by
  decide +kernel

end Publication

#print axioms finish_from_prefix
#print axioms projected_exact
#print axioms resumed_publication_exact
#print axioms merged_heads

#print axioms fired_iff
#print axioms liveHeads_exact
#print axioms windowedHeads_exact
#print axioms prefix_exact
#print axioms settled_exact
#print axioms bounded_exact
#print axioms fused_bounds
#print axioms windowed_step
#print axioms fused_settled_exact
#print axioms repeated_read
#print axioms two_firings_one_rule

end Mettapedia.Languages.Datalog.Propagation
