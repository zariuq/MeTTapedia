module

public import Mettapedia.Languages.ProcessCalculi.OccurrenceCommits.Independence
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Commits
public import Mettapedia.GSLT.Causality.DiscreteDoublePushout

/-!
# Value queries and parallel independence for occurrence commits

The store and identity-query laws are in `OccurrenceCommits.Independence`.

## Predicate queries by identity and by value

A predicate query here observes the identities of the occurrences in its region: it is the query
that a per-region epoch validates. A query of the region's **labels** only
(`PredicateQuery.HoldsValue`) observes less. Its exact spoiling relation compares the labels a
commit takes from the region with the labels it makes there (`holdsValue_fire_iff`): a commit that
replaces a cell by an equal value leaves a value query valid and spoils an identity query
(`Controls.same_value_replace`). The identity relation is therefore a sound, conservative
approximation of the value relation; `Waves` shows that only the identity relation is decided pair
by pair.

## The double-pushout bridge

For commits without predicate queries, independence is the parallel independence of double-pushout
rewriting (`independent_iff_dpo`), so the counting theorem
`ResourceInteraction.System.concurrent_iff_exists_independent` reads: two rule instances are
concurrent at a bag exactly when some pair of their commits is independent. The bags of labels
are the same in both models (`labels_eq_system_labels`).

## Controls

A reader and a taker of one token (`Controls.reader_taker`): the reader first runs both, the
taker first blocks the reader. Two takers clash (`Controls.takers_clash`). Two readers are
independent (`Controls.readers_independent`). An absence read is spoiled by a commit that makes
inside its region (`Controls.maker_spoils_absence`), and not by a commit that takes outside it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

universe u v

variable {O : Type u} [DecidableEq O] {R : Type v}

/-! ## Predicate queries by value -/

/-- A predicate query of the region's labels: the bag of labels in the region equals `bag`. -/
def PredicateQuery.HoldsValue (label : O → R) (store : Finset O) (region : R → Bool)
    (bag : Multiset R) : Prop :=
  labels label (regionOf label store region) = bag

theorem regionOf_fire (label : O → R) (store : Finset O) (d : Commit O R) (region : R → Bool) :
    regionOf label (fire store d) region =
      (regionOf label store region \ regionOf label d.taken region) ∪ regionOf label d.made region := by
  ext o
  simp only [mem_regionOf, mem_fire, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨inStore, notTaken⟩ | made, inRegion⟩
    · exact Or.inl ⟨⟨inStore, inRegion⟩, fun ⟨taken, _⟩ => notTaken taken⟩
    · exact Or.inr ⟨made, inRegion⟩
  · rintro (⟨⟨inStore, inRegion⟩, notTaken⟩ | ⟨made, inRegion⟩)
    · exact ⟨Or.inl ⟨inStore, fun taken => notTaken ⟨taken, inRegion⟩⟩, inRegion⟩
    · exact ⟨Or.inr made, inRegion⟩

/-- **Exactness of the value relation.** A value query that holds before `d` holds after it exactly
when `d` takes from the region the same bag of labels that it makes there. -/
theorem holdsValue_fire_iff [DecidableEq R] {label : O → R} {store : Finset O} {d : Commit O R}
    (takenInStore : d.taken ⊆ store) (fresh : Disjoint d.made store) {region : R → Bool}
    {bag : Multiset R} (holds : PredicateQuery.HoldsValue label store region bag) :
    PredicateQuery.HoldsValue label (fire store d) region bag ↔
      labels label (regionOf label d.taken region) = labels label (regionOf label d.made region) := by
  unfold PredicateQuery.HoldsValue at holds ⊢
  have takenSub : regionOf label d.taken region ⊆ regionOf label store region := fun o member => by
    obtain ⟨taken, inRegion⟩ := mem_regionOf.mp member
    exact mem_regionOf.mpr ⟨takenInStore taken, inRegion⟩
  have apart : Disjoint (regionOf label store region \ regionOf label d.taken region)
      (regionOf label d.made region) := by
    refine Finset.disjoint_left.mpr fun o left right => ?_
    exact Finset.disjoint_left.mp fresh (mem_regionOf.mp right).1
      (mem_regionOf.mp (Finset.mem_sdiff.mp left).1).1
  rw [regionOf_fire, labels_union_of_disjoint label apart, labels_sdiff_of_subset label takenSub, holds]
  have le : labels label (regionOf label d.taken region) ≤ bag := by
    rw [← holds]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr takenSub)
  constructor
  · intro equal
    have := congrArg (· + labels label (regionOf label d.taken region)) equal
    rw [add_right_comm, tsub_add_cancel_of_le le] at this
    exact (add_left_cancel this).symm
  · intro equal
    rw [← equal, tsub_add_cancel_of_le le]

/-! ## The double-pushout bridge -/

section Bridge

open Mettapedia.GSLT.Causality.ResourceInteraction

variable {Sys : System R} {label : O → R} {state : Finset O}

omit [DecidableEq O] in
/-- The bag of labels of a set of occurrences is the one of the double-pushout model, so
`labels_mono` and `System.labels_mono` are one law. -/
theorem labels_eq_system_labels (label : O → R) (X : Finset O) :
    labels label X = System.labels label X := rfl

/-- A commit whose labels are an instance's consumption and reads is a double-pushout match of
that instance. -/
def Enabled.toMatch {c : Commit O R} (enabled : Enabled label state c) {site : Sys.Site}
    {i : Sys.Instance site} (takenLabels : labels label c.taken = Sys.consume i)
    (keptLabels : labels label c.kept = Sys.read i) : Sys.Match label state i where
  taken := c.taken
  kept := c.kept
  taken_sub := enabled.taken_subset
  kept_sub := enabled.kept_subset
  taken_labels := takenLabels
  kept_labels := keptLabels
  identification := enabled.apart

/-- **For positive commits, independence is double-pushout parallel independence** (apart from the
choice of fresh identities, which double-pushout rewriting makes separately). -/
theorem independent_iff_dpo {c d : Commit O R} (positiveC : c.Positive) (positiveD : d.Positive)
    (enabledC : Enabled label state c) (enabledD : Enabled label state d) {site₁ site₂ : Sys.Site}
    {i : Sys.Instance site₁} {j : Sys.Instance site₂}
    (takenC : labels label c.taken = Sys.consume i) (keptC : labels label c.kept = Sys.read i)
    (takenD : labels label d.taken = Sys.consume j) (keptD : labels label d.kept = Sys.read j)
    (madeApart : Disjoint c.made d.made) :
    Independent label c d ↔
      System.Independent (enabledC.toMatch takenC keptC) (enabledD.toMatch takenD keptD) := by
  rw [System.independent_iff]
  rw [independent_iff_disjoint_of_positive positiveC positiveD]
  simp only [Enabled.toMatch, Commit.uses, madeApart, and_true]

end Bridge

/-! ## Controls -/

namespace Controls

open Atom

/-- Take the lock. -/
def lockTaker : Commit ℕ Atom := ⟨{1}, ∅, {9}, []⟩

/-- Make a second lock. -/
def lockMaker : Commit ℕ Atom := ⟨∅, ∅, {1}, []⟩

/-- A second reader of the token. -/
def reader₂ : Commit ℕ Atom := ⟨∅, {0}, {10}, []⟩

/-- A second taker of the token. -/
def taker₂ : Commit ℕ Atom := ⟨{0}, ∅, {11}, []⟩

theorem reader₂_enabled : Enabled label {0} reader₂ where
  taken_subset := by decide
  kept_subset := by decide
  apart := by decide
  fresh := by decide
  queries_hold := by simp [reader₂]

theorem taker₂_enabled : Enabled label {0} taker₂ where
  taken_subset := by decide
  kept_subset := by decide
  apart := by decide
  fresh := by decide
  queries_hold := by simp [taker₂]

/-- **A reader and a taker of one token**: the reader first runs both; the taker first blocks
the reader. -/
theorem reader_taker :
    Enabled label (fire {0} reader) taker ∧ ¬ Enabled label (fire {0} taker) reader :=
  spoils_blocks_one_order reader_enabled taker_enabled
    (by unfold Clash; simp [reader, taker])
    (Or.inl (by simp [taker, reader]))
    (by unfold Spoils WritesInto; simp [reader, taker])

/-- **Two takers of one token clash**: neither order runs both. -/
theorem takers_clash :
    ¬ Enabled label (fire {0} taker) taker₂ ∧ ¬ Enabled label (fire {0} taker₂) taker :=
  clash_blocks_both_orders taker_enabled taker₂_enabled (Or.inl (by simp [taker, taker₂]))

/-- **Two readers of one token are independent**, so both orders run, to one store. -/
theorem readers_independent : Independent label reader reader₂ := by
  rw [independent_iff_disjoint_of_positive] <;> first | rfl | decide

theorem lockMaker_enabled : Enabled label {0} lockMaker where
  taken_subset := by decide
  kept_subset := by decide
  apart := by decide
  fresh := by decide
  queries_hold := by simp [lockMaker]

/-- **A maker inside an absence region spoils the absence read**: making a lock first disables
"add unless locked"; the other order runs both. -/
theorem maker_spoils_absence :
    Enabled label (fire {0} unlessLocked) lockMaker ∧
      ¬ Enabled label (fire {0} lockMaker) unlessLocked :=
  spoils_blocks_one_order absence_holds_empty lockMaker_enabled
    (by unfold Clash; simp [unlessLocked, lockMaker])
    (Or.inr ⟨⟨isLock, ∅⟩, by simp [unlessLocked], 1, by simp [lockMaker], rfl⟩)
    (by unfold Spoils WritesInto; simp [unlessLocked, lockMaker])

/-- A commit that writes only outside the absence region does not spoil it: the absence read and
a reader of the token are independent. -/
theorem reader_and_absence_independent : Independent label reader unlessLocked := by
  refine ⟨by unfold Clash; simp [reader, unlessLocked], ?_, ?_⟩
  · unfold Spoils WritesInto
    simp [reader, unlessLocked, label, isLock]
  · unfold Spoils WritesInto
    simp [reader, unlessLocked]

/-! ### Identity queries are conservative: a same-value replacement -/

/-- The label of the cell control: occurrences `20` and `21` both hold the value `tok`. -/
def cellLabel : ℕ → Atom
  | 20 => tok
  | 21 => tok
  | _ => out

/-- The region of `tok`. -/
def isTok : Atom → Bool
  | tok => true
  | _ => false

/-- Replace occurrence `20` by a fresh occurrence `21` with the same value. -/
def sameValueReplace : Commit ℕ Atom := ⟨{20}, ∅, {21}, []⟩

/-- **A same-value replacement keeps the value query and breaks the identity query.** At the
store `{20}`, the region `tok` holds `{20}`; after the replacement its labels are unchanged (the
value query still holds), while its occurrences are `{21}` (the identity query, which an epoch
validates, fails). -/
theorem same_value_replace :
    PredicateQuery.HoldsValue cellLabel (fire {20} sameValueReplace) isTok {tok} ∧
      ¬ (⟨isTok, {20}⟩ : PredicateQuery ℕ Atom).Holds cellLabel (fire {20} sameValueReplace) := by
  constructor
  · unfold PredicateQuery.HoldsValue labels
    decide
  · decide

/-! ### Writing into a queried region, and spoiling -/

/-- **Positive control**: making a lock writes into the region of the lock-absence query. -/
theorem lockMaker_writesInto_unlessLocked : WritesInto label lockMaker unlessLocked := by
  unfold WritesInto; decide

/-- **Negative control**: the taker takes a token and makes an output, both outside the lock
region that `unlessLocked` queries. -/
theorem taker_not_writesInto_unlessLocked : ¬ WritesInto label taker unlessLocked := by
  unfold WritesInto; decide

/-- **Positive control, by a take**: the taker takes the token the reader keeps. -/
theorem taker_spoils_reader : Spoils label taker reader := by
  unfold Spoils WritesInto; decide

/-- **Positive control, by a write**: making a lock spoils the lock-absence query. -/
theorem lockMaker_spoils_unlessLocked : Spoils label lockMaker unlessLocked := by
  unfold Spoils WritesInto; decide

/-- **Negative control**: a second reader of the token takes nothing and makes an output; it takes
nothing the reader keeps and the reader has no predicate query to write into. -/
theorem reader₂_not_spoils_reader : ¬ Spoils label reader₂ reader := by
  unfold Spoils WritesInto; decide

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
