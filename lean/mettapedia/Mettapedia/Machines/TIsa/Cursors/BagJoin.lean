module

public import Mettapedia.Machines.TIsa.Cursors.AlternatingSearch

/-!
# The join of two bags, group by group

Two lists of keys are given, each entry with its position. Their join has one answer for every
two equal entries. `bagJoin` is this join as a seeker: a dependent sum over the keys that both
lists hold, and for each of these keys the product of its two groups, the positions at which
it stands in the first list and those in the second.

It is put together from `Seeker.inter` and `Seeker.sigma`, so what is proved of seekers holds
of it: a drain gives every answer once and in order (`Seeker.mem_drain`,
`Seeker.drain_pairwise`), and goes on after any answer from this answer alone
(`Seeker.drain_resume`).

* `mem_bagJoin`: the answers are the pairs of positions with equal entries.
* `card_bagJoin`: there are as many as the sum over the common keys of the product of the two
  multiplicities.
* `bagJoin_perm`: read off two lists of records by a key of each, the drain is, as a bag, the
  nested loop over the two lists: for every record of the first list, the records of the second
  with the same key.
* `drain_sigma`: the drain of any dependent sum is its nested loop, in this order.

None of this asks for an order of the two lists. If both ascend, the next answer is found from
the last one without looking back, and this is what a machine can do:

* `seek_same_row`: the second list goes on with the same key. The next answer pairs the same
  entry of the first list with the next one of the second.
* `seek_next_row`: it does not. The next answer belongs to the next entry of the first list
  whose key the second list has, and to the first place of this key there. `seek_no_row`: there
  is no such entry, and no answer is left.

Positive example: `Controls.two_by_three`: `[1, 1]` and `[1, 1, 1]` have six answers.
Negative example: `Controls.unsorted_row`: in `[1, 2, 1]` the group of 1 is not one block, and
the entry after the first 1 says nothing about the rest of the group.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open Step (Bound Seeker)

/-! ## Two facts about every seeker -/

section Seekers

variable {K : Type*} [LinearOrder K]

/-- The least admitted key is the answer. -/
theorem seek_eq_some (S : Seeker K) {b : Bound K} {z : K} (held : z ∈ S.keys) (admitted : b.admits z)
    (least : ∀ w ∈ S.keys, b.admits w → z ≤ w) : S.seek b = some z := by
  cases answer : S.seek b with
  | none => exact absurd admitted (S.seek_none b answer z held)
  | some x =>
    have sx := S.seek_some b x answer
    exact congrArg some (le_antisymm (sx.2.2 z held admitted) (least x sx.1 sx.2.1))

/-- Without an admitted key there is no answer. -/
theorem seek_eq_none (S : Seeker K) {b : Bound K} (nothing : ∀ w ∈ S.keys, ¬ b.admits w) : S.seek b = none := by
  cases answer : S.seek b with
  | none => rfl
  | some x => exact absurd (S.seek_some b x answer).2.1 (nothing x (S.seek_some b x answer).1)

/-- A drain from the front is the ascending list of the keys. -/
theorem drain_all_eq (S : Seeker K) {keys : List K} (ascends : keys.Pairwise (· < ·)) (same : keys.toFinset = S.keys) :
    S.drain .all = keys := by
  refine (S.drain_pairwise .all).eq_of_mem_iff ascends fun k => ?_
  rw [Seeker.mem_drain, ← same, List.mem_toFinset]
  exact and_iff_left trivial

/-- **The drain of a dependent sum is its nested loop**: for each key of the outer seeker, in
order, the drain of the inner one. -/
theorem drain_sigma {A B : Type*} [LinearOrder A] [LinearOrder B] (X : Seeker A) (Y : A → Seeker B) :
    (X.sigma Y).drain .all = (X.drain .all).flatMap fun a => ((Y a).drain .all).map fun b => toLex (a, b) := by
  refine ((X.sigma Y).drain_pairwise .all).eq_of_mem_iff (List.pairwise_flatMap.mpr ⟨fun a _ => ?_, ?_⟩) fun p => ?_
  · refine List.pairwise_map.mpr (((Y a).drain_pairwise .all).imp ?_)
    intro b c less
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, less⟩)
  · refine (X.drain_pairwise .all).imp fun less p first q second => ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp first
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp second
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl less)
  · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    rw [Seeker.mem_drain, Seeker.sigma_keys, Seeker.mem_sigmaKeys]
    simp only [Bound.admits_all, and_true, List.mem_flatMap, List.mem_map, Seeker.mem_drain]
    constructor
    · rintro ⟨outer, inner⟩
      exact ⟨a, outer, b, inner, rfl⟩
    · rintro ⟨a', outer, b', inner, same⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex.injective same)
      exact ⟨outer, inner⟩

end Seekers

/-! ## The join -/

section Join

variable {K : Type*} [LinearOrder K]

/-- The group of a key: the positions at which it stands. -/
def group (keys : List K) (k : K) : Seeker ℕ :=
  .ofFinset ((Finset.range keys.length).filter fun i => keys[i]? = some k)

theorem mem_group {keys : List K} {k : K} {i : ℕ} : i ∈ (group keys k).keys ↔ keys[i]? = some k := by
  rw [group, Seeker.ofFinset_keys, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun here => (List.getElem?_eq_some_iff.mp here).choose

/-- A group has as many positions as the key has occurrences. -/
theorem card_group (keys : List K) (k : K) : (group keys k).keys.card = keys.count k := by
  induction keys with
  | nil => rfl
  | cons a rest ih =>
    have split : (group (a :: rest) k).keys =
        (if a = k then {0} else ∅) ∪ (group rest k).keys.map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext i
      rw [mem_group, Finset.mem_union, Finset.mem_map]
      cases i with
      | zero => by_cases same : a = k <;> simp [same]
      | succ i =>
        rw [List.getElem?_cons_succ]
        by_cases same : a = k <;> simp [same, mem_group]
    have apart : Disjoint (if a = k then {0} else ∅ : Finset ℕ) ((group rest k).keys.map ⟨Nat.succ, Nat.succ_injective⟩) := by
      refine Finset.disjoint_left.mpr fun i first second => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp second
      split at first <;> simp at first
    rw [split, Finset.card_union_of_disjoint apart, Finset.card_map, ih, List.count_cons]
    by_cases same : a = k <;> simp [same, Nat.add_comm]

/-- The answer that pairs entry `i` of the first list with entry `j` of the second, both with
the key `k`. Answers are ordered by key, then by the first position, then by the second. -/
abbrev paired (k : K) (i j : ℕ) : K ×ₗ ℕ ×ₗ ℕ := toLex (k, toLex (i, j))

/-- **The join of two bags, group by group**: over the keys that both lists hold, the product of
the two groups. -/
def bagJoin (xs ys : List K) : Seeker (K ×ₗ ℕ ×ₗ ℕ) :=
  ((Seeker.ofFinset xs.toFinset).inter (.ofFinset ys.toFinset)).sigma fun k => (group xs k).sigma fun _ => group ys k

/-- **The answers are the pairs of equal entries.** -/
theorem mem_bagJoin {xs ys : List K} {k : K} {i j : ℕ} :
    paired k i j ∈ (bagJoin xs ys).keys ↔ xs[i]? = some k ∧ ys[j]? = some k := by
  rw [bagJoin, Seeker.sigma_keys, Seeker.mem_sigmaKeys, Seeker.sigma_keys, Seeker.mem_sigmaKeys, mem_group, mem_group,
    Seeker.inter_keys, Finset.mem_inter, Seeker.ofFinset_keys, Seeker.ofFinset_keys, List.mem_toFinset, List.mem_toFinset]
  exact ⟨fun held => held.2, fun held => ⟨⟨List.mem_of_getElem? held.1, List.mem_of_getElem? held.2⟩, held⟩⟩

/-- **How many answers there are**: for each common key the product of its two multiplicities. -/
theorem card_bagJoin (xs ys : List K) :
    (bagJoin xs ys).keys.card = ∑ k ∈ xs.toFinset ∩ ys.toFinset, xs.count k * ys.count k := by
  rw [bagJoin, Seeker.sigma_keys, Seeker.card_sigmaKeys]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Seeker.sigma_keys, Seeker.card_sigmaKeys, Finset.sum_const, card_group, card_group, smul_eq_mul]

/-- The two positions of an answer. -/
def positions (answer : K ×ₗ ℕ ×ₗ ℕ) : ℕ × ℕ := ofLex (ofLex answer).2

omit [LinearOrder K] in
@[simp] theorem positions_paired (k : K) (i j : ℕ) : positions (paired k i j) = (i, j) := rfl

/-- A list is read position by position. -/
private theorem flatMap_range {A B : Type*} (records : List A) (g : A → List B) :
    records.flatMap g = (List.range records.length).flatMap fun i => (records[i]?).elim [] g := by
  induction records with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih]
    rfl

private theorem filterMap_range {A B : Type*} (records : List A) (g : A → Option B) :
    records.filterMap g = (List.range records.length).filterMap fun i => (records[i]?).bind g := by
  induction records with
  | nil => rfl
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_cons, List.filterMap_map, ih]
    rfl

/-- The drain as pairs of positions, compared with the nested loop over the positions. -/
theorem drain_positions_perm (xs ys : List K) :
    (((bagJoin xs ys).drain .all).map positions).Perm
      ((List.range xs.length).flatMap fun i =>
        ((List.range ys.length).filter fun j => decide (xs[i]? = ys[j]?)).map fun j => (i, j)) := by
  have once : (((bagJoin xs ys).drain .all).map positions).Nodup := by
    refine List.Nodup.map_on ?_ (((bagJoin xs ys).drain_pairwise .all).imp ne_of_lt)
    intro p first q second same
    obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective p
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
    obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective q
    obtain ⟨⟨i', j'⟩, rfl⟩ := toLex.surjective s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (i, j) = (i', j') from same)
    have one := (mem_bagJoin.mp ((Seeker.mem_drain _ _ _).mp first).1).1
    have two := (mem_bagJoin.mp ((Seeker.mem_drain _ _ _).mp second).1).1
    rw [Option.some.inj (one.symm.trans two)]
  refine (List.perm_ext_iff_of_nodup once ?_).mpr fun p => ?_
  · refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · exact (List.nodup_range.filter _).map fun _ _ same => (Prod.mk.inj same).2
    · refine List.nodup_range.imp fun {i i'} other => ?_
      refine List.disjoint_left.mpr fun p first second => other ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
      obtain ⟨_, _, same⟩ := List.mem_map.mp second
      exact (Prod.mk.inj same).1.symm
  · obtain ⟨i, j⟩ := p
    simp only [List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq, Seeker.mem_drain,
      Bound.admits_all, and_true]
    constructor
    · rintro ⟨q, held, same⟩
      obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective q
      obtain ⟨⟨i', j'⟩, rfl⟩ := toLex.surjective r
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (i', j') = (i, j) from same)
      obtain ⟨first, second⟩ := mem_bagJoin.mp held
      exact ⟨i', (List.getElem?_eq_some_iff.mp first).choose, j', ⟨(List.getElem?_eq_some_iff.mp second).choose,
        first.trans second.symm⟩, rfl⟩
    · rintro ⟨i', inside, j', ⟨within, equal⟩, same⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have first := List.getElem?_eq_getElem inside
      exact ⟨paired xs[i'] i' j', mem_bagJoin.mpr ⟨first, equal ▸ first⟩, rfl⟩

/-- **The join of two lists of records, read off by a key of each.** As a bag, what a drain
yields is the nested loop: for every record of the first list, the records of the second with
the same key, each pair as often as it stands there. -/
theorem bagJoin_perm {A B C : Type*} (records : List A) (others : List B) (key : A → K) (key' : B → K)
    (f : A → B → C) :
    (((bagJoin (records.map key) (others.map key')).drain .all).filterMap fun answer =>
        (records[(positions answer).1]?).bind fun a => (others[(positions answer).2]?).map (f a)).Perm
      (records.flatMap fun a => (others.filter fun b => decide (key a = key' b)).map (f a)) := by
  have read := (drain_positions_perm (records.map key) (others.map key')).filterMap fun p : ℕ × ℕ =>
    (records[p.1]?).bind fun a => (others[p.2]?).map (f a)
  rw [List.filterMap_map] at read
  refine read.trans (List.Perm.of_eq ?_)
  rw [List.filterMap_flatMap, List.length_map, List.length_map]
  rw [flatMap_range records]
  refine List.flatMap_congr fun i inside => ?_
  have within := List.mem_range.mp inside
  have columns : (others.filter fun b => decide (key records[i] = key' b)).map (f records[i]) =
      others.filterMap fun b => if key records[i] = key' b then some (f records[i] b) else none := by
    rw [← List.filterMap_eq_map, List.filterMap_filter]
    simp
  rw [List.getElem?_eq_getElem within, Option.elim_some, columns, filterMap_range others, List.filterMap_map, List.filterMap_filter]
  refine List.filterMap_congr fun j here => ?_
  have reaches := List.mem_range.mp here
  simp [List.getElem?_eq_getElem within, List.getElem?_eq_getElem reaches]

theorem paired_lt {k l : K} {i j i' j' : ℕ} :
    paired k i j < paired l i' j' ↔ k < l ∨ k = l ∧ (i < i' ∨ i = i' ∧ j < j') := by
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]

theorem paired_le {k l : K} {i j i' j' : ℕ} :
    paired k i j ≤ paired l i' j' ↔ k < l ∨ k = l ∧ (i < i' ∨ i = i' ∧ j ≤ j') := by
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]

end Join

/-! ## The next answer in two ascending lists -/

section Sorted

variable {K : Type*} [LinearOrder K] {xs ys : List K}

/-- The answers that `b` still admits are those of the entries of the first list from position
`p` on. -/
def FromRow (xs ys : List K) (p : ℕ) (b : Bound (K ×ₗ ℕ ×ₗ ℕ)) : Prop :=
  ∀ k i j, xs[i]? = some k → ys[j]? = some k → (b.admits (paired k i j) ↔ p ≤ i)

private theorem le_of_ascends {keys : List K} (sorted : keys.Pairwise (· ≤ ·)) {i j : ℕ} {k l : K} (first : keys[i]? = some k)
    (second : keys[j]? = some l) (order : i ≤ j) : k ≤ l := by
  obtain ⟨iInside, rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨jInside, rfl⟩ := List.getElem?_eq_some_iff.mp second
  rcases order.eq_or_lt with rfl | earlier
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp sorted i j iInside jInside earlier

/-- **The second list goes on with the same key**: the next answer is in the same row. -/
theorem seek_same_row {k : K} {i j : ℕ} (here : xs[i]? = some k) (next : ys[j + 1]? = some k) :
    (bagJoin xs ys).seek (.gt (paired k i j)) = some (paired k i (j + 1)) := by
  refine seek_eq_some _ (mem_bagJoin.mpr ⟨here, next⟩) (paired_lt.mpr (.inr ⟨rfl, .inr ⟨rfl, Nat.lt_succ_self j⟩⟩))
    fun w _ later => ?_
  obtain ⟨⟨l, r⟩, rfl⟩ := toLex.surjective w
  obtain ⟨⟨i', j'⟩, rfl⟩ := toLex.surjective r
  rcases paired_lt.mp later with less | ⟨same, less | ⟨row, less⟩⟩
  · exact paired_le.mpr (.inl less)
  · exact paired_le.mpr (.inr ⟨same, .inl less⟩)
  · exact paired_le.mpr (.inr ⟨same, .inr ⟨row, less⟩⟩)

/-- **The second list does not go on with the same key**: the row of entry `i` is finished, and
what is left are the answers of the entries behind it. -/
theorem fromRow_of_ended (xSorted : xs.Pairwise (· ≤ ·)) (ySorted : ys.Pairwise (· ≤ ·)) {k : K} {i j : ℕ}
    (here : xs[i]? = some k) (there : ys[j]? = some k) (ended : ys[j + 1]? ≠ some k) :
    FromRow xs ys (i + 1) (.gt (paired k i j)) := by
  intro l i' j' first second
  rw [Bound.admits_gt, paired_lt]
  constructor
  · rintro (less | ⟨rfl, less | ⟨rfl, less⟩⟩)
    · by_contra early
      exact absurd (le_of_ascends xSorted first here (by omega)) (not_le_of_gt less)
    · exact less
    · have inside := (List.getElem?_eq_some_iff.mp second).choose
      have between := List.getElem?_eq_getElem (l := ys) (i := j + 1) (by omega)
      have same : ys[j + 1] = k := le_antisymm (le_of_ascends ySorted between second (by omega))
        (le_of_ascends ySorted there between (Nat.le_succ j))
      exact absurd (between.trans (congrArg some same)) ended
  · intro later
    rcases (le_of_ascends xSorted here first (by omega)).lt_or_eq with less | same
    · exact .inl less
    · exact .inr ⟨same, .inl later⟩

/-- **The next row**: the next entry of the first list whose key the second list has, with the
first place of this key there. -/
theorem seek_next_row (xSorted : xs.Pairwise (· ≤ ·)) {b : Bound (K ×ₗ ℕ ×ₗ ℕ)} {p : ℕ} (left : FromRow xs ys p b)
    {k : K} {i g : ℕ} (here : xs[i]? = some k) (there : ys[g]? = some k) (reached : p ≤ i)
    (skipped : ∀ i', p ≤ i' → i' < i → ∀ l, xs[i']? = some l → l ∉ ys) (first : ∀ j, ys[j]? = some k → g ≤ j) :
    (bagJoin xs ys).seek b = some (paired k i g) := by
  refine seek_eq_some _ (mem_bagJoin.mpr ⟨here, there⟩) ((left k i g here there).mpr reached) fun w held admitted => ?_
  obtain ⟨⟨l, r⟩, rfl⟩ := toLex.surjective w
  obtain ⟨⟨i', j'⟩, rfl⟩ := toLex.surjective r
  obtain ⟨one, two⟩ := mem_bagJoin.mp held
  have from_ := (left l i' j' one two).mp admitted
  rcases lt_trichotomy i' i with earlier | rfl | later
  · exact absurd (List.mem_of_getElem? two) (skipped i' from_ earlier l one)
  · obtain rfl := Option.some.inj (here.symm.trans one)
    exact paired_le.mpr (.inr ⟨rfl, .inr ⟨rfl, first j' two⟩⟩)
  · rcases (le_of_ascends xSorted here one later.le).lt_or_eq with less | same
    · exact paired_le.mpr (.inl less)
    · exact paired_le.mpr (.inr ⟨same, .inl later⟩)

/-- **No row is left**, and no answer. -/
theorem seek_no_row {b : Bound (K ×ₗ ℕ ×ₗ ℕ)} {p : ℕ} (left : FromRow xs ys p b)
    (nothing : ∀ i, p ≤ i → ∀ l, xs[i]? = some l → l ∉ ys) : (bagJoin xs ys).seek b = none := by
  refine seek_eq_none _ fun w held admitted => ?_
  obtain ⟨⟨l, r⟩, rfl⟩ := toLex.surjective w
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨one, two⟩ := mem_bagJoin.mp held
  exact nothing i ((left l i j one two).mp admitted) l one (List.mem_of_getElem? two)

end Sorted

/-- The answers of a join of two lists of numbers, compared by their key. A bound on keys is a
bound on answers. -/
def Labelling.answers : Labelling (ℕ ×ₗ ℕ ×ₗ ℕ) ℕ where
  value answer := (ofLex answer).1
  lift
    | .all => .all
    | .ge n => .ge (paired n 0 0)
    | .gt n => .ge (paired (n + 1) 0 0)
  admits_lift b answer := by
    obtain ⟨⟨n, r⟩, rfl⟩ := toLex.surjective answer
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
    cases b with
    | all => exact Iff.rfl
    | ge m =>
      refine paired_le.trans ?_
      change m < n ∨ m = n ∧ (0 < i ∨ 0 = i ∧ 0 ≤ j) ↔ m ≤ n
      omega
    | gt m =>
      refine paired_le.trans ?_
      change m + 1 < n ∨ m + 1 = n ∧ (0 < i ∨ 0 = i ∧ 0 ≤ j) ↔ m < n
      omega

/-- Where the first list stands at a bound on keys, the answers from there on are left. -/
theorem fromRow_of_standsFor {xs ys : List ℕ} {p : ℕ} {b : Bound ℕ} (stands : StandsFor xs p b) :
    FromRow xs ys p (Labelling.answers.lift b) := by
  intro k i j first _
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp first
  exact (Labelling.answers.admits_lift b _).trans (stands i inside)

/-! ## The same searches with and without labels -/

section Values

variable {K V : Type*} [LinearOrder K] [LinearOrder V] {labelled : Seeker K} {X Y : Seeker V} {L : Labelling K V}

/-- An index of labelled keys, searched at a bound on values, answers a label of the least
value. -/
theorem seek_value (values : X.keys = labelled.keys.image L.value) (b : Bound V) :
    X.seek b = (labelled.seek (L.lift b)).map L.value := by
  cases answer : labelled.seek (L.lift b) with
  | none =>
    refine seek_eq_none X fun v held admitted => ?_
    rw [values] at held
    obtain ⟨l, member, rfl⟩ := Finset.mem_image.mp held
    exact labelled.seek_none _ answer l member ((L.admits_lift b l).mpr admitted)
  | some l =>
    have sl := labelled.seek_some _ _ answer
    refine seek_eq_some X (values ▸ Finset.mem_image_of_mem _ sl.1) ((L.admits_lift b l).mp sl.2.1) fun v held admitted => ?_
    rw [values] at held
    obtain ⟨m, member, rfl⟩ := Finset.mem_image.mp held
    exact L.mono (sl.2.2 m member ((L.admits_lift b m).mpr admitted))

/-- **A chase through labels brings over the same values as the chase through the values
themselves**, and ends with a label of the same value. -/
theorem chase_values (values : X.keys = labelled.keys.image L.value) (l : K) :
    (chase labelled Y L l).2 = (chase X Y .same (L.value l)).2 ∧
      (chase labelled Y L l).1.map L.value = (chase X Y .same (L.value l)).1 := by
  induction l using chase_induction labelled Y L with
  | step l ih =>
    cases offered : Y.seek (.ge (L.value l)) with
    | none =>
      rw [chase_of_none offered, chase_of_none (L := .same) offered]
      exact ⟨rfl, rfl⟩
    | some v =>
      by_cases same : v = L.value l
      · subst same
        rw [chase_of_hit offered, chase_of_hit (L := .same) offered]
        exact ⟨rfl, rfl⟩
      · have least := seek_value values (.ge v)
        cases back : labelled.seek (L.lift (.ge v)) with
        | none =>
          rw [back] at least
          rw [chase_of_back_none offered same back, chase_of_back_none (L := .same) offered same least]
          exact ⟨rfl, rfl⟩
        | some m =>
          rw [back] at least
          rw [chase_of_back_some offered same back, chase_of_back_some (L := .same) offered same least]
          by_cases hit : L.value m = v
          · rw [ite_eq_left hit, ite_eq_left (show Labelling.same.value (L.value m) = v from hit)]
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right hit, ite_eq_right (show ¬ Labelling.same.value (L.value m) = v from hit)]
            obtain ⟨searches, ended⟩ := ih v m offered same back
            exact ⟨congrArg (fun rest => (Side.second, L.value l) :: (Side.first, v) :: rest) searches, ended⟩

/-- So a search through labels changes sides as a search through the values does. -/
theorem changes_values (values : X.keys = labelled.keys.image L.value) (b : Bound V) :
    changes labelled Y L (L.lift b) = changes X Y .same b := by
  have least := seek_value values b
  cases answer : labelled.seek (L.lift b) with
  | none =>
    rw [answer] at least
    rw [changes_of_none _ _ _ answer, changes_of_none _ _ _ least]
  | some l =>
    rw [answer] at least
    rw [changes_of_some _ _ _ answer, changes_of_some _ _ _ least]
    exact (chase_values values l).1

/-- The common keys: those of the labels, without the labels. -/
theorem common_value (values : X.keys = labelled.keys.image L.value) (b : Bound V) :
    (X.inter Y).seek b = ((common labelled Y L).seek (L.lift b)).map L.value := by
  refine seek_value (labelled := common labelled Y L) ?_ b
  ext v
  rw [Seeker.inter_keys, Finset.mem_inter, values, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, member, rfl⟩, other⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨member, other⟩, rfl⟩
  · rintro ⟨l, member, rfl⟩
    exact ⟨⟨l, (Finset.mem_filter.mp member).1, rfl⟩, (Finset.mem_filter.mp member).2⟩

end Values

namespace Controls

/-- Positive: the join of `[1, 1]` and `[1, 1, 1]` has six answers, the number that
`three_observations` counts by hand. After the last place of the second list the next answer is
the next entry of the first list with the first place of the second. -/
theorem two_by_three : (bagJoin [1, 1] [1, 1, 1]).keys.card = 6 ∧
    (bagJoin [1, 1] [1, 1, 1]).seek (.gt (paired 1 0 1)) = some (paired 1 0 2) ∧
    (bagJoin [1, 1] [1, 1, 1]).seek (.gt (paired 1 0 2)) = some (paired 1 1 0) := by
  refine ⟨by rw [card_bagJoin]; decide, seek_same_row rfl rfl, ?_⟩
  exact seek_next_row (by decide) (fromRow_of_ended (by decide) (by decide) rfl rfl (by decide)) rfl rfl le_rfl
    (fun i' from_ before => absurd before (by omega)) (fun j _ => Nat.zero_le j)

/-- Negative: `[1, 2, 1]` does not ascend. Its entry behind the first 1 is no 1, and yet the row
of the entry 1 is not finished: the next answer is still in it. -/
theorem unsorted_row : ([1, 2, 1] : List ℕ)[0 + 1]? ≠ some 1 ∧
    (bagJoin [1] [1, 2, 1]).seek (.gt (paired 1 0 0)) = some (paired 1 0 2) ∧
    ¬ FromRow [1] [1, 2, 1] 1 (.gt (paired 1 0 0)) := by
  have admitted : paired 1 0 0 < paired 1 0 2 := paired_lt.mpr (.inr ⟨rfl, .inr ⟨rfl, by decide⟩⟩)
  refine ⟨by decide, seek_eq_some _ (mem_bagJoin.mpr ⟨rfl, rfl⟩) admitted fun w held later => ?_, fun left =>
    absurd ((left 1 0 2 rfl rfl).mp admitted) (by decide)⟩
  obtain ⟨⟨l, r⟩, rfl⟩ := toLex.surjective w
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨one, two⟩ := mem_bagJoin.mp held
  have small : i = 0 := by have := (List.getElem?_eq_some_iff.mp one).choose; simpa using this
  subst small
  obtain rfl : 1 = l := Option.some.inj one
  have inside : j < 3 := (List.getElem?_eq_some_iff.mp two).choose
  have beyond : 0 < j := by
    rcases paired_lt.mp later with less | ⟨_, less | ⟨_, less⟩⟩ <;> omega
  refine paired_le.mpr (.inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩)
  interval_cases j
  · simp at two
  · exact le_rfl

end Controls

end Mettapedia.Machines.TIsa.Cursors
