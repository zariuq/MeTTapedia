module

public import Mettapedia.Machines.Step.ResidualReader
public import Mettapedia.Machines.TIsa.Cursors.SortedPositions

/-!
# The common keys of two seekers, by searches that change sides

Search the first index at a bound. Take the key that it answers to the second index and
search there from this key on; take that answer back to the first index; and so on, until
one index answers the key that was brought to it, or answers nothing. Each search after
the first is made on the other side than the one before it.

* `chase`: what follows the first answer. It returns the common key, or none, and the list
  of the searches made, each with its side and the key that was brought there.
* `alternate_eq`: the first search and the chase together are one search of the algebra's
  own seeker of the keys that both hold (`common`), and for two indexes over the same keys
  this is `Seeker.inter` (`common_same`).
* `changes`: the searches after the first, for a search at a bound; their number is the
  number of changes of side. The keys that are handed over strictly ascend
  (`changes_ascend`).
* `searches_le_leapSeeks`: with the first search they are at most the searches that
  `Seeker.leap` makes. `drainSearches_le` adds this up over a whole drain, so that the
  bound of `Seeker.interDrainSeeks_le` holds here too: at most two for each key of the first
  index, and one more.
* `Cut.changes_le`: cut the values into `m` blocks that follow each other, so that no block has
  values of both indexes, unless all of them are one common value. Then a search changes sides
  at most `m` times, however many keys there are. `Cut.drainSearches_le`: a whole drain makes
  at most `m` changes of side too, and one search for each answer and one more. So the number
  of searches is bounded by how the two indexes interleave, not by how long they are. Two
  indexes of which one lies below the other have such a cut with two blocks
  (`changes_of_below`).

The first index may be read through labels that say more than the value that is compared
(`Labelling`): with the pairs (ordinal, position) equal ordinals are different keys. The
common keys are then the occurrences in the first index whose value stands in the second.
This is not the join of two bags. That join gives a pair for each two equal entries, so it
has to match the groups of equal values first and then take the product of the occurrences
on both sides (`Controls.three_observations`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open Step (Bound Seeker)

/-- The keys of the first index, and the values that are compared with the second. A bound
on values is a bound on the keys, so keys in order have values in order. -/
structure Labelling (K V : Type*) [LinearOrder K] [LinearOrder V] where
  value : K → V
  lift : Bound V → Bound K
  admits_lift : ∀ b k, (lift b).admits k ↔ b.admits (value k)

/-- The index that is searched. -/
inductive Side
  | first
  | second
  deriving DecidableEq

namespace Labelling

variable {K V : Type*} [LinearOrder K] [LinearOrder V]

/-- The keys are the values. -/
def same : Labelling V V := ⟨id, id, fun _ _ => Iff.rfl⟩

/-- A number with its position; the number is compared. -/
def tagged : Labelling (ℕ ×ₗ ℕ) ℕ where
  value k := (ofLex k).1
  lift
    | .all => .all
    | .ge n => .ge (toLex (n, 0))
    | .gt n => .ge (toLex (n + 1, 0))
  admits_lift b k := by
    obtain ⟨⟨n, i⟩, rfl⟩ := toLex.surjective k
    cases b with
    | all => exact Iff.rfl
    | ge m =>
      refine Prod.Lex.toLex_le_toLex.trans ?_
      change m < n ∨ m = n ∧ 0 ≤ i ↔ m ≤ n
      omega
    | gt m =>
      refine Prod.Lex.toLex_le_toLex.trans ?_
      change m + 1 < n ∨ m + 1 = n ∧ 0 ≤ i ↔ m < n
      omega

theorem mono (L : Labelling K V) {k l : K} (order : k ≤ l) : L.value k ≤ L.value l :=
  (L.admits_lift (.ge (L.value k)) l).mp
    (Bound.admits_mono ((L.admits_lift (.ge (L.value k)) k).mpr le_rfl) order)

theorem lt_of_value_lt (L : Labelling K V) {k l : K} (less : L.value k < L.value l) : k < l :=
  lt_of_not_ge fun order => not_lt_of_ge (L.mono order) less

end Labelling

section Chase

variable {K V : Type*} [LinearOrder K] [LinearOrder V] (X : Seeker K) (Y : Seeker V) (L : Labelling K V)

/-- When the second index answers another value than the one brought to it, the first index
answers a later key. -/
theorem chase_progress {k l : K} {v : V} (offered : Y.seek (.ge (L.value k)) = some v) (other : v ≠ L.value k)
    (next : X.seek (L.lift (.ge v)) = some l) :
    k < l ∧ (X.keys.filter (l < ·)).card < (X.keys.filter (k < ·)).card := by
  have beyond : L.value k < v := lt_of_le_of_ne (Y.seek_some _ _ offered).2.1 (Ne.symm other)
  have reached : v ≤ L.value l := (L.admits_lift (.ge v) l).mp (X.seek_some _ _ next).2.1
  have later : k < l := L.lt_of_value_lt (beyond.trans_le reached)
  refine ⟨later, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z inside => ?_, fun same => ?_⟩)⟩
  · have := Finset.mem_filter.mp inside
    exact Finset.mem_filter.mpr ⟨this.1, later.trans this.2⟩
  · have member : l ∈ X.keys.filter (k < ·) := Finset.mem_filter.mpr ⟨(X.seek_some _ _ next).1, later⟩
    rw [← same] at member
    exact lt_irrefl l (Finset.mem_filter.mp member).2

/-- What follows when the first index has answered `k`: the least common key from `k` on,
and the searches made, each with its side and the value that was brought there. -/
def chase (k : K) : Option K × List (Side × V) :=
  match _ : Y.seek (.ge (L.value k)) with
  | none => (none, [(.second, L.value k)])
  | some v =>
    if _ : v = L.value k then (some k, [(.second, L.value k)])
    else
      match _ : X.seek (L.lift (.ge v)) with
      | none => (none, [(.second, L.value k), (.first, v)])
      | some l =>
        if L.value l = v then (some l, [(.second, L.value k), (.first, v)])
        else
          let rest := chase l
          (rest.1, (.second, L.value k) :: (.first, v) :: rest.2)
termination_by (X.keys.filter (k < ·)).card
decreasing_by exact (chase_progress X Y L ‹_› ‹_› ‹_›).2

variable {X Y L}

theorem chase_of_none {k : K} (offered : Y.seek (.ge (L.value k)) = none) :
    chase X Y L k = (none, [(.second, L.value k)]) := by
  rw [chase]
  split
  · rfl
  · rename_i v found; rw [offered] at found; cases found

theorem chase_of_hit {k : K} (offered : Y.seek (.ge (L.value k)) = some (L.value k)) :
    chase X Y L k = (some k, [(.second, L.value k)]) := by
  rw [chase]
  split
  · rename_i found; rw [offered] at found; cases found
  · rename_i v found
    rw [offered] at found
    cases found
    simp

theorem chase_of_back_none {k : K} {v : V} (offered : Y.seek (.ge (L.value k)) = some v) (other : v ≠ L.value k)
    (back : X.seek (L.lift (.ge v)) = none) :
    chase X Y L k = (none, [(.second, L.value k), (.first, v)]) := by
  rw [chase]
  split
  · rename_i found; rw [offered] at found; cases found
  · rename_i w found
    rw [offered] at found
    cases found
    rw [dite_eq_right other]
    split
    · rfl
    · rename_i l found; rw [back] at found; cases found

theorem chase_of_back_some {k l : K} {v : V} (offered : Y.seek (.ge (L.value k)) = some v) (other : v ≠ L.value k)
    (back : X.seek (L.lift (.ge v)) = some l) :
    chase X Y L k = if L.value l = v then (some l, [(.second, L.value k), (.first, v)])
      else ((chase X Y L l).1, (.second, L.value k) :: (.first, v) :: (chase X Y L l).2) := by
  rw [chase]
  split
  · rename_i found; rw [offered] at found; cases found
  · rename_i w found
    rw [offered] at found
    cases found
    rw [dite_eq_right other]
    split
    · rename_i found; rw [back] at found; cases found
    · rename_i m found
      rw [back] at found
      cases found
      rfl

variable (X Y L) in
/-- Induction along a chase: the first index's answers only grow. -/
theorem chase_induction {motive : K → Prop}
    (step : ∀ k, (∀ v l, Y.seek (.ge (L.value k)) = some v → v ≠ L.value k → X.seek (L.lift (.ge v)) = some l →
      motive l) → motive k) (k : K) : motive k := by
  induction size : (X.keys.filter (k < ·)).card using Nat.strong_induction_on generalizing k with
  | _ n ih => exact step k fun v l offered other back => ih _ (size ▸ (chase_progress X Y L offered other back).2) l rfl

/-- **The chase answers the least key from `k` on whose value both indexes hold**, or that
there is none. -/
theorem chase_spec {k : K} (held : k ∈ X.keys) :
    ((chase X Y L k).1 = none → ∀ z ∈ X.keys, L.value z ∈ Y.keys → ¬ k ≤ z) ∧
    (∀ z, (chase X Y L k).1 = some z →
      z ∈ X.keys ∧ L.value z ∈ Y.keys ∧ k ≤ z ∧ ∀ w ∈ X.keys, L.value w ∈ Y.keys → k ≤ w → z ≤ w) := by
  induction k using chase_induction X Y L with
  | step k ih =>
    cases offered : Y.seek (.ge (L.value k)) with
    | none =>
      rw [chase_of_none offered]
      exact ⟨fun _ z _ both later => Y.seek_none _ offered _ both (L.mono later), fun z impossible => (by cases impossible)⟩
    | some v =>
      have sv := Y.seek_some _ _ offered
      by_cases same : v = L.value k
      · subst same
        rw [chase_of_hit offered]
        refine ⟨fun impossible => (by cases impossible), fun z answer => ?_⟩
        cases answer
        exact ⟨held, sv.1, le_rfl, fun _ _ _ later => later⟩
      · -- every common key from `k` on has a value from `v` on
        have beyond : ∀ z, L.value z ∈ Y.keys → k ≤ z → (L.lift (.ge v)).admits z := fun z both later =>
          (L.admits_lift _ z).mpr (sv.2.2 _ both (L.mono later))
        cases back : X.seek (L.lift (.ge v)) with
        | none =>
          rw [chase_of_back_none offered same back]
          exact ⟨fun _ z mem both later => X.seek_none _ back z mem (beyond z both later),
            fun z impossible => (by cases impossible)⟩
        | some l =>
          have sl := X.seek_some _ _ back
          have later := (chase_progress X Y L offered same back).1
          rw [chase_of_back_some offered same back]
          by_cases hit : L.value l = v
          · rw [ite_eq_left hit]
            refine ⟨fun impossible => (by cases impossible), fun z answer => ?_⟩
            cases answer
            exact ⟨sl.1, hit.symm ▸ sv.1, later.le, fun w mem both after => sl.2.2 w mem (beyond w both after)⟩
          · rw [ite_eq_right hit]
            have onward := ih v l offered same back sl.1
            refine ⟨fun nothing z mem both after => onward.1 nothing z mem both (sl.2.2 z mem (beyond z both after)),
              fun z answer => ?_⟩
            have hz := onward.2 z answer
            exact ⟨hz.1, hz.2.1, later.le.trans hz.2.2.1,
              fun w mem both after => hz.2.2.2 w mem both (sl.2.2 w mem (beyond w both after))⟩

/-! ## The seeker of the common keys -/

variable (X Y L)

/-- The keys of the first index whose value the second holds, as a seeker of the algebra. -/
def common : Seeker K := X.filter fun k => L.value k ∈ Y.keys

@[simp] theorem common_keys : (common X Y L).keys = X.keys.filter fun k => L.value k ∈ Y.keys := rfl

/-- **One search of the first index and the chase after it are one search for a common
key.** -/
theorem alternate_eq (b : Bound K) :
    ((X.seek b).bind fun k => (chase X Y L k).1) = (common X Y L).seek b := by
  let alternating : Seeker K :=
    { keys := X.keys.filter fun k => L.value k ∈ Y.keys
      seek := fun b => (X.seek b).bind fun k => (chase X Y L k).1
      seek_none := by
        intro b nothing z mem admitted
        obtain ⟨held, both⟩ := Finset.mem_filter.mp mem
        cases answer : X.seek b with
        | none => exact X.seek_none b answer z held admitted
        | some k =>
          rw [answer] at nothing
          exact (chase_spec (X.seek_some b k answer).1).1 nothing z held both ((X.seek_some b k answer).2.2 z held admitted)
      seek_some := by
        intro b z found
        obtain ⟨k, answer, rest⟩ := Option.bind_eq_some_iff.mp found
        have sk := X.seek_some b k answer
        have sz := (chase_spec sk.1).2 z rest
        refine ⟨Finset.mem_filter.mpr ⟨sz.1, sz.2.1⟩, Bound.admits_mono sk.2.1 sz.2.2.1, fun w mem admitted => ?_⟩
        obtain ⟨held, both⟩ := Finset.mem_filter.mp mem
        exact sz.2.2.2 w held both (sk.2.2 w held admitted) }
  exact Seeker.seek_eq_of_keys_eq alternating (common X Y L) rfl b

/-- Where the first index has no key, there is no common one. -/
theorem common_seek_of_none {b : Bound K} (nothing : X.seek b = none) : (common X Y L).seek b = none := by
  rw [← alternate_eq, nothing]
  rfl

/-- After a chase from `k` that has found nothing, there is no common key past `k`. -/
theorem common_seek_gt_of_chase {k : K} (held : k ∈ X.keys) (nothing : (chase X Y L k).1 = none) :
    (common X Y L).seek (.gt k) = none := by
  cases found : (common X Y L).seek (.gt k) with
  | none => rfl
  | some z =>
    have sz := (common X Y L).seek_some _ _ found
    obtain ⟨mem, both⟩ := Finset.mem_filter.mp sz.1
    exact absurd (le_of_lt sz.2.1) ((chase_spec held).1 nothing z mem both)

/-- **Between two indexes over the same keys the common keys are the intersection.** -/
theorem common_same (X Y : Seeker V) (b : Bound V) : (common X Y .same).seek b = (X.inter Y).seek b :=
  Seeker.seek_eq_of_keys_eq _ _ (by ext z; simp [Labelling.same]) b

/-- The same for a whole drain. -/
theorem common_same_drain (X Y : Seeker V) (b : Bound V) : (common X Y .same).drain b = (X.inter Y).drain b :=
  Seeker.drain_eq_of_keys_eq _ _ (by ext z; simp [Labelling.same]) b

/-! ## The changes of side -/

/-- The searches after the first one, for a search at `b`: each is a change of side, and is
given with its side and the value that was brought there. -/
def changes (b : Bound K) : List (Side × V) :=
  match X.seek b with
  | none => []
  | some k => (chase X Y L k).2

theorem changes_of_none {b : Bound K} (nothing : X.seek b = none) : changes X Y L b = [] := by
  rw [changes, nothing]

theorem changes_of_some {b : Bound K} {k : K} (answer : X.seek b = some k) :
    changes X Y L b = (chase X Y L k).2 := by
  rw [changes, answer]

/-- The first value brought over is the one the chase starts from, and the values grow. -/
theorem chase_ascends (k : K) :
    ((chase X Y L k).2.map Prod.snd).Pairwise (· < ·) ∧ ∀ v ∈ (chase X Y L k).2.map Prod.snd, L.value k ≤ v := by
  induction k using chase_induction X Y L with
  | step k ih =>
    cases offered : Y.seek (.ge (L.value k)) with
    | none => rw [chase_of_none offered]; simp
    | some v =>
      by_cases same : v = L.value k
      · subst same; rw [chase_of_hit offered]; simp
      · have beyond : L.value k < v := lt_of_le_of_ne (Y.seek_some _ _ offered).2.1 (Ne.symm same)
        cases back : X.seek (L.lift (.ge v)) with
        | none => rw [chase_of_back_none offered same back]; simp [beyond, beyond.le]
        | some l =>
          rw [chase_of_back_some offered same back]
          by_cases hit : L.value l = v
          · rw [ite_eq_left hit]; simp [beyond, beyond.le]
          · rw [ite_eq_right hit]
            obtain ⟨sorted, least⟩ := ih v l offered same back
            have further : v < L.value l :=
              lt_of_le_of_ne ((L.admits_lift (.ge v) l).mp (X.seek_some _ _ back).2.1) (Ne.symm hit)
            simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
            exact ⟨⟨⟨beyond, fun w mem => beyond.trans (further.trans_le (least w mem))⟩,
              fun w mem => further.trans_le (least w mem), sorted⟩,
              le_rfl, beyond.le, fun w mem => (beyond.trans (further.trans_le (least w mem))).le⟩

/-- **At each change of side a larger value is handed over.** -/
theorem changes_ascend (b : Bound K) : ((changes X Y L b).map Prod.snd).Pairwise (· < ·) := by
  cases answer : X.seek b with
  | none => rw [changes_of_none X Y L answer]; exact .nil
  | some k => rw [changes_of_some X Y L answer]; exact (chase_ascends X Y L k).1

/-- What a chase brings over are values of the two indexes, and none is past the answer. -/
theorem chase_brought {k : K} (held : k ∈ X.keys) :
    (∀ w ∈ (chase X Y L k).2.map Prod.snd, (∃ l ∈ X.keys, L.value l = w) ∨ w ∈ Y.keys) ∧
      ∀ z, (chase X Y L k).1 = some z → ∀ w ∈ (chase X Y L k).2.map Prod.snd, w ≤ L.value z := by
  induction k using chase_induction X Y L with
  | step k ih =>
    have own : (∃ l ∈ X.keys, L.value l = L.value k) ∨ L.value k ∈ Y.keys := .inl ⟨k, held, rfl⟩
    cases offered : Y.seek (.ge (L.value k)) with
    | none =>
      rw [chase_of_none offered]
      exact ⟨by simpa using own, fun z impossible => (by cases impossible)⟩
    | some v =>
      have sv := Y.seek_some _ _ offered
      by_cases same : v = L.value k
      · subst same
        rw [chase_of_hit offered]
        refine ⟨by simpa using own, fun z answer => ?_⟩
        cases answer
        simp
      · cases back : X.seek (L.lift (.ge v)) with
        | none =>
          rw [chase_of_back_none offered same back]
          refine ⟨?_, fun z impossible => (by cases impossible)⟩
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨own, .inr sv.1⟩
        | some l =>
          have sl := X.seek_some _ _ back
          have reached : v ≤ L.value l := (L.admits_lift (.ge v) l).mp sl.2.1
          rw [chase_of_back_some offered same back]
          by_cases hit : L.value l = v
          · rw [ite_eq_left hit]
            refine ⟨?_, fun z answer => ?_⟩
            · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              exact ⟨own, .inr sv.1⟩
            · cases answer
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              exact ⟨sv.2.1.trans reached, reached⟩
          · rw [ite_eq_right hit]
            obtain ⟨from_, upto⟩ := ih v l offered same back sl.1
            simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
            refine ⟨⟨own, .inr sv.1, from_⟩, fun z answer => ?_⟩
            have past := reached.trans (L.mono ((chase_spec sl.1).2 z answer).2.2.1)
            exact ⟨sv.2.1.trans past, past, upto z answer⟩

/-! ## How the two indexes interleave -/

/-- A cut of the values into blocks that follow each other. No block has values of both
indexes, unless all of them are one common value. -/
structure Cut {B : Type*} [PartialOrder B] (block : V → B) : Prop where
  ordered : Monotone block
  parts : ∀ k ∈ X.keys, ∀ v ∈ Y.keys, block (L.value k) = block v → L.value k = v

variable {X Y L}

theorem Cut.chase {B : Type*} [PartialOrder B] {block : V → B} (cut : Cut X Y L block) {k : K} (held : k ∈ X.keys) :
    (((Cursors.chase X Y L k).2.map Prod.snd).map block).Pairwise (· < ·) := by
  induction k using chase_induction X Y L with
  | step k ih =>
    cases offered : Y.seek (.ge (L.value k)) with
    | none => rw [chase_of_none offered]; simp
    | some v =>
      have sv := Y.seek_some _ _ offered
      by_cases same : v = L.value k
      · subst same; rw [chase_of_hit offered]; simp
      · have beyond : block (L.value k) < block v :=
          lt_of_le_of_ne (cut.ordered sv.2.1) fun equal => same (cut.parts k held v sv.1 equal).symm
        cases back : X.seek (L.lift (.ge v)) with
        | none => rw [chase_of_back_none offered same back]; simpa using beyond
        | some l =>
          have sl := X.seek_some _ _ back
          rw [chase_of_back_some offered same back]
          by_cases hit : L.value l = v
          · rw [ite_eq_left hit]; simpa using beyond
          · rw [ite_eq_right hit]
            have further : block v < block (L.value l) :=
              lt_of_le_of_ne (cut.ordered ((L.admits_lift (.ge v) l).mp sl.2.1)) fun equal =>
                hit (cut.parts l sl.1 v sv.1 equal.symm)
            have rest : ∀ c ∈ ((Cursors.chase X Y L l).2.map Prod.snd).map block, block v < c := by
              intro c mem
              obtain ⟨w, brought, rfl⟩ := List.mem_map.mp mem
              exact further.trans_le (cut.ordered ((chase_ascends X Y L l).2 w brought))
            rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.pairwise_cons, List.pairwise_cons]
            refine ⟨fun c mem => ?_, rest, ih v l offered same back sl.1⟩
            rcases List.mem_cons.mp mem with rfl | later
            · exact beyond
            · exact beyond.trans (rest c later)

/-- **Each change of side enters a new block.** -/
theorem Cut.changes {B : Type*} [PartialOrder B] {block : V → B} (cut : Cut X Y L block) (b : Bound K) :
    (((Cursors.changes X Y L b).map Prod.snd).map block).Pairwise (· < ·) := by
  cases answer : X.seek b with
  | none => rw [changes_of_none X Y L answer]; exact .nil
  | some k => rw [changes_of_some X Y L answer]; exact cut.chase (X.seek_some b k answer).1

/-- **With `m` blocks a search changes sides at most `m` times**, however many keys the two
indexes hold. -/
theorem Cut.changes_le {m : ℕ} {block : V → Fin m} (cut : Cut X Y L block) (b : Bound K) :
    (Cursors.changes X Y L b).length ≤ m := by
  simpa using List.Nodup.length_le_card ((cut.changes b).imp ne_of_lt)

variable (X Y L)

/-- **If the first index lies below the second, two changes of side are enough**, however
many keys the two hold. -/
theorem changes_of_below (apart : ∀ k ∈ X.keys, ∀ v ∈ Y.keys, L.value k < v) (b : Bound K) :
    (changes X Y L b).length ≤ 2 := by
  have cut : Cut X Y L fun u => if ∃ v ∈ Y.keys, v ≤ u then (1 : Fin 2) else 0 := by
    refine ⟨fun u w order => ?_, fun k held v other equal => ?_⟩
    · split
      · rename_i reached
        obtain ⟨v, mem, below⟩ := reached
        rw [ite_eq_left ⟨v, mem, below.trans order⟩]
      · exact Fin.zero_le _
    · have low : ¬ ∃ v ∈ Y.keys, v ≤ L.value k := fun ⟨w, mem, reached⟩ => absurd reached (not_le_of_gt (apart k held w mem))
      rw [ite_eq_right low, ite_eq_left ⟨v, other, le_rfl⟩] at equal
      cases equal
  exact cut.changes_le b

/-- If the first index lies above the second, one change of side is enough. -/
theorem changes_of_above (apart : ∀ k ∈ X.keys, ∀ v ∈ Y.keys, v < L.value k) (b : Bound K) :
    (changes X Y L b).length ≤ 1 := by
  cases answer : X.seek b with
  | none => rw [changes_of_none X Y L answer]; exact Nat.zero_le _
  | some k =>
    rw [changes_of_some X Y L answer]
    cases offered : Y.seek (.ge (L.value k)) with
    | none => rw [chase_of_none offered]; exact le_rfl
    | some v =>
      have sv := Y.seek_some _ _ offered
      exact absurd sv.2.1 (not_le_of_gt (apart k (X.seek_some b k answer).1 v sv.1))

end Chase

/-! ## Against the searches of the algebra's leapfrog -/

section Leap

variable {V : Type*} [LinearOrder V] (X Y : Seeker V)

/-- **The searches are at most those of `Seeker.leap`.** The leapfrog of the algebra asks the
second index once more when the first has answered the key that was brought to it. -/
theorem searches_le_leapSeeks (b : Bound V) : (changes X Y .same b).length + 1 ≤ Seeker.leapSeeks X Y b := by
  induction b using Seeker.leap_induction X Y with
  | step b ih =>
    cases answer : X.seek b with
    | none => rw [changes_of_none X Y _ answer, Seeker.leapSeeks_of_none X Y answer]; rfl
    | some x =>
      rw [changes_of_some X Y _ answer]
      cases offered : Y.seek (.ge x) with
      | none =>
        rw [chase_of_none (L := .same) offered, Seeker.leapSeeks_of_some_none X Y answer offered]
        rfl
      | some y =>
        rw [Seeker.leapSeeks_of_some_some X Y answer offered]
        by_cases same : y = x
        · subst same
          rw [chase_of_hit (L := .same) offered, ite_eq_left rfl]
          rfl
        · rw [ite_eq_right same]
          have onward := ih x y answer offered same
          cases back : X.seek (.ge y) with
          | none =>
            rw [chase_of_back_none (L := .same) offered same back]
            rw [changes_of_none X Y _ back] at onward
            simp only [List.length_cons, List.length_nil] at onward ⊢
            omega
          | some z =>
            rw [changes_of_some X Y _ back] at onward
            rw [chase_of_back_some (L := .same) offered same back]
            by_cases hit : z = y
            · rw [ite_eq_left (show Labelling.same.value z = y from hit)]
              simp only [List.length_cons, List.length_nil]
              omega
            · rw [ite_eq_right (show ¬ Labelling.same.value z = y from hit)]
              simp only [List.length_cons]
              omega

/-- The searches that a whole drain of the intersection makes from `b`: at `b`, and after
each answer `z` at `gt z`. -/
def drainSearches (b : Bound V) : ℕ :=
  ((b :: ((X.inter Y).drain b).map .gt).map fun c => (changes X Y .same c).length + 1).sum

/-- **A whole drain makes at most the searches of the algebra's leapfrog**, and so at most
two for each key of the first index that `b` admits, and one more. -/
theorem drainSearches_le (b : Bound V) :
    drainSearches X Y b ≤ Seeker.interDrainSeeks X Y b ∧
      drainSearches X Y b ≤ 2 * (X.keys.filter b.admits).card + 1 := by
  have total : drainSearches X Y b ≤ Seeker.interDrainSeeks X Y b := by
    induction b using Seeker.bound_induction (X.inter Y) with
    | step b ih =>
      have once := searches_le_leapSeeks X Y b
      rw [drainSearches, Seeker.interDrainSeeks]
      split
      · rename_i nothing
        rw [Seeker.drain_of_none (X.inter Y) nothing]
        simpa using once
      · rename_i z found
        rw [Seeker.drain_of_some (X.inter Y) found]
        have rest := ih z found
        rw [drainSearches] at rest
        simp only [List.map_cons, List.sum_cons] at rest ⊢
        omega
  exact ⟨total, total.trans (Seeker.interDrainSeeks_le X Y b)⟩

/-- The keys that a whole drain of the intersection brings to the other side, in the order in
which it does. -/
def drainBrought (b : Bound V) : List V :=
  (b :: ((X.inter Y).drain b).map .gt).flatMap fun c => (changes X Y .same c).map Prod.snd

/-- A whole drain makes one search for each key that it brings to the other side, one for each
answer, and one more. -/
theorem drainSearches_eq (b : Bound V) :
    drainSearches X Y b = (drainBrought X Y b).length + ((X.inter Y).drain b).length + 1 := by
  have each (bounds : List (Bound V)) : (bounds.map fun c => (changes X Y .same c).length + 1).sum =
      (bounds.flatMap fun c => (changes X Y .same c).map Prod.snd).length + bounds.length := by
    induction bounds with
    | nil => rfl
    | cons c rest ih =>
      rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      omega
  rw [drainSearches, each, drainBrought, List.length_cons, List.length_map, Nat.add_assoc]

variable {X Y}

/-- **A whole drain enters each block at most once.** -/
theorem Cut.drain {B : Type*} [PartialOrder B] {block : V → B} (cut : Cut X Y .same block) (b : Bound V) :
    ((drainBrought X Y b).map block).Pairwise (· < ·) ∧
      ∀ w ∈ drainBrought X Y b, b.admits w ∧ (w ∈ X.keys ∨ w ∈ Y.keys) := by
  induction b using Seeker.bound_induction (X.inter Y) with
  | step b ih =>
    have here : ∀ w ∈ (Cursors.changes X Y .same b).map Prod.snd, b.admits w ∧ (w ∈ X.keys ∨ w ∈ Y.keys) := by
      cases first : X.seek b with
      | none => rw [changes_of_none X Y _ first]; simp
      | some k =>
        have sk := X.seek_some _ _ first
        rw [changes_of_some X Y _ first]
        intro w mem
        refine ⟨Bound.admits_mono sk.2.1 ((chase_ascends X Y .same k).2 w mem), ?_⟩
        rcases (chase_brought X Y .same sk.1).1 w mem with ⟨l, held, rfl⟩ | other
        · exact .inl held
        · exact .inr other
    cases answer : (X.inter Y).seek b with
    | none =>
      have only : drainBrought X Y b = (Cursors.changes X Y .same b).map Prod.snd := by
        rw [drainBrought, Seeker.drain_of_none _ answer]
        simp
      rw [only]
      exact ⟨cut.changes b, here⟩
    | some z =>
      have sz := (X.inter Y).seek_some _ _ answer
      obtain ⟨inFirst, inSecond⟩ := Finset.mem_inter.mp sz.1
      obtain ⟨sorted, rest⟩ := ih z answer
      have split : drainBrought X Y b = (Cursors.changes X Y .same b).map Prod.snd ++ drainBrought X Y (.gt z) := by
        rw [drainBrought, Seeker.drain_of_some _ answer, List.map_cons, List.flatMap_cons]
        rfl
      -- nothing that this search brings over is past its answer
      have upto : ∀ w ∈ (Cursors.changes X Y .same b).map Prod.snd, w ≤ z := by
        cases first : X.seek b with
        | none => rw [changes_of_none X Y _ first]; simp
        | some k =>
          have found := alternate_eq X Y .same b
          rw [common_same, answer, first] at found
          rw [changes_of_some X Y _ first]
          exact (chase_brought X Y .same (X.seek_some _ _ first).1).2 z found
      rw [split]
      refine ⟨?_, fun w mem => ?_⟩
      · rw [List.map_append]
        refine List.pairwise_append.mpr ⟨cut.changes b, sorted, fun c early d late => ?_⟩
        obtain ⟨w, brought, rfl⟩ := List.mem_map.mp early
        obtain ⟨u, later, rfl⟩ := List.mem_map.mp late
        obtain ⟨past, origin⟩ := rest u later
        have past : z < u := past
        refine (cut.ordered (upto w brought)).trans_lt (lt_of_le_of_ne (cut.ordered past.le) fun equal => ?_)
        rcases origin with first | second
        · exact ne_of_gt past (cut.parts u first z inSecond equal.symm)
        · exact ne_of_lt past (cut.parts z inFirst u second equal)
      · rcases List.mem_append.mp mem with now | later
        · exact here w now
        · exact ⟨Bound.admits_mono sz.2.1 (le_of_lt (rest w later).1), (rest w later).2⟩

/-- **With `m` blocks a whole drain changes sides at most `m` times.** With one search for
each answer and one more, these are all its searches. -/
theorem Cut.drainSearches_le {m : ℕ} {block : V → Fin m} (cut : Cut X Y .same block) (b : Bound V) :
    drainSearches X Y b ≤ m + ((X.inter Y).drain b).length + 1 := by
  have few : (drainBrought X Y b).length ≤ m := by
    simpa using List.Nodup.length_le_card ((cut.drain b).1.imp ne_of_lt)
  rw [drainSearches_eq]
  omega

end Leap

end Mettapedia.Machines.TIsa.Cursors
