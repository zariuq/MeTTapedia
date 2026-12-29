module

public import Mettapedia.Logic.WorldModel.DefiniteViews.RandomPrice

/-!
# The price of being watched

An agent holds one possible picture of the world and changes it when a law excludes it.  With coins that nobody sees
this is cheap; if the present picture is seen, coins gain nothing.  What if a source learns something in between?

At every stage something becomes known (`tell`), and a source may react to all that is known so far (`during`).  A law
takes away one thing that a picture can rely on; it excludes the pictures that do not avoid this thing.  In the simplest
case the things are the pictures themselves.  The general statement is `exists_source_of_exposed`.  Let the sets of
pictures be worth something, and suppose that whoever rests for some time is `Exposed`: he relies on `k` of some
suspects, and taking away one of `n` suspects lowers the worth by at most `k/n`.  Then a source makes the picture change
as often, on average, as the possible pictures are worth, minus one.

* The source needs no coins.  It waits until a resting agent is exposed, and then takes away the suspect on which he
  relies most probably, given what is known.

Here this is used for a source that sees some function of the pictures held so far (`watched`).  Two conditions connect
that with a division of the pictures into classes:

* `FindsOut see cls`: whoever rests is found out after some time, up to the class;
* `Blind see cls`: two pictures of one class look alike as long as neither has been given up.

If both hold, the exact price is `H n₁ + H n₂ + … - 1`, where `n₁, n₂, …` are the numbers of possible pictures in the
classes and `H n = 1 + 1/2 + … + 1/n`.  This file proves that no agent pays less (`exists_source_for_watched`).  It does
not matter how late the class is seen (`findsOut_delayed`), and looks that differ from stage to stage count together
(`findsOut_inTurn`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal

universe uW uL uP uK uT uO uI

variable {World : Type uW} {Law : Type uL} {α : Type uP} {κ : Type uK} {τ : Type uT}

/-! ## What a source sees -/

/-- What has become known while these laws were told, if `tell` becomes known after each history. -/
def during (tell : List Law → τ) (laws : List Law) : List τ :=
  (List.range (laws.length + 1)).map fun n => tell (laws.take n)

@[simp] theorem length_during (tell : List Law → τ) (laws : List Law) :
    (during tell laws).length = laws.length + 1 := by simp [during]

theorem getElem?_during (tell : List Law → τ) (laws more : List Law) :
    (during tell (laws ++ more))[laws.length]? = some (tell laws) := by
  rw [during, List.getElem?_map, List.getElem?_range (by simp)]
  simp

/-- What is known stays known. -/
theorem take_during (tell : List Law → τ) (laws more : List Law) :
    (during tell (laws ++ more)).take (laws.length + 1) = during tell laws := by
  rw [during, ← List.map_take, List.take_range, during]
  have : min (laws.length + 1) ((laws ++ more).length + 1) = laws.length + 1 := by simp
  rw [this]
  refine List.map_congr_left fun n member => ?_
  rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp (List.mem_range.mp member))]

theorem during_concat (tell : List Law → τ) (laws : List Law) (law : Law) :
    during tell (laws ++ [law]) = during tell laws ++ [tell (laws ++ [law])] := by
  rw [during, List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun n member => ?_
    rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp (List.mem_range.mp member))]
  · simp only [List.map_cons, List.map_nil]
    rw [List.take_of_length_le (by simp)]

/-- The pictures held while these laws were told, from the beginning to the present. -/
def heldDuring (hold : List Law → α) (laws : List Law) : List α :=
  (List.range (laws.length + 1)).map fun n => hold (laws.take n)

/-- What a source has seen while it told these laws: at every stage some function of the pictures held up to then. -/
def seenDuring (see : List α → τ) (hold : List Law → α) (laws : List Law) : List τ :=
  (List.range (laws.length + 1)).map fun n => see (heldDuring hold (laws.take n))

/-- The laws of a source that knows what it has told and what it has seen. -/
def watched (see : List α → τ) (source : List Law → List τ → Law) (hold : List Law → α) : ℕ → Law :=
  sourceOf fun laws => source laws (seenDuring see hold laws)

/-- Laws that are fixed beforehand are a source that does not look. -/
theorem watched_fixed (see : List α → τ) (L : ℕ → Law) (hold : List Law → α) :
    watched see (fun laws _ => L laws.length) hold = L :=
  funext fun n => congrArg L (length_play _ n)

@[simp] theorem length_heldDuring (hold : List Law → α) (laws : List Law) :
    (heldDuring hold laws).length = laws.length + 1 := by simp [heldDuring]

@[simp] theorem length_seenDuring (see : List α → τ) (hold : List Law → α) (laws : List Law) :
    (seenDuring see hold laws).length = laws.length + 1 := by simp [seenDuring]

theorem heldDuring_concat (hold : List Law → α) (laws : List Law) (law : Law) :
    heldDuring hold (laws ++ [law]) = heldDuring hold laws ++ [hold (laws ++ [law])] :=
  during_concat hold laws law

/-- The pictures held before the last law was told, and the present one. -/
theorem heldDuring_eq (hold : List Law → α) (laws : List Law) :
    heldDuring hold laws = ((List.range laws.length).map fun n => hold (laws.take n)) ++ [hold laws] := by
  rw [heldDuring, List.range_succ, List.map_append]
  simp

theorem getElem?_seenDuring (see : List α → τ) (hold : List Law → α) (laws more : List Law) :
    (seenDuring see hold (laws ++ more))[laws.length]? = some (see (heldDuring hold laws)) :=
  getElem?_during (fun laws => see (heldDuring hold laws)) laws more

/-- While somebody rests, the same picture is held again and again. -/
theorem heldDuring_rest {hold : List Law → α} {before : List Law} {nothing : Law} {e : ℕ}
    (rests : ∀ j ≤ e, hold (before ++ List.replicate j nothing) = hold before) (j : ℕ) (le : j ≤ e) :
    heldDuring hold (before ++ List.replicate j nothing) =
      ((List.range before.length).map fun n => hold (before.take n)) ++ List.replicate (j + 1) (hold before) := by
  induction j with
  | zero => simpa using heldDuring_eq hold before
  | succ j ih =>
    have next : before ++ List.replicate j nothing ++ [nothing] = before ++ List.replicate (j + 1) nothing := by
      rw [List.replicate_succ', List.append_assoc]
    rw [← next, heldDuring_concat, ih (by omega), next, rests (j + 1) le, List.append_assoc, ← List.replicate_succ']

theorem take_seenDuring (see : List α → τ) (hold : List Law → α) (laws more : List Law) :
    (seenDuring see hold (laws ++ more)).take (laws.length + 1) = seenDuring see hold laws :=
  take_during (fun laws => see (heldDuring hold laws)) laws more

/-- After a past of any kind, whoever rests at one picture is found out after some time, up to the class of the
picture. -/
def FindsOut (see : List α → τ) (cls : α → κ) : Prop :=
  ∀ s, ∃ e, ∀ (past past' : List α) (x y : α), past.length = s → past'.length = s →
    (∀ j ≤ e, see (past ++ List.replicate (j + 1) x) = see (past' ++ List.replicate (j + 1) y)) → cls x = cls y

/-- After a common past without them, resting at one of two pictures of the same class looks like resting at the
other. -/
def Blind (see : List α → τ) (cls : α → κ) : Prop :=
  ∀ (past : List α) (x y : α), cls x = cls y → x ∉ past → y ∉ past →
    ∀ k, see (past ++ List.replicate k x) = see (past ++ List.replicate k y)

/-! ## The run from some history on -/

/-- The histories from `before` on when each law is chosen from the history. -/
def playFrom (reply : List Law → Law) (before : List Law) : ℕ → List Law
  | 0 => before
  | n + 1 => playFrom reply before n ++ [reply (playFrom reply before n)]

theorem playFrom_nil (reply : List Law → Law) (n : ℕ) : playFrom reply [] n = play reply n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [playFrom, ih, play]

theorem playFrom_add (reply : List Law → Law) (before : List Law) (k n : ℕ) :
    playFrom reply before (k + n) = playFrom reply (playFrom reply before k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, playFrom, ih, playFrom]

theorem playFrom_congr {reply reply' : List Law → Law} {before : List Law}
    (same : ∀ n, reply (playFrom reply' before n) = reply' (playFrom reply' before n)) (n : ℕ) :
    playFrom reply before n = playFrom reply' before n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [playFrom, ih, same, playFrom]

theorem prefix_playFrom (reply : List Law → Law) (before : List Law) (n : ℕ) :
    ∃ more, playFrom reply before n = before ++ more := by
  induction n with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    obtain ⟨more, same⟩ := ih
    exact ⟨more ++ [reply (playFrom reply before n)], by rw [playFrom, same, List.append_assoc]⟩

/-- The stages, counted from `before` on, at which the picture changes. -/
def changesFrom (hold : List Law → α) (reply : List Law → Law) (before : List Law) : Set ℕ :=
  {n | hold (playFrom reply before (n + 1)) ≠ hold (playFrom reply before n)}

open Classical in
/-- A change before stage `k` is counted besides all later ones. -/
theorem changesFrom_split (hold : List Law → α) (reply : List Law → Law) (before : List Law) (k : ℕ) :
    (changesFrom hold reply (playFrom reply before k)).encard +
        (if ∃ n < k, n ∈ changesFrom hold reply before then 1 else 0) ≤ (changesFrom hold reply before).encard := by
  have later : (k + ·) '' changesFrom hold reply (playFrom reply before k) ⊆ changesFrom hold reply before := by
    rintro _ ⟨n, changed, rfl⟩
    change hold (playFrom reply before (k + (n + 1))) ≠ hold (playFrom reply before (k + n))
    rw [playFrom_add reply before k (n + 1), playFrom_add reply before k n]
    exact changed
  have size : ((k + ·) '' changesFrom hold reply (playFrom reply before k)).encard =
      (changesFrom hold reply (playFrom reply before k)).encard := (add_right_injective k).encard_image _
  split
  · next early =>
    obtain ⟨n, less, changed⟩ := early
    have new : n ∉ (k + ·) '' changesFrom hold reply (playFrom reply before k) := by
      rintro ⟨j, _, equal⟩
      simp only at equal
      omega
    rw [← size, ← encard_insert_of_notMem new]
    exact encard_le_encard (insert_subset changed later)
  · rw [add_zero, ← size]
    exact encard_le_encard later

/-- If the picture is another one after `k` stages, it has changed before. -/
theorem exists_mem_changesFrom {hold : List Law → α} {reply : List Law → Law} {before : List Law} {k : ℕ}
    (different : hold (playFrom reply before k) ≠ hold before) : ∃ n < k, n ∈ changesFrom hold reply before := by
  by_contra none
  push Not at none
  refine different ?_
  have constant (n : ℕ) (le : n ≤ k) : hold (playFrom reply before n) = hold before := by
    induction n with
    | zero => rfl
    | succ n ih => exact (not_not.mp (none n (by omega))).trans (ih (by omega))
  exact constant k le_rfl

/-! ## What is left, and what it is worth -/

section Classes

variable [Fintype α]

open Classical in
/-- The pictures of the worlds that are still possible. -/
noncomputable def remaining (Sat : World → Law → Prop) (picture : World → α) (laws : List Law) : Finset α :=
  Finset.univ.filter fun p => ∃ w ∈ possible Sat laws, picture w = p

theorem mem_remaining {Sat : World → Law → Prop} {picture : World → α} {laws : List Law} {p : α} :
    p ∈ remaining Sat picture laws ↔ ∃ w ∈ possible Sat laws, picture w = p := by
  simp [remaining]

theorem remaining_append_subset (Sat : World → Law → Prop) (picture : World → α) (laws more : List Law) :
    remaining Sat picture (laws ++ more) ⊆ remaining Sat picture laws := by
  intro p member
  obtain ⟨w, still, same⟩ := mem_remaining.mp member
  exact mem_remaining.mpr
    ⟨w, mem_possible.mpr fun law inside => mem_possible.mp still law (List.mem_append_left _ inside), same⟩

variable [Fintype κ]

open Classical in
/-- The harmonic numbers of the sizes of all classes, added up. -/
noncomputable def classPrice (cls : α → κ) (S : Finset α) : ℝ≥0∞ :=
  ∑ c, harmonicSum (S.filter fun p => cls p = c).card

omit [Fintype α] in
theorem classPrice_mono (cls : α → κ) : Monotone (classPrice cls) := by
  classical
  intro _ _ sub
  unfold classPrice
  exact Finset.sum_le_sum fun _ _ => harmonicSum_mono (Finset.card_le_card (Finset.filter_subset_filter _ sub))

omit [Fintype α] in
theorem classPrice_ne_top (cls : α → κ) (S : Finset α) : classPrice cls S ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => harmonicSum_ne_top _

omit [Fintype α] in
open Classical in
/-- To lose one of `k` pictures of a class lowers the price by `1/k`. -/
theorem classPrice_erase (cls : α → κ) {S : Finset α} {p : α} (member : p ∈ S) :
    classPrice cls S = classPrice cls (S.erase p) + ((S.filter fun q => cls q = cls p).card : ℝ≥0∞)⁻¹ := by
  have here : p ∈ S.filter fun q => cls q = cls p := Finset.mem_filter.mpr ⟨member, rfl⟩
  have smaller : (S.erase p).filter (fun q => cls q = cls p) = (S.filter fun q => cls q = cls p).erase p := by
    ext q
    simp [and_assoc]
  have others (c : κ) (other : c ≠ cls p) :
      (S.erase p).filter (fun q => cls q = c) = S.filter fun q => cls q = c := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, inside⟩, same⟩ => ⟨inside, same⟩,
      fun ⟨inside, same⟩ => ⟨⟨fun equal => other (by rw [← same, equal]), inside⟩, same⟩⟩
  have positive : 0 < (S.filter fun q => cls q = cls p).card := Finset.card_pos.mpr ⟨p, here⟩
  have rest : ∑ c ∈ Finset.univ.erase (cls p), harmonicSum ((S.erase p).filter fun q => cls q = c).card =
      ∑ c ∈ Finset.univ.erase (cls p), harmonicSum (S.filter fun q => cls q = c).card :=
    Finset.sum_congr rfl fun c member => by rw [others c (Finset.ne_of_mem_erase member)]
  obtain ⟨k, size⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  rw [classPrice, classPrice, ← Finset.add_sum_erase _ _ (Finset.mem_univ (cls p)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (cls p)), rest, smaller, Finset.card_erase_of_mem here,
    size, Nat.succ_sub_one, harmonicSum_succ, add_right_comm]

omit [Fintype α] in
theorem classPrice_singleton (cls : α → κ) {S : Finset α} (one : S.card = 1) : classPrice cls S = 1 := by
  classical
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp one
  rw [classPrice_erase cls (Finset.mem_singleton_self p)]
  have only : ({p} : Finset α).filter (fun q => cls q = cls p) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    rfl
  rw [only]
  simp [classPrice, harmonicSum]

end Classes

/-! ## Sources that never exclude everything -/

section Careful

variable [Fintype α] {ι : Type uI} {avoids : ι → α → Prop} {Sat : World → Law → Prop} {picture : World → α}
  {exclude : ι → Law} {nothing : Law}

/-- A source that tells nothing new or takes something away without which a possible picture is left. -/
def Careful (avoids : ι → α → Prop) (Sat : World → Law → Prop) (picture : World → α) (exclude : ι → Law) (nothing : Law)
    (source : List Law → List τ → Law) : Prop :=
  ∀ laws known, source laws known = nothing ∨
    ∃ i, source laws known = exclude i ∧ ∃ q ∈ remaining Sat picture laws, avoids i q

variable (excludes : ∀ w i, Sat w (exclude i) ↔ avoids i (picture w)) (idle : ∀ w, Sat w nothing)

include idle in
theorem remaining_append_nothing (laws : List Law) (j : ℕ) :
    remaining Sat picture (laws ++ List.replicate j nothing) = remaining Sat picture laws := by
  refine (remaining_append_subset Sat picture laws _).antisymm fun p member => ?_
  obtain ⟨w, still, same⟩ := mem_remaining.mp member
  refine mem_remaining.mpr ⟨w, mem_possible.mpr fun law inside => ?_, same⟩
  rcases List.mem_append.mp inside with old | new
  · exact mem_possible.mp still law old
  · rw [List.eq_of_mem_replicate new]
    exact idle w

include excludes in
open Classical in
/-- What is left when something is taken away: the pictures that avoid it. -/
theorem remaining_append_taken (laws : List Law) (i : ι) :
    remaining Sat picture (laws ++ [exclude i]) = (remaining Sat picture laws).filter (avoids i) := by
  ext q
  rw [Finset.mem_filter, mem_remaining, mem_remaining]
  constructor
  · rintro ⟨w, still, rfl⟩
    exact ⟨⟨w, mem_possible.mpr fun law inside => mem_possible.mp still law (List.mem_append_left _ inside), rfl⟩,
      (excludes w i).mp (mem_possible.mp still _ (by simp))⟩
  · rintro ⟨⟨w, still, rfl⟩, other⟩
    refine ⟨w, mem_possible.mpr fun law inside => ?_, rfl⟩
    rcases List.mem_append.mp inside with old | new
    · exact mem_possible.mp still law old
    · rw [List.mem_singleton.mp new]
      exact (excludes w i).mpr other

open Classical in
/-- If the pictures themselves are taken away, one is missing. -/
theorem remaining_append_exclude {exclude : α → Law} (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p)
    (laws : List Law) (p : α) :
    remaining Sat picture (laws ++ [exclude p]) = (remaining Sat picture laws).erase p := by
  rw [remaining_append_taken (avoids := fun p q => q ≠ p) excludes]
  ext q
  simp [and_comm]

include excludes idle in
/-- What a careful source tells can be satisfied, whatever becomes known. -/
theorem Careful.satisfiable [Nonempty World] {source : List Law → List τ → Law}
    (careful : Careful avoids Sat picture exclude nothing source) (tell : List Law → τ) :
    Satisfiable Sat (sourceOf fun laws => source laws (during tell laws)) := by
  classical
  set L := sourceOf fun laws => source laws (during tell laws) with hL
  have told (n : ℕ) : L n = source (history L n) (during tell (history L n)) := by
    rw [hL, history_sourceOf]
    rfl
  let left (n : ℕ) : Finset α := remaining Sat picture (history L n)
  have shrink (n : ℕ) : left (n + 1) ⊆ left n := by
    change remaining Sat picture (history L (n + 1)) ⊆ _
    rw [history_succ]
    exact remaining_append_subset _ _ _ _
  have nonempty (n : ℕ) : (left n).Nonempty := by
    induction n with
    | zero =>
      obtain ⟨w⟩ := ‹Nonempty World›
      exact ⟨picture w, mem_remaining.mpr ⟨w, by simp [mem_possible], rfl⟩⟩
    | succ n ih =>
      change (remaining Sat picture (history L (n + 1))).Nonempty
      rw [history_succ, told n]
      rcases careful (history L n) (during tell (history L n)) with quiet | ⟨i, law, q, member, other⟩
      · have same := remaining_append_nothing (Sat := Sat) (picture := picture) idle (history L n) 1
        rw [List.replicate_one] at same
        rw [quiet, same]
        exact ih
      · rw [law, remaining_append_taken excludes]
        exact ⟨q, Finset.mem_filter.mpr ⟨member, other⟩⟩
  -- a decreasing sequence of nonempty finite sets has a common member
  obtain ⟨p, always⟩ : ∃ p, ∀ n, p ∈ left n := by
    by_contra none
    push Not at none
    choose n gone using none
    let last := Finset.univ.sup n
    obtain ⟨p, member⟩ := nonempty last
    have anti : Antitone left := antitone_nat_of_succ_le shrink
    exact gone p (anti (Finset.le_sup (Finset.mem_univ p)) member)
  obtain ⟨w, _, same⟩ := (mem_remaining (Sat := Sat) (picture := picture)).mp (always 0)
  refine ⟨w, fun n => ?_⟩
  rw [told n]
  obtain quiet | ⟨i, law, _⟩ := careful (history L n) (during tell (history L n))
  · rw [quiet]
    exact idle w
  · rw [law, excludes, same]
    have := always (n + 1)
    change p ∈ remaining Sat picture (history L (n + 1)) at this
    rw [history_succ, told n, law, remaining_append_taken excludes] at this
    exact (Finset.mem_filter.mp this).2

end Careful

/-! ## The source that waits and excludes the most probable picture -/

section Wait

variable {cls : α → κ} {see : List α → τ}

/-- The signals from stage `s` to stage `s + e` are those of somebody who rests at a picture of class `c`. -/
def LooksLike (see : List α → τ) (cls : α → κ) (s e : ℕ) (seen : List τ) (c : κ) : Prop :=
  ∃ (past : List α) (x : α), past.length = s ∧ cls x = c ∧
    ∀ j ≤ e, seen[s + j]? = some (see (past ++ List.replicate (j + 1) x))

open Classical in
/-- The pictures left in the class that the signals show; some other class if they show none that is left. -/
noncomputable def suspects (see : List α → τ) (cls : α → κ) (s e : ℕ) (S : Finset α) (seen : List τ) : Finset α :=
  if shown : ∃ c, LooksLike see cls s e seen c ∧ (S.filter fun p => cls p = c).Nonempty then
    S.filter fun p => cls p = shown.choose
  else if left : ∃ p, p ∈ S then S.filter fun p => cls p = cls left.choose else ∅

open Classical in
theorem suspects_eq (see : List α → τ) (cls : α → κ) (s e : ℕ) {S : Finset α} (left : S.Nonempty) (seen : List τ) :
    ∃ p ∈ S, suspects see cls s e S seen = S.filter fun q => cls q = cls p := by
  unfold suspects
  split
  · next shown =>
    obtain ⟨p, member⟩ := shown.choose_spec.2
    obtain ⟨inside, same⟩ := Finset.mem_filter.mp member
    exact ⟨p, inside, by rw [same]⟩
  · have some : ∃ p, p ∈ S := left
    exact ⟨some.choose, some.choose_spec, by rw [dite_eq_left some]⟩

open Classical in
/-- Whoever rests at a possible picture is a suspect. -/
theorem mem_suspects {s e : ℕ} (finds : ∀ (past past' : List α) (x y : α), past.length = s → past'.length = s →
      (∀ j ≤ e, see (past ++ List.replicate (j + 1) x) = see (past' ++ List.replicate (j + 1) y)) → cls x = cls y)
    {S : Finset α} {x : α} (member : x ∈ S) {seen : List τ} {past : List α} (long : past.length = s)
    (rests : ∀ j ≤ e, seen[s + j]? = some (see (past ++ List.replicate (j + 1) x))) :
    x ∈ suspects see cls s e S seen := by
  have shown : ∃ c, LooksLike see cls s e seen c ∧ (S.filter fun p => cls p = c).Nonempty :=
    ⟨cls x, ⟨past, x, long, rfl, rests⟩, x, Finset.mem_filter.mpr ⟨member, rfl⟩⟩
  rw [suspects, dite_eq_left shown]
  obtain ⟨⟨past', y, long', same, rests'⟩, _⟩ := shown.choose_spec
  refine Finset.mem_filter.mpr ⟨member, ?_⟩
  rw [← same]
  exact finds past past' x y long long' fun j le =>
    Option.some.inj ((rests j le).symm.trans (rests' j le))

/-- Whoever has rested since this history is a suspect. -/
theorem mem_suspects_of_rest {hold : List Law → α} {before : List Law} {nothing : Law} {e : ℕ}
    (found : ∀ (past past' : List α) (x y : α), past.length = before.length → past'.length = before.length →
      (∀ j ≤ e, see (past ++ List.replicate (j + 1) x) = see (past' ++ List.replicate (j + 1) y)) → cls x = cls y)
    {S : Finset α} (possible : hold before ∈ S)
    (rests : ∀ j ≤ e, hold (before ++ List.replicate j nothing) = hold before) :
    hold before ∈ suspects see cls before.length e S (seenDuring see hold (before ++ List.replicate e nothing)) := by
  refine mem_suspects found possible
    (past := (List.range before.length).map fun n => hold (before.take n)) (by simp) fun j le => ?_
  have cut : before ++ List.replicate e nothing =
      (before ++ List.replicate j nothing) ++ List.replicate (e - j) nothing := by
    rw [List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' le]
  have here := getElem?_seenDuring see hold (before ++ List.replicate j nothing) (List.replicate (e - j) nothing)
  rw [← cut, heldDuring_rest rests j le] at here
  simpa using here

end Wait

section Round

variable {ι : Type uI}

open Classical in
/-- **One round of a source.**  Wait for `e` stages, take away the victim that belongs to the suspects, and go on as
planned for them. -/
noncomputable def round (suspect : List τ → Finset ι) (exclude : ι → Law) (nothing : Law) (before : List Law) (e : ℕ)
    (victim : Finset ι → ι) (next : Finset ι → List Law → List τ → Law) (laws : List Law) (known : List τ) : Law :=
  if laws.length ≤ before.length + e then
    if laws = before ++ List.replicate e nothing then
      exclude (victim (suspect (known.take (before.length + e + 1))))
    else nothing
  else next (suspect (known.take (before.length + e + 1))) laws known

variable {suspect : List τ → Finset ι}

/-- What a source in a round tells, if its parts do. -/
theorem round_cases {exclude : ι → Law} {nothing : Law} {before : List Law} {e : ℕ}
    {victim : Finset ι → ι} {next : Finset ι → List Law → List τ → Law} (P : List Law → Law → Prop)
    (quiet : ∀ laws, P laws nothing) (now : ∀ C, P (before ++ List.replicate e nothing) (exclude (victim C)))
    (later : ∀ C laws known, P laws (next C laws known)) (laws : List Law) (known : List τ) :
    P laws (round suspect exclude nothing before e victim next laws known) := by
  unfold round
  split
  · split
    · next equal => exact equal ▸ now _
    · exact quiet laws
  · exact later _ laws known

open Classical in
/-- **What a round costs.**  If it is sure that the picture is given up during the round, this is one change besides all
that follow. -/
theorem round_changes_le {exclude : ι → Law} {nothing : Law} {before : List Law} {e : ℕ}
    (victim : Finset ι → ι) (next : Finset ι → List Law → List τ → Law) {hold : List Law → α} (tell : List Law → τ)
    {C : Finset ι} (suspected : suspect (during tell (before ++ List.replicate e nothing)) = C) {hit : Prop}
    (sure : hit → (∀ j ≤ e, hold (before ++ List.replicate j nothing) = hold before) →
      hold (before ++ List.replicate e nothing ++ [exclude (victim C)]) ≠ hold before) :
    (changesFrom hold (fun laws => next C laws (during tell laws))
        (before ++ List.replicate e nothing ++ [exclude (victim C)])).encard + (if hit then 1 else 0) ≤
    (changesFrom hold (fun laws => round suspect exclude nothing before e victim next laws (during tell laws))
      before).encard := by
  set waited := before ++ List.replicate e nothing with hw
  set told := waited ++ [exclude (victim C)] with ht
  have long : waited.length = before.length + e := by simp [hw]
  set reply : List Law → Law :=
    fun laws => round suspect exclude nothing before e victim next laws (during tell laws) with hreply
  -- first nothing is told, and then the victim is taken away
  have quiet (j : ℕ) (le : j ≤ e) : playFrom reply before j = before ++ List.replicate j nothing := by
    induction j with
    | zero => simp [playFrom]
    | succ j ih =>
      have short : (before ++ List.replicate j nothing).length < before.length + e := by simp; omega
      have other : before ++ List.replicate j nothing ≠ before ++ List.replicate e nothing := fun equal => by
        rw [equal, ← hw, long] at short
        omega
      have still : reply (before ++ List.replicate j nothing) = nothing := by
        simp only [hreply, round]
        rw [ite_eq_left short.le, ite_eq_right other]
      rw [playFrom, ih (by omega), still, List.replicate_succ', List.append_assoc]
  have entire : (during tell waited).take (before.length + e + 1) = during tell waited :=
    List.take_of_length_le (by simp [long])
  have first : playFrom reply before (e + 1) = told := by
    have last : reply waited = exclude (victim C) := by
      simp only [hreply, round]
      rw [ite_eq_left long.le, entire, suspected, ite_eq_left hw]
    rw [playFrom, quiet e le_rfl, ← hw, last]
  -- after that the source goes on as planned for these suspects
  have later : changesFrom hold reply told = changesFrom hold (fun laws => next C laws (during tell laws)) told := by
    have agree := playFrom_congr (reply := reply) (reply' := fun laws => next C laws (during tell laws))
      (before := told) fun n => by
        obtain ⟨more, same⟩ := prefix_playFrom (fun laws => next C laws (during tell laws)) told n
        rw [same]
        have shape : told ++ more = waited ++ ([exclude (victim C)] ++ more) := by simp [ht]
        have beyond : ¬ (told ++ more).length ≤ before.length + e := by simp [ht, long]
        have known : (during tell (told ++ more)).take (before.length + e + 1) = during tell waited := by
          rw [shape, ← long]
          exact take_during tell waited _
        simp only [hreply, round]
        rw [ite_eq_right beyond, known, suspected]
    simp only [changesFrom, agree]
  have split := changesFrom_split hold reply before (e + 1)
  rw [first, later] at split
  refine le_trans (add_le_add le_rfl ?_) split
  by_cases here : hit
  · rw [ite_eq_left here, ite_eq_left]
    by_contra none
    push Not at none
    have rests (j : ℕ) (le : j ≤ e + 1) : hold (playFrom reply before j) = hold before := by
      by_contra different
      obtain ⟨n, less, changed⟩ := exists_mem_changesFrom different
      exact none n (by omega) changed
    refine sure here (fun j le => ?_) ?_
    · rw [← quiet j le]
      exact rests j (by omega)
    · rw [← first]
      exact rests (e + 1) le_rfl
  · rw [ite_eq_right here]
    exact zero_le

end Round

section LowerBound

variable [Fintype α] {Ω : Type uO} [MeasurableSpace Ω]

/-- Whatever is said about the pictures held during a given history is an event. -/
theorem measurableSet_heldDuring {hold : Ω → List Law → α}
    (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p}) (laws : List Law) (P : List α → Prop) :
    MeasurableSet {ω | P (heldDuring (hold ω) laws)} := by
  have list (ω : Ω) : heldDuring (hold ω) laws = List.ofFn fun i : Fin (laws.length + 1) => hold ω (laws.take i) := by
    rw [heldDuring, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have parts : {ω | P (heldDuring (hold ω) laws)} = ⋃ g ∈ {g : Fin (laws.length + 1) → α | P (List.ofFn g)},
      ⋂ i : Fin (laws.length + 1), {ω | hold ω (laws.take i) = g i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop, list]
    constructor
    · exact fun holds => ⟨_, holds, fun _ => rfl⟩
    · rintro ⟨g, holds, same⟩
      rwa [show (fun i : Fin (laws.length + 1) => hold ω (laws.take i)) = g from funext same]
  rw [parts]
  exact MeasurableSet.biUnion (to_countable _) fun g _ => MeasurableSet.iInter fun i => measurable _ _

theorem measurableSet_hold {hold : Ω → List Law → α}
    (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p}) (laws : List Law) (P : α → Prop) :
    MeasurableSet {ω | P (hold ω laws)} := by
  have parts : {ω | P (hold ω laws)} = ⋃ p ∈ {p | P p}, {ω | hold ω laws = p} := by
    ext ω
    simp
  rw [parts]
  exact MeasurableSet.biUnion (to_countable _) fun p _ => measurable _ _

omit [Fintype α] in
theorem seenDuring_eq (see : List α → τ) (hold : List Law → α) (laws : List Law) :
    seenDuring see hold laws =
      (List.range (laws.length + 1)).map fun n => see ((heldDuring hold laws).take (n + 1)) := by
  rw [seenDuring]
  refine List.map_congr_left fun n member => ?_
  have le : n ≤ laws.length := Nat.lt_succ_iff.mp (List.mem_range.mp member)
  congr 1
  rw [heldDuring, heldDuring, ← List.map_take, List.take_range, List.length_take, min_eq_left le,
    min_eq_left (by omega)]
  refine List.map_congr_left fun j inside => ?_
  rw [List.take_take, min_eq_left (Nat.lt_succ_iff.mp (List.mem_range.mp inside))]

/-- What a source makes of the signals is an event. -/
theorem measurableSet_seenDuring (see : List α → τ) {hold : Ω → List Law → α}
    (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p}) (laws : List Law) (P : List τ → Prop) :
    MeasurableSet {ω | P (seenDuring see (hold ω) laws)} := by
  have := measurableSet_heldDuring measurable laws fun ps =>
    P ((List.range (laws.length + 1)).map fun n => see (ps.take (n + 1)))
  simpa only [seenDuring_eq] using this

variable {ι : Type uI} [Fintype ι] {avoids : ι → α → Prop} {Sat : World → Law → Prop} {picture : World → α}
  {exclude : ι → Law} {nothing : Law} {μ : Measure Ω}

omit [Fintype α] in
/-- **What a round costs on average.**  The outcomes are divided by the suspects of the source.  In each part the
outcomes for which the picture is sure to be given up during the round count one change, and later changes are added. -/
theorem sum_round_le {hold : Ω → List Law → α} (tell : Ω → List Law → τ) {before : List Law} {e : ℕ}
    {suspect : List τ → Finset ι}
    (mS : ∀ C, MeasurableSet {ω | suspect (during (tell ω) (before ++ List.replicate e nothing)) = C})
    {E : Set Ω} (mE : MeasurableSet E) {victim : Finset ι → ι} (next : Finset ι → List Law → List τ → Law)
    {hit : Finset ι → Set Ω} (mH : ∀ C, MeasurableSet (hit C))
    (sure : ∀ C, ∀ᵐ ω ∂μ, ω ∈ hit C → suspect (during (tell ω) (before ++ List.replicate e nothing)) = C →
      (∀ j ≤ e, hold ω (before ++ List.replicate j nothing) = hold ω before) →
      hold ω (before ++ List.replicate e nothing ++ [exclude (victim C)]) ≠ hold ω before) :
    let suspected (C : Finset ι) : Set Ω :=
      {ω | suspect (during (tell ω) (before ++ List.replicate e nothing)) = C}
    ∑ C, (μ (E ∩ suspected C ∩ hit C) +
        ∫⁻ ω in E ∩ suspected C, ((changesFrom (hold ω) (fun laws => next C laws (during (tell ω) laws))
          (before ++ List.replicate e nothing ++ [exclude (victim C)])).encard : ℝ≥0∞) ∂μ) ≤
      ∫⁻ ω in E, ((changesFrom (hold ω) (fun laws =>
        round suspect exclude nothing before e victim next laws (during (tell ω) laws)) before).encard : ℝ≥0∞) ∂μ := by
  classical
  intro suspected
  have mF (C : Finset ι) : MeasurableSet (E ∩ suspected C) := mE.inter (mS C)
  have cover : E = ⋃ C ∈ (Finset.univ : Finset (Finset ι)), E ∩ suspected C := by
    ext ω
    simp [suspected]
  have apart : ((Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint fun C => E ∩ suspected C := by
    intro C _ C' _ different
    exact Set.disjoint_left.mpr fun ω here there => different (here.2.symm.trans there.2)
  conv_rhs => rw [cover, lintegral_biUnion_finset apart fun C _ => mF C]
  refine Finset.sum_le_sum fun C _ => ?_
  have value : μ (E ∩ suspected C ∩ hit C) = ∫⁻ ω in E ∩ suspected C, (hit C).indicator 1 ω ∂μ := by
    rw [lintegral_indicator_one (mH C), Measure.restrict_apply (mH C), inter_comm]
  rw [value]
  refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_of_ae (sure C), ae_restrict_mem (mF C)] with ω sure member
  have enough := round_changes_le (exclude := exclude) (nothing := nothing) victim next (tell ω) member.2
    (hit := ω ∈ hit C) fun here rests => sure here member.2 rests
  have cast := ENat.toENNReal_le.mpr enough
  rw [ENat.toENNReal_add, add_comm] at cast
  refine le_trans (add_le_add ?_ le_rfl) cast
  by_cases here : ω ∈ hit C
  · rw [Set.indicator_of_mem here, ite_eq_left here]
    simp
  · rw [Set.indicator_of_notMem here]
    exact zero_le

omit [Fintype α] in
/-- An event is divided by the values of a function that has finitely many. -/
theorem sum_measure_fibres {f : Ω → Finset ι} (mf : ∀ C, MeasurableSet {ω | f ω = C}) {E : Set Ω}
    (mE : MeasurableSet E) : ∑ C, μ (E ∩ {ω | f ω = C}) = μ E := by
  classical
  let F (C : Finset ι) : Set Ω := E ∩ {ω | f ω = C}
  have apart : ((Finset.univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint F := fun C _ C' _ different =>
    Set.disjoint_left.mpr fun ω here there => different (here.2.symm.trans there.2)
  change ∑ C, μ (F C) = μ E
  rw [← measure_biUnion_finset apart fun C _ => mE.inter (mf C)]
  congr 1
  ext ω
  simp [F]

open Classical in
/-- The outcomes for which taking `i` away is sure to end the picture: it relies on `i`, or it does not rely on as many
suspects as somebody who has rested. -/
def struck (avoids : ι → α → Prop) (k : ℕ) (hold : Ω → List Law → α) (laws : List Law) (C : Finset ι) (i : ι) : Set Ω :=
  {ω | (C.filter fun j => ¬ avoids j (hold ω laws)).card < k ∨ ¬ avoids i (hold ω laws)}

omit [Fintype ι] in
/-- **The most probable suspect.**  If everybody relies on `k` of the suspects, there is one whose loss strikes with
probability at least `k` over their number. -/
theorem exists_likely {hold : Ω → List Law → α} (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    {laws : List Law} {C : Finset ι} {k : ℕ} (nonempty : C.Nonempty) (enough : k ≤ C.card) (F : Set Ω) :
    ∃ i ∈ C, μ F * (k * (C.card : ℝ≥0∞)⁻¹) ≤ μ (F ∩ struck avoids k hold laws C i) := by
  classical
  have positive : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr nonempty).ne'
  have mStruck (i : ι) : MeasurableSet (struck avoids k hold laws C i) := measurableSet_hold measurable laws fun p =>
    (C.filter fun j => ¬ avoids j p).card < k ∨ ¬ avoids i p
  -- every outcome is struck by at least `k` of them
  have often : (k : ℝ≥0∞) * μ F ≤ ∑ i ∈ C, μ (F ∩ struck avoids k hold laws C i) := by
    calc (k : ℝ≥0∞) * μ F = ∫⁻ _ω in F, k ∂μ := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω in F, ∑ i ∈ C, (struck avoids k hold laws C i).indicator 1 ω ∂μ := by
          refine lintegral_mono fun ω => ?_
          have count : ∑ i ∈ C, (struck avoids k hold laws C i).indicator (1 : Ω → ℝ≥0∞) ω =
              ((C.filter fun i => ω ∈ struck avoids k hold laws C i).card : ℝ≥0∞) := by
            simp only [Set.indicator_apply, Pi.one_apply]
            rw [Finset.sum_boole]
          rw [count]
          refine Nat.cast_le.mpr ?_
          by_cases few : (C.filter fun j => ¬ avoids j (hold ω laws)).card < k
          · have all : (C.filter fun i => ω ∈ struck avoids k hold laws C i) = C :=
              Finset.filter_true_of_mem fun i _ => Or.inl few
            rw [all]
            exact enough
          · exact (not_lt.mp few).trans (Finset.card_le_card fun i member =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, Or.inr (Finset.mem_filter.mp member).2⟩)
      _ = _ := by
          rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (mStruck i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_indicator_one (mStruck i), Measure.restrict_apply (mStruck i), inter_comm]
  by_contra all
  push Not at all
  have less := ENNReal.sum_lt_sum_of_nonempty nonempty all
  rw [Finset.sum_const, nsmul_eq_mul] at less
  refine absurd often (not_le.mpr (less.trans_le (le_of_eq ?_)))
  calc (C.card : ℝ≥0∞) * (μ F * (k * (C.card : ℝ≥0∞)⁻¹)) = ((C.card : ℝ≥0∞) * (C.card : ℝ≥0∞)⁻¹) * (k * μ F) := by ring
    _ = k * μ F := by rw [ENNReal.mul_inv_cancel positive (ENNReal.natCast_ne_top _), one_mul]

open Classical in
/-- **Whoever rests is exposed.**  After this history, the picture of somebody who rests for `e` stages relies on at least
`k` of the suspects that the source finds in what is known by then.  Each of them can be taken away, some possible
picture relies on it, and taking away one of `n` suspects lowers the worth of the possible pictures by at most `k/n`. -/
structure Exposed (avoids : ι → α → Prop) (Sat : World → Law → Prop) (picture : World → α) (nothing : Law)
    (hold : Ω → List Law → α) (tell : Ω → List Law → τ) (worth : Finset α → ℝ≥0∞) (k : ℕ) (before : List Law) (e : ℕ)
    (suspect : List τ → Finset ι) : Prop where
  measurable : ∀ C, MeasurableSet {ω | suspect (during (tell ω) (before ++ List.replicate e nothing)) = C}
  found : ∀ ω, hold ω before ∈ remaining Sat picture before →
    (∀ j ≤ e, hold ω (before ++ List.replicate j nothing) = hold ω before) →
    k ≤ ((suspect (during (tell ω) (before ++ List.replicate e nothing))).filter fun i => ¬ avoids i (hold ω before)).card
  someone : ∀ ω, (suspect (during (tell ω) (before ++ List.replicate e nothing))).Nonempty ∧
    k ≤ (suspect (during (tell ω) (before ++ List.replicate e nothing))).card
  loses : ∀ ω, ∀ i ∈ suspect (during (tell ω) (before ++ List.replicate e nothing)),
    (∃ q ∈ remaining Sat picture before, avoids i q) ∧ (∃ q ∈ remaining Sat picture before, ¬ avoids i q) ∧
      worth (remaining Sat picture before) ≤ worth ((remaining Sat picture before).filter (avoids i)) +
        k * ((suspect (during (tell ω) (before ++ List.replicate e nothing))).card : ℝ≥0∞)⁻¹

/-- One round of the source after another: it waits until a resting agent is exposed, and then it takes away the most
probable suspect. -/
theorem exists_source_from [Nonempty ι] (excludes : ∀ w i, Sat w (exclude i) ↔ avoids i (picture w))
    (idle : ∀ w, Sat w nothing) {hold : Ω → List Law → α} (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws)
    {tell : Ω → List Law → τ} {worth : Finset α → ℝ≥0∞} {k : ℕ}
    (exposed : ∀ before, (remaining Sat picture before).Nonempty → worth (remaining Sat picture before) ≤ 1 ∨
      ∃ e suspect, Exposed avoids Sat picture nothing hold tell worth k before e suspect) (n : ℕ) :
    ∀ before : List Law, (remaining Sat picture before).Nonempty → (remaining Sat picture before).card ≤ n →
      ∀ E, MeasurableSet E →
      ∃ source : List Law → List τ → Law, Careful avoids Sat picture exclude nothing source ∧
        μ E * worth (remaining Sat picture before) ≤
          ∫⁻ ω in E, ((changesFrom (hold ω) (fun laws => source laws (during (tell ω) laws)) before).encard :
            ℝ≥0∞) ∂μ + μ E := by
  classical
  induction n with
  | zero => exact fun before some size => absurd (Finset.card_pos.mpr some) (by omega)
  | succ n ih =>
    intro before some size E mE
    set S := remaining Sat picture before with hS
    rcases exposed before some with cheap | ⟨e, suspect, exposed⟩
    · refine ⟨fun _ _ => nothing, fun _ _ => Or.inl rfl, ?_⟩
      calc μ E * worth S ≤ μ E * 1 := mul_le_mul_right cheap _
        _ ≤ _ := by rw [mul_one]; exact le_add_self
    let told (i : ι) : List Law := before ++ List.replicate e nothing ++ [exclude i]
    have left : remaining Sat picture (before ++ List.replicate e nothing) = S := remaining_append_nothing idle before e
    have after (i : ι) : remaining Sat picture (told i) = S.filter (avoids i) := by
      rw [remaining_append_taken excludes, left]
    let F (C : Finset ι) : Set Ω :=
      E ∩ {ω | suspect (during (tell ω) (before ++ List.replicate e nothing)) = C}
    have mF (C : Finset ι) : MeasurableSet (F C) := mE.inter (exposed.measurable C)
    -- for each set of suspects: what to take away, and how to go on
    have each (C : Finset ι) : ∃ (i : ι) (source : List Law → List τ → Law),
        Careful avoids Sat picture exclude nothing source ∧
          ((∃ ω, suspect (during (tell ω) (before ++ List.replicate e nothing)) = C) → (S.filter (avoids i)).Nonempty) ∧
          μ (F C) * worth S ≤ μ (F C ∩ struck avoids k hold before C i) +
            ∫⁻ ω in F C, ((changesFrom (hold ω) (fun laws => source laws (during (tell ω) laws))
              (told i)).encard : ℝ≥0∞) ∂μ + μ (F C) := by
      by_cases occurs : ∃ ω, suspect (during (tell ω) (before ++ List.replicate e nothing)) = C
      · obtain ⟨ω₀, here⟩ := occurs
        obtain ⟨nonempty, enough⟩ := exposed.someone ω₀
        rw [here] at nonempty enough
        obtain ⟨i, inside, likely⟩ := exists_likely (avoids := avoids) (μ := μ) (laws := before) measurable nonempty
          enough (F C)
        obtain ⟨⟨q, inS, spared⟩, ⟨r, inS', relies⟩, loses⟩ := exposed.loses ω₀ i (here ▸ inside)
        rw [here] at loses
        have rest : (S.filter (avoids i)).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨inS, spared⟩⟩
        have smaller : (S.filter (avoids i)).card ≤ n := by
          have := Finset.card_lt_card (s := S.filter (avoids i)) (t := S)
            ⟨Finset.filter_subset _ _, fun back => relies (Finset.mem_filter.mp (back inS')).2⟩
          omega
        obtain ⟨source, careful, bound⟩ := ih (told i) (by rw [after]; exact rest) (by rw [after]; exact smaller) (F C) (mF C)
        refine ⟨i, source, careful, fun _ => rest, ?_⟩
        rw [after] at bound
        calc μ (F C) * worth S ≤ μ (F C) * (worth (S.filter (avoids i)) + k * (C.card : ℝ≥0∞)⁻¹) :=
              mul_le_mul_right loses _
          _ = μ (F C) * (k * (C.card : ℝ≥0∞)⁻¹) + μ (F C) * worth (S.filter (avoids i)) := by rw [mul_add, add_comm]
          _ ≤ _ := by rw [add_assoc]; exact add_le_add likely bound
      · have empty : F C = ∅ := eq_empty_of_forall_notMem fun ω member => occurs ⟨ω, member.2⟩
        exact ⟨Classical.arbitrary ι, fun _ _ => nothing, fun _ _ => Or.inl rfl, fun h => absurd h occurs, by simp [empty]⟩
    choose victim source careful spared bound using each
    have parts : ∑ C, μ (F C) = μ E := sum_measure_fibres exposed.measurable mE
    -- a source has to tell something careful also about suspects that never occur
    let next (C : Finset ι) : List Law → List τ → Law := source C
    let safe (C : Finset ι) : Prop := (S.filter (avoids (victim C))).Nonempty
    refine ⟨fun laws known => if laws = before ++ List.replicate e nothing ∧
        ¬ safe (suspect (known.take (before.length + e + 1))) then nothing
      else round suspect exclude nothing before e victim next laws known, ?_, ?_⟩
    · intro laws known
      by_cases odd : laws = before ++ List.replicate e nothing ∧ ¬ safe (suspect (known.take (before.length + e + 1)))
      · exact Or.inl (ite_eq_left odd)
      · simp only [odd, ite_false]
        unfold round
        split
        · split
          · next equal =>
            have fine : safe (suspect (known.take (before.length + e + 1))) := by
              by_contra bad
              exact odd ⟨equal, bad⟩
            obtain ⟨q, member⟩ := fine
            obtain ⟨inS, spared⟩ := Finset.mem_filter.mp member
            exact Or.inr ⟨_, rfl, q, by rw [equal, left]; exact inS, spared⟩
          · exact Or.inl rfl
        · exact careful _ laws known
    · -- on what really happens this is the round
      have agree (ω : Ω) : (fun laws => if laws = before ++ List.replicate e nothing ∧
          ¬ safe (suspect ((during (tell ω) laws).take (before.length + e + 1))) then nothing
          else round suspect exclude nothing before e victim next laws (during (tell ω) laws)) =
          fun laws => round suspect exclude nothing before e victim next laws (during (tell ω) laws) := by
        funext laws
        refine ite_eq_right fun ⟨equal, bad⟩ => bad ?_
        refine spared _ ⟨ω, ?_⟩
        rw [equal, List.take_of_length_le (by simp)]
      simp only [agree]
      have sure (C : Finset ι) : ∀ᵐ ω ∂μ, ω ∈ struck avoids k hold before C (victim C) →
          suspect (during (tell ω) (before ++ List.replicate e nothing)) = C →
          (∀ j ≤ e, hold ω (before ++ List.replicate j nothing) = hold ω before) →
          hold ω (before ++ List.replicate e nothing ++ [exclude (victim C)]) ≠ hold ω before := by
        by_cases occurs : ∃ ω, suspect (during (tell ω) (before ++ List.replicate e nothing)) = C
        · have second := honest (told (victim C)) (by rw [after]; exact spared C occurs)
          filter_upwards [honest before some, second] with ω one two struck suspected rests same
          rw [after] at two
          have away := (Finset.mem_filter.mp two).2
          change hold ω (told (victim C)) = _ at same
          rw [same] at away
          rcases struck with few | relies
          · have := exposed.found ω one rests
            rw [suspected] at this
            omega
          · exact relies away
        · exact Eventually.of_forall fun ω _ suspected => absurd ⟨ω, suspected⟩ occurs
      calc μ E * worth S = ∑ C, μ (F C) * worth S := by rw [← Finset.sum_mul, parts]
        _ ≤ ∑ C, (μ (F C ∩ struck avoids k hold before C (victim C)) +
              ∫⁻ ω in F C, ((changesFrom (hold ω) (fun laws => source C laws (during (tell ω) laws))
                (told (victim C))).encard : ℝ≥0∞) ∂μ + μ (F C)) := Finset.sum_le_sum fun C _ => bound C
        _ ≤ _ := by
            rw [Finset.sum_add_distrib, parts]
            refine add_le_add (sum_round_le tell exposed.measurable mE next (fun C => ?_) sure) le_rfl
            exact measurableSet_hold measurable before fun p =>
              (C.filter fun j => ¬ avoids j p).card < k ∨ ¬ avoids (victim C) p

/-- How often the picture changes on average when the source learns what `tell` makes known. -/
noncomputable def averageKnown (μ : Measure Ω) (tell : Ω → List Law → τ) (source : List Law → List τ → Law)
    (hold : Ω → List Law → α) : ℝ≥0∞ :=
  ∫⁻ ω, ({n | hold ω (history (sourceOf fun laws => source laws (during (tell ω) laws)) (n + 1)) ≠
    hold ω (history (sourceOf fun laws => source laws (during (tell ω) laws)) n)}.encard : ℝ≥0∞) ∂μ

/-- **Whoever is exposed has to pay.**  Let `worth` be such that after every history either the possible pictures are
worth no more than one, or whoever rests is exposed after some time.  Then for every agent with coins, whose picture
always belongs to some world that is still possible, there is a source that learns just what becomes known, whose laws
can be satisfied, and that makes the picture change, on average, at least as often as the possible pictures are worth,
minus one. -/
theorem exists_source_of_exposed [Nonempty World] [Nonempty ι] [IsProbabilityMeasure μ]
    (excludes : ∀ w i, Sat w (exclude i) ↔ avoids i (picture w)) (idle : ∀ w, Sat w nothing)
    {hold : Ω → List Law → α} (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws)
    {tell : Ω → List Law → τ} {worth : Finset α → ℝ≥0∞} {k : ℕ}
    (exposed : ∀ before, (remaining Sat picture before).Nonempty → worth (remaining Sat picture before) ≤ 1 ∨
      ∃ e suspect, Exposed avoids Sat picture nothing hold tell worth k before e suspect) :
    ∃ source : List Law → List τ → Law,
      (∀ known : List Law → τ, Satisfiable Sat (sourceOf fun laws => source laws (during known laws))) ∧
        worth (remaining Sat picture []) ≤ averageKnown μ tell source hold + 1 := by
  obtain ⟨w⟩ := ‹Nonempty World›
  have some : (remaining Sat picture []).Nonempty := ⟨picture w, mem_remaining.mpr ⟨w, by simp [mem_possible], rfl⟩⟩
  obtain ⟨source, careful, bound⟩ := exists_source_from (μ := μ) excludes idle measurable honest exposed _ [] some le_rfl
    univ MeasurableSet.univ
  refine ⟨source, careful.satisfiable excludes idle, ?_⟩
  rw [measure_univ, one_mul, Measure.restrict_univ] at bound
  refine bound.trans (le_of_eq ?_)
  have same (ω : Ω) : changesFrom (hold ω) (fun laws => source laws (during (tell ω) laws)) [] =
      {n | hold ω (history (sourceOf fun laws => source laws (during (tell ω) laws)) (n + 1)) ≠
        hold ω (history (sourceOf fun laws => source laws (during (tell ω) laws)) n)} := by
    simp only [changesFrom, history_sourceOf, playFrom_nil]
  simp only [averageKnown, same]

/-! ### Pictures as a whole -/

/-- If the pictures themselves are taken away, it is enough that the held one is among the suspects, and that losing one
of `n` suspects lowers the worth by at most `1/n`. -/
theorem exists_source_of_suspected [Nonempty World] [IsProbabilityMeasure μ] {exclude : α → Law}
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing)
    {hold : Ω → List Law → α} (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws) [DecidableEq α]
    {tell : Ω → List Law → τ} {worth : Finset α → ℝ≥0∞} (one : ∀ S : Finset α, S.card = 1 → worth S ≤ 1)
    (exposed : ∀ before, 2 ≤ (remaining Sat picture before).card → ∃ (e : ℕ) (suspect : List τ → Finset α),
      (∀ C, MeasurableSet {ω | suspect (during (tell ω) (before ++ List.replicate e nothing)) = C}) ∧
      (∀ ω, hold ω before ∈ remaining Sat picture before →
        (∀ j ≤ e, hold ω (before ++ List.replicate j nothing) = hold ω before) →
        hold ω before ∈ suspect (during (tell ω) (before ++ List.replicate e nothing))) ∧
      (∀ ω, (suspect (during (tell ω) (before ++ List.replicate e nothing))).Nonempty) ∧
      ∀ ω, ∀ p ∈ suspect (during (tell ω) (before ++ List.replicate e nothing)),
        p ∈ remaining Sat picture before ∧ worth (remaining Sat picture before) ≤
          worth ((remaining Sat picture before).erase p) +
            ((suspect (during (tell ω) (before ++ List.replicate e nothing))).card : ℝ≥0∞)⁻¹) :
    ∃ source : List Law → List τ → Law,
      (∀ known : List Law → τ, Satisfiable Sat (sourceOf fun laws => source laws (during known laws))) ∧
        worth (remaining Sat picture []) ≤ averageKnown μ tell source hold + 1 := by
  classical
  obtain ⟨w⟩ := ‹Nonempty World›
  have : Nonempty World := ⟨w⟩
  have : Nonempty α := ⟨picture w⟩
  refine exists_source_of_exposed (avoids := fun p q => q ≠ p) (k := 1) excludes idle measurable honest
    fun before some => ?_
  rcases Nat.lt_or_ge (remaining Sat picture before).card 2 with few | many
  · exact Or.inl (one _ (by have := Finset.card_pos.mpr some; omega))
  · obtain ⟨e, suspect, events, found, someone, loses⟩ := exposed before many
    refine Or.inr ⟨e, suspect, events, fun ω possible rests => ?_, fun ω => ?_, fun ω p inside => ?_⟩
    · have member := found ω possible rests
      exact Finset.card_pos.mpr ⟨hold ω before, by simpa using member⟩
    · exact ⟨someone ω, Finset.card_pos.mpr (someone ω)⟩
    · obtain ⟨inS, bound⟩ := loses ω p inside
      refine ⟨Finset.exists_mem_ne (by omega) p, ⟨p, inS, not_not.mpr rfl⟩, ?_⟩
      refine bound.trans (le_of_eq ?_)
      rw [Nat.cast_one, one_mul]
      congr 2
      ext q
      simp [and_comm]

/-! ### A source that sees something of the pictures -/

variable {cls : α → κ} {see : List α → τ}

/-- How often the picture changes on average when the source watches. -/
noncomputable def averageWatched (μ : Measure Ω) (see : List α → τ) (source : List Law → List τ → Law)
    (hold : Ω → List Law → α) : ℝ≥0∞ :=
  ∫⁻ ω, ({n | hold ω (history (watched see source (hold ω)) (n + 1)) ≠
    hold ω (history (watched see source (hold ω)) n)}.encard : ℝ≥0∞) ∂μ

/-- **Whoever is watched has to pay.**  Let every single picture be excluded by some law, and let a source find out
everybody who rests, up to the class of the picture.  Then for every agent with coins, whose picture always belongs to
some world that is still possible, there is a source that sees just that, whose laws can be satisfied, and that makes
the picture change at least `H n₁ + H n₂ + … - 1` times on average, where `n₁, n₂, …` are the sizes of the classes. -/
theorem exists_source_for_watched [Fintype κ] [Nonempty World] [IsProbabilityMeasure μ] {exclude : α → Law}
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing)
    (finds : FindsOut see cls) {hold : Ω → List Law → α}
    (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws) :
    ∃ source : List Law → List τ → Law, (∀ hold, Satisfiable Sat (watched see source hold)) ∧
      classPrice cls (remaining Sat picture []) ≤ averageWatched μ see source hold + 1 := by
  classical
  obtain ⟨source, satisfiable, bound⟩ := exists_source_of_suspected (μ := μ)
    (tell := fun ω laws => see (heldDuring (hold ω) laws)) excludes idle measurable honest
    (worth := classPrice cls) (fun S single => (classPrice_singleton cls single).le) fun before many => by
      -- if the class of a resting picture is found out, the suspects are the possible pictures of this class
      set S := remaining Sat picture before with hS
      have some : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, found⟩ := finds before.length
      have shape (known : List τ) := suspects_eq see cls before.length e some known
      refine ⟨e, suspects see cls before.length e S,
        fun C => measurableSet_seenDuring see measurable _ fun known => suspects see cls before.length e S known = C,
        fun ω possible rests => mem_suspects_of_rest found possible rests, fun ω => ?_, fun ω p inside => ?_⟩
      · obtain ⟨p, inside, same⟩ := shape (during (fun laws => see (heldDuring (hold ω) laws))
          (before ++ List.replicate e nothing))
        exact ⟨p, by rw [same]; exact Finset.mem_filter.mpr ⟨inside, rfl⟩⟩
      · obtain ⟨q, _, same⟩ := shape (during (fun laws => see (heldDuring (hold ω) laws))
          (before ++ List.replicate e nothing))
        have member := inside
        rw [same] at member ⊢
        obtain ⟨inS, equal⟩ := Finset.mem_filter.mp member
        refine ⟨inS, ?_⟩
        rw [← equal]
        convert (classPrice_erase cls inS).le
  exact ⟨source, fun hold => satisfiable fun laws => see (heldDuring hold laws), bound⟩

end LowerBound

/-! ## Ways of watching -/

section Ways

variable {cls : α → κ}

/-- The source sees the class of the picture that was held `d` stages ago. -/
def delayed (cls : α → κ) (d : ℕ) (pictures : List α) : Option κ := pictures.reverse[d]?.map cls

/-- However late the class is seen, whoever rests is found out. -/
theorem findsOut_delayed (cls : α → κ) (d : ℕ) : FindsOut (delayed cls d) cls := by
  refine fun s => ⟨d, fun past past' x y _ _ same => ?_⟩
  have := same d le_rfl
  simpa [delayed, List.reverse_append, List.getElem?_append_left, List.getElem?_replicate] using this

/-- The source sees at stage `n` the class of the present picture under a division that belongs to this stage. -/
def inTurn (look : ℕ → α → κ) (pictures : List α) : Option κ :=
  pictures.getLast?.map (look (pictures.length - 1))

/-- **Looks add up.**  If two pictures that can be told apart at some stage can be told apart again and again, then
whoever rests is found out up to what all looks show together. -/
theorem findsOut_inTurn [Finite α] {κ' : Type*} (look : ℕ → α → κ') (cls : α → κ)
    (again : ∀ x y, cls x ≠ cls y → ∀ s, ∃ n ≥ s, look n x ≠ look n y) : FindsOut (inTurn look) cls := by
  classical
  have := Fintype.ofFinite α
  intro s
  have each (x y : α) : ∃ n ≥ s, cls x ≠ cls y → look n x ≠ look n y := by
    by_cases same : cls x = cls y
    · exact ⟨s, le_rfl, fun other => absurd same other⟩
    · obtain ⟨n, late, differ⟩ := again x y same s
      exact ⟨n, late, fun _ => differ⟩
  choose n late differ using each
  refine ⟨Finset.univ.sup fun p : α × α => n p.1 p.2 - s, fun past past' x y long long' same => ?_⟩
  by_contra other
  have le : n x y - s ≤ Finset.univ.sup fun p : α × α => n p.1 p.2 - s :=
    Finset.le_sup (f := fun p : α × α => n p.1 p.2 - s) (Finset.mem_univ (x, y))
  have seen := same (n x y - s) le
  have stage (past : List α) (long : past.length = s) (z : α) :
      inTurn look (past ++ List.replicate (n x y - s + 1) z) = some (look (n x y) z) := by
    have last : (past ++ List.replicate (n x y - s + 1) z).getLast? = some z := by
      rw [List.replicate_succ', ← List.append_assoc, List.getLast?_concat]
    have length : (past ++ List.replicate (n x y - s + 1) z).length - 1 = n x y := by
      have := late x y
      simp only [List.length_append, List.length_replicate, long]
      omega
    rw [inTurn, last, length]
    rfl
  rw [stage past long x, stage past' long' y] at seen
  exact differ x y other (Option.some.inj seen)

end Ways

end Mettapedia.Logic.WorldModel.DefiniteViews
