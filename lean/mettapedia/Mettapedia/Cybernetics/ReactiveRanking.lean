module

public import Mettapedia.Cybernetics.StructurePreservingRepair
public import Mathlib.Data.List.Perm.Basic

/-!
# Maintaining a ranking by local repair

An item may be a belief, a goal, or any other payload. Higher scores come
first. An observer can see the population and, at each score, the sequence
of tied items. An adjacent strict inversion can be repaired without losing
either observation.

Misfits name *pairs of items*. Position indices would change the names of
other misfits on each exchange. For repeated pairs, multiplicity k
is represented by the initial segment [0,k). This makes even a swap between
repeated items a strict decrease in the set of named misfits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.ReactiveRanking

open StructurePreservingRepair

universe u v

variable {α : Type u} {β : Type v} [LinearOrder β]

/-- Every pair is in descending order, allowing ties. -/
def Ranked (score : α → β) (xs : List α) : Prop :=
  xs.Pairwise fun x y => score y ≤ score x

/-- All occurrences of a tie class, in their current order. -/
def ties (score : α → β) (xs : List α) (s : β) : List α :=
  xs.filter fun x => decide (score x = s)

/-- One occurrence per strict inversion, including nonadjacent pairs. -/
def inversions (score : α → β) : List α → List (α × α)
  | [] => []
  | x :: xs =>
    ((xs.filter fun y => decide (score x < score y)).map (Prod.mk x)) ++ inversions score xs

/-- A local move carries its position and both participants. -/
inductive Swap (score : α → β) : List α → List α → Type u where
  | adjacent (before after : List α) (x y : α) (lt : score x < score y) :
      Swap score (before ++ x :: y :: after) (before ++ y :: x :: after)

variable {score : α → β} {xs ys zs : List α}

theorem ranked_iff_no_inversions : Ranked score xs ↔ inversions score xs = [] := by
  induction xs with
  | nil => simp [Ranked, inversions]
  | cons x xs ih =>
    unfold Ranked at *
    simp [List.pairwise_cons, inversions, List.filter_eq_nil_iff, ih]

theorem Swap.perm (move : Swap score xs ys) : ys.Perm xs := by
  cases move with
  | adjacent before after x y _ => exact (List.Perm.swap x y after).append_left before

theorem Swap.ties_eq (move : Swap score xs ys) : ties score ys = ties score xs := by
  cases move with
  | adjacent before after x y lt =>
    funext s
    by_cases h : score x = s
    · have h' : score y ≠ s := h ▸ lt.ne'
      simp [ties, h, h']
    · simp [ties, List.filter_cons, h]

/-- The swapped occurrence is the only inversion removed. -/
theorem Swap.removes_one (move : Swap score xs ys) :
    ∃ pair, (inversions score xs).Perm (pair :: inversions score ys) := by
  cases move with
  | adjacent before after x y lt =>
    refine ⟨(x, y), ?_⟩
    induction before with
    | nil =>
      simp only [List.nil_append, inversions, List.filter_cons, decide_eq_true_eq, lt,
        ite_true, not_lt_of_ge lt.le, ite_false, List.map_cons, List.cons_append]
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm.append_right _).cons _
    | cons a before ih =>
      simp only [List.cons_append, inversions]
      have h := ((List.Perm.swap y x after).append_left before).filter
        (fun z => decide (score a < score z))
      exact ((h.map (Prod.mk a)).append ih).trans List.perm_middle

theorem Swap.length (move : Swap score xs ys) :
    (inversions score xs).length = (inversions score ys).length + 1 := by
  obtain ⟨_, h⟩ := move.removes_one
  exact h.length_eq

variable [DecidableEq α]

/-- The observer retains all items with multiplicities and their order
within each score class. -/
def problem (score : α → β) :
    Problem (List α) (Multiset α × (β → List α)) ((α × α) × ℕ) where
  valuedObservation := { observe := fun xs => (xs, ties score xs) }
  HasMisfit := fun xs p => p.2 < (inversions score xs).count p.1
  Change := Swap score

/-- Each locally enabled swap is a structure-preserving repair in its own right. -/
def Swap.repair (move : Swap score xs ys) : Repair (problem score) xs ys where
  evidence := move
  preservesValue := Prod.ext (Multiset.coe_eq_coe.mpr move.perm) move.ties_eq
  strictlyReducesMisfit := by
    obtain ⟨p, h⟩ := move.removes_one
    apply Set.ssubset_iff_exists.mpr
    change {q : (α × α) × ℕ | q.2 < (inversions score ys).count q.1} ⊆
        {q | q.2 < (inversions score xs).count q.1} ∧ _
    constructor
    · rintro ⟨q, i⟩ (hi : i < (inversions score ys).count q)
      change i < (inversions score xs).count q
      rw [h.count_eq, List.count_cons]
      omega
    · refine ⟨(p, (inversions score ys).count p), ?_, Nat.lt_irrefl _⟩
      change (inversions score ys).count p < (inversions score xs).count p
      rw [h.count_eq, List.count_cons_self]
      exact Nat.lt_succ_self _

theorem fits_iff_ranked : (problem score).Fits xs ↔ Ranked score xs := by
  rw [ranked_iff_no_inversions, Problem.Fits, Set.eq_empty_iff_forall_notMem]
  change (∀ p : (α × α) × ℕ, ¬p.2 < (inversions score xs).count p.1) ↔ _
  constructor
  · intro h
    cases he : inversions score xs with
    | nil => rfl
    | cons p tail => exact False.elim (h (p, 0) (List.count_pos_iff.mpr (by simp [he])))
  · intro h p
    simp [h]

/-! ## Fixed scores -/

section
omit [DecidableEq α]

/-- A terminal space has no enabled adjacent repair. -/
def Terminal (score : α → β) (xs : List α) : Prop :=
  ∀ ys, ¬ Nonempty (Swap score xs ys)

/-- Local inspection suffices even though the ranking criterion is global. -/
theorem terminal_iff_ranked : Terminal score xs ↔ Ranked score xs := by
  constructor
  · intro terminal
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      have tail : Ranked score xs := by
        apply ih
        rintro _ ⟨move⟩
        cases move with
        | adjacent before after a b lt =>
          exact terminal _ ⟨.adjacent (x :: before) after a b lt⟩
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      cases xs with
      | nil => simp
      | cons y ys =>
        have le : score y ≤ score x :=
          le_of_not_gt fun lt => terminal _ ⟨.adjacent [] ys x y lt⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le
        · exact le_trans ((List.pairwise_cons.mp tail).1 z hz) le
  · rintro ranked _ ⟨move⟩
    have h := move.length
    rw [ranked_iff_no_inversions.mp ranked] at h
    exact Nat.succ_ne_zero _ h.symm

/-- Distinct repair orders cannot select different permutations of the
tied items. -/
theorem Ranked.unique (hx : Ranked score xs) (hy : Ranked score ys) (h : xs.Perm ys)
    (ht : ties score xs = ties score ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact List.Perm.nil_eq h
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.Perm.nil_eq h.symm).symm
    | cons y ys =>
      have bound {a b : α} {as : List α} (ha : Ranked score (a :: as))
          (hb : b ∈ a :: as) : score b ≤ score a := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_rfl
        · exact (List.pairwise_cons.mp ha).1 b hb
      have eq : score y = score x := le_antisymm
        (bound hx (h.mem_iff.mpr List.mem_cons_self))
        (bound hy (h.mem_iff.mp List.mem_cons_self))
      have head := congrFun ht (score x)
      simp [ties, eq] at head
      obtain ⟨rfl, _⟩ := head
      apply congrArg (List.cons x)
      apply ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2 h.cons_inv
      funext s
      have same := congrFun ht s
      by_cases hs : score x = s <;> simpa [ties, hs] using same

/-- No sequence of enabled moves can continue indefinitely. -/
theorem no_infinite_swaps (score : α → β) (run : ℕ → List α) :
    ¬ (∀ i, Nonempty (Swap score (run i) (run (i + 1)))) := by
  intro steps
  have invariant (i : ℕ) :
      i + (inversions score (run i)).length = (inversions score (run 0)).length := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨move⟩ := steps i
      rw [move.length] at ih
      omega
  have := invariant ((inversions score (run 0)).length + 1)
  omega

end

variable {n m : ℕ}

/-- The exact number of remaining moves is independent of every choice
that has been made so far. -/
theorem path_length (path : Path (problem score) n xs ys) :
    n + (inversions score ys).length = (inversions score xs).length := by
  induction path with
  | refl => exact Nat.zero_add _
  | @step steps source middle target repair _ ih =>
    have move : Swap score source middle := repair.evidence
    rw [move.length]
    omega

/-- Every space admits a finite maximal repair path. -/
theorem stabilizes (score : α → β) (xs : List α) :
    ∃ ys, Nonempty (Path (problem score) (inversions score xs).length xs ys) ∧
      Terminal score ys := by
  generalize he : (inversions score xs).length = k
  induction k generalizing xs with
  | zero =>
    exact ⟨xs, ⟨.refl xs⟩, terminal_iff_ranked.mpr (ranked_iff_no_inversions.mpr
      (List.length_eq_zero_iff.mp he))⟩
  | succ k ih =>
    have h : ¬Terminal score xs := by
      intro terminal
      rw [ranked_iff_no_inversions.mp (terminal_iff_ranked.mp terminal)] at he
      exact Nat.succ_ne_zero k he.symm
    unfold Terminal at h
    push Not at h
    obtain ⟨middle, ⟨move⟩⟩ := h
    rw [move.length] at he
    obtain ⟨ys, ⟨tail⟩, done⟩ := ih middle (Nat.succ.inj he)
    exact ⟨ys, ⟨.step move.repair tail⟩, done⟩

/-- Every maximal order produces the same ranked list in exactly as
many moves as there were inversions. -/
theorem maximal_paths (left : Path (problem score) n xs ys)
    (right : Path (problem score) m xs zs) (hy : Terminal score ys) (hz : Terminal score zs) :
    ys = zs ∧ n = (inversions score xs).length ∧ m = (inversions score xs).length := by
  have same : ((ys : Multiset α), ties score ys) = ((zs : Multiset α), ties score zs) :=
    left.preservesValue.trans right.preservesValue.symm
  refine ⟨(terminal_iff_ranked.mp hy).unique (terminal_iff_ranked.mp hz)
    (Multiset.coe_eq_coe.mp (congrArg Prod.fst same)) (congrArg Prod.snd same), ?_, ?_⟩
  · simpa [ranked_iff_no_inversions.mp (terminal_iff_ranked.mp hy)] using path_length left
  · simpa [ranked_iff_no_inversions.mp (terminal_iff_ranked.mp hz)] using path_length right

/-! ## Evidence changes -/

variable {next : α → β} {before after : List α} {x : α}

/-- How many neighbors the item must cross if the others are ranked.
Only strict inequalities count on either side. -/
def crossings (score : α → β) (before : List α) (x : α) (after : List α) : ℕ :=
  (before.filter fun y => decide (score y < score x)).length +
  (after.filter fun y => decide (score x < score y)).length

section
omit [DecidableEq α]

theorem crossings_le (score : α → β) (before : List α) (x : α) (after : List α) :
    crossings score before x after ≤ before.length + after.length :=
  Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

/-- The inversion count splits into the contribution of the changed
item and the contribution of all other pairs, even during a repair. -/
theorem insertion_cost (score : α → β) (before : List α) (x : α) (after : List α) :
    (inversions score (before ++ x :: after)).length =
      (inversions score (before ++ after)).length + crossings score before x after := by
  unfold crossings
  induction before with
  | nil => simp [inversions, Nat.add_comm]
  | cons y ys ih =>
    simp only [List.cons_append, inversions, List.length_append, List.length_map,
      List.filter_append, List.filter_cons, decide_eq_true_eq] at ih ⊢
    split
    · simp only [List.length_cons]
      omega
    · omega

theorem inversions_congr (same : ∀ a ∈ xs, score a = next a) :
    inversions score xs = inversions next xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have rest (b : α) (hb : b ∈ xs) := same b (List.mem_cons_of_mem _ hb)
    simp only [inversions, ih rest, same a List.mem_cons_self]
    have eq : (xs.filter fun b => decide (next a < score b)) =
        xs.filter fun b => decide (next a < next b) := by
      apply List.filter_congr
      intro b hb
      rw [rest b hb]
    rw [eq]

/-- Changing only this score adds at most one inversion per other item. -/
theorem update_cost (same : ∀ a ∈ before ++ after, score a = next a) (x : α) :
    (inversions next (before ++ x :: after)).length ≤
      (inversions score (before ++ x :: after)).length +
        ((before ++ x :: after).length - 1) := by
  rw [insertion_cost, insertion_cost, inversions_congr same]
  have := crossings_le next before x after
  simp only [List.length_append, List.length_cons]
  omega

end

/-- Starting in order, the exact response to a single revised score
costs one move for each newly crossed neighbor. -/
theorem single_update (prior : Ranked score (before ++ x :: after))
    (same : ∀ a ∈ before ++ after, score a = next a)
    (path : Path (problem next) n (before ++ x :: after) ys) (done : Terminal next ys) :
    n = crossings next before x after ∧ n ≤ before.length + after.length := by
  have rest : Ranked score (before ++ after) :=
    prior.sublist ((List.sublist_cons_self x after).append_left before)
  have length := (maximal_paths path path done done).2.1
  rw [insertion_cost, ← inversions_congr same, ranked_iff_no_inversions.mp rest] at length
  simp only [List.length_nil, Nat.zero_add] at length
  exact ⟨length, length.symm ▸ crossings_le next before x after⟩

/-! ## Interleaving revisions with repairs -/

/-- A run with two counters. Each event revises one item's score in
place, or exchanges an adjacent inverted pair. Other events are outside
the model. A substantive revision of a repeated payload uses distinct
occurrence identifiers. -/
inductive Run (initial : α → β) (start : List α) :
    (α → β) → List α → ℕ → ℕ → Type (max u v) where
  | start : Run initial start initial start 0 0
  | repair {score : α → β} {xs ys : List α} {changes swaps : ℕ} :
      Run initial start score xs changes swaps → Swap score xs ys →
      Run initial start score ys changes (swaps + 1)
  | revise {score next : α → β} {before after : List α} {x : α} {changes swaps : ℕ} :
      Run initial start score (before ++ x :: after) changes swaps →
      (∀ a ∈ before ++ after, score a = next a) →
      Run initial start next (before ++ x :: after) (changes + 1) swaps

variable {initial : α → β} {start : List α} {changes swaps : ℕ}

section
omit [DecidableEq α]

/-- Revisions do not create or delete items. -/
theorem Run.perm (run : Run initial start score xs changes swaps) : xs.Perm start := by
  induction run with
  | start => exact List.Perm.refl _
  | repair _ move ih => exact move.perm.trans ih
  | revise _ _ ih => exact ih

/-- At every prefix, past work plus remaining work is bounded by the
initial disorder plus at most one full traversal per evidence change.
The next change need not wait for the preceding repair to finish. -/
theorem Run.work_bound (run : Run initial start score xs changes swaps) :
    swaps + (inversions score xs).length ≤
      (inversions initial start).length + changes * (start.length - 1) := by
  induction run with
  | start => simp
  | repair _ move ih =>
    rw [move.length] at ih
    omega
  | @revise old new left right item k n earlier same ih =>
    have cost := update_cost same item
    rw [earlier.perm.length_eq] at cost
    rw [Nat.succ_mul]
    omega

/-- A fixed allowance of revisions gives a uniform bound on the number
of events, including the revisions themselves. This excludes infinite
runs with a finite number of disturbances. -/
theorem Run.event_bound (run : Run initial start score xs changes swaps)
    {limit : ℕ} (h : changes ≤ limit) :
    changes + swaps ≤ (inversions initial start).length + limit * ((start.length - 1) + 1) := by
  have work := run.work_bound
  have maxCost := Nat.mul_le_mul_right (start.length - 1) h
  rw [Nat.mul_succ]
  omega

end

/-- An arbitrary finite disturbance history can settle without another
revision. No reset or global restart is needed. -/
theorem Run.restabilizes (run : Run initial start score xs changes swaps) :
    ∃ ys n, Nonempty (Path (problem score) n xs ys) ∧ Terminal score ys ∧
      ys.Perm start ∧ ties score ys = ties score xs ∧
      swaps + n ≤ (inversions initial start).length + changes * (start.length - 1) := by
  obtain ⟨ys, ⟨path⟩, done⟩ := stabilizes score xs
  have preserve : ((ys : Multiset α), ties score ys) = ((xs : Multiset α), ties score xs) :=
    path.preservesValue
  exact ⟨ys, _, ⟨path⟩, done, (Multiset.coe_eq_coe.mp (congrArg Prod.fst preserve)).trans
    run.perm, congrArg Prod.snd preserve, run.work_bound⟩

/-! ## Sharing a space with unrelated processes -/

/-- After the last revision, project a larger system onto its ranking.
Unrelated work may leave that projection unchanged for arbitrarily long.
Service is required only for the ranking as a whole. It need not be fair
to each pending pair. The ranking eventually stays fixed, and erasing
unrelated steps gives exactly the predicted number of repairs. -/
theorem settles_with_service (score : α → β) (view : ℕ → List α) (last : ℕ)
    (step : ∀ i ≥ last, view (i + 1) = view i ∨ Nonempty (Swap score (view i) (view (i + 1))))
    (service : ∀ i ≥ last, ¬Terminal score (view i) → ∃ j ≥ i, view (j + 1) ≠ view j) :
    ∃ t ≥ last, Terminal score (view t) ∧ (∀ j ≥ t, view j = view t) ∧
      Nonempty (Path (problem score) (inversions score (view last)).length (view last) (view t)) := by
  classical
  suffices settle : ∀ i ≥ last, ∃ t ≥ i, Terminal score (view t) ∧
      (∀ j ≥ t, view j = view t) ∧
      Nonempty (Path (problem score) (inversions score (view i)).length (view i) (view t)) from
    settle last le_rfl
  intro i hi
  generalize he : (inversions score (view i)).length = n
  induction n generalizing i with
  | zero =>
    have done := terminal_iff_ranked.mpr (ranked_iff_no_inversions.mpr
      (List.length_eq_zero_iff.mp he))
    refine ⟨i, le_rfl, done, ?_, ⟨.refl _⟩⟩
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rcases step j (hi.trans hj) with eq | move
      · exact eq.trans ih
      · rw [ih] at move
        exact (done _ move).elim
  | succ n ih =>
    have enabled : ¬Terminal score (view i) := by
      intro done
      rw [ranked_iff_no_inversions.mp (terminal_iff_ranked.mp done)] at he
      exact Nat.succ_ne_zero n he.symm
    have progress := service i hi enabled
    obtain ⟨later, changed⟩ := Nat.find_spec progress
    have unchanged (j : ℕ) (hj : i ≤ j) (early : j ≤ Nat.find progress) : view j = view i := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj prev =>
        have same : view (j + 1) = view j := by
          by_contra diff
          exact Nat.find_min progress early ⟨hj, diff⟩
        exact same.trans (prev (Nat.le_of_succ_le early))
    obtain ⟨move⟩ := (step _ (hi.trans later)).resolve_left changed
    rw [unchanged _ later le_rfl] at move
    rw [move.length] at he
    obtain ⟨t, ht, done, fixed, ⟨tail⟩⟩ :=
      ih _ (Nat.le_succ_of_le (hi.trans later)) (Nat.succ.inj he)
    exact ⟨t, later.trans (Nat.le_of_succ_le ht), done, fixed, ⟨.step move.repair tail⟩⟩

/-- Scheduling only an unrelated clock changes the full state forever
while leaving an enabled exchange permanently unserved. -/
theorem unrelated_steps_can_starve :
    ∃ run : ℕ → ℕ × List ℕ,
      (∀ i, (run (i + 1)).1 = (run i).1 + 1 ∧ (run (i + 1)).2 = (run i).2) ∧
      ∀ i, ¬Terminal id (run i).2 := by
  refine ⟨fun i => (i, [0, 1]), fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro i done
  exact done _ ⟨.adjacent [] [] 0 1 (by decide)⟩

/-! ## Local interactions and the limit of schedule independence -/

omit [DecidableEq α] in
/-- After a first exchange on either of two disjoint pairs, the other
pair is still enabled and produces the very same list. -/
theorem disjoint_pairs (left middle right : List α) {a b c d : α}
    (ab : score a < score b) (cd : score c < score d) :
    let both := left ++ b :: a :: (middle ++ d :: c :: right)
    Nonempty (Swap score (left ++ b :: a :: (middle ++ c :: d :: right)) both) ∧
    Nonempty (Swap score (left ++ a :: b :: (middle ++ d :: c :: right)) both) := by
  constructor
  · simpa only [List.append_assoc, List.cons_append] using
      (show Nonempty (Swap score ((left ++ b :: a :: middle) ++ c :: d :: right)
        ((left ++ b :: a :: middle) ++ d :: c :: right)) from
        ⟨.adjacent (left ++ b :: a :: middle) right c d cd⟩)
  · exact ⟨.adjacent left (middle ++ d :: c :: right) a b ab⟩

/-- Two overlapping choices in a strictly ascending triple take two
more moves each to rejoin. The surrounding list is untouched. -/
theorem overlapping_pairs (left right : List α) {a b c : α}
    (ab : score a < score b) (bc : score b < score c) :
    let both := left ++ c :: b :: a :: right
    Nonempty (Path (problem score) 2 (left ++ b :: a :: c :: right) both) ∧
    Nonempty (Path (problem score) 2 (left ++ a :: c :: b :: right) both) := by
  have second (x : α) {y z : α} (lt : score y < score z) :
      Nonempty (Swap score (left ++ x :: y :: z :: right)
        (left ++ x :: z :: y :: right)) := by
    simpa only [List.append_assoc, List.singleton_append] using
      (show Nonempty (Swap score ((left ++ [x]) ++ y :: z :: right)
        ((left ++ [x]) ++ z :: y :: right)) from ⟨.adjacent (left ++ [x]) right y z lt⟩)
  obtain ⟨move₁⟩ := second b (lt_trans ab bc)
  obtain ⟨move₂⟩ := second c ab
  exact ⟨⟨.step move₁.repair (.step (Swap.repair (.adjacent left (a :: right) b c bc)) (.refl _))⟩,
    ⟨.step (Swap.repair (.adjacent left (b :: right) a c (lt_trans ab bc)))
      (.step move₂.repair (.refl _))⟩⟩

/-- A new tie freezes the order *at the revision*, which can depend
on when the evidence arrived. Both schedules start with the same list
and end with the very same scores. -/
theorem a_new_tie_can_remember_order :
    let old := fun a : ℕ => a
    let new := fun _ : ℕ => 1
    Nonempty (Run old [0, 1] new [0, 1] 1 0) ∧ Terminal new [0, 1] ∧
    Nonempty (Run old [0, 1] new [1, 0] 1 1) ∧ Terminal new [1, 0] ∧
    ([0, 1] : List ℕ) ≠ [1, 0] := by
  refine ⟨⟨Run.revise (before := []) (after := [1]) (x := 0) .start ?_⟩,
    terminal_iff_ranked.mpr ?_,
    ⟨Run.revise (before := [1]) (after := []) (x := 0)
      (.repair .start (.adjacent [] [] 0 1 (by decide))) ?_⟩,
    terminal_iff_ranked.mpr ?_, by decide⟩ <;> simp [Ranked]

#print axioms Swap.repair
#print axioms fits_iff_ranked
#print axioms terminal_iff_ranked
#print axioms no_infinite_swaps
#print axioms stabilizes
#print axioms maximal_paths
#print axioms single_update
#print axioms Run.event_bound
#print axioms Run.restabilizes
#print axioms settles_with_service
#print axioms unrelated_steps_can_starve
#print axioms disjoint_pairs
#print axioms overlapping_pairs
#print axioms a_new_tie_can_remember_order

end Mettapedia.Cybernetics.ReactiveRanking
