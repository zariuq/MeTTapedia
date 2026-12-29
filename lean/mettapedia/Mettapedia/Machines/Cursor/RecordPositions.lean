module

public import Mathlib.Data.List.Nodup

/-!
# Numbering external records and looking back at a cut

There are two orders. The file or sender assigns keys, while a receiver
numbers distinct publications by arrival. A consecutive initial interval
needs only its first key and length. At the first gap the interval freezes.
Only subsequent records require a dictionary.

`atCut_exact` compares the two-region reader with indexing the original
list truncated to the requested point. `load_iff` characterizes all inputs
accepted by the builder. The old interval is never enumerated by insertion.
The results concern the numbering, independently of whether the payload
at a given position is still retained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.RecordPositions

structure Index where
  start : Nat
  run : Nat
  count : Nat
  extra : Nat → Option Nat

def empty : Index := ⟨0, 0, 0, fun _ => none⟩

/-- Subtract only on the correct side of the lower endpoint. -/
def InRun (t : Index) (k : Nat) : Prop := t.start ≤ k ∧ k - t.start < t.run

instance (t : Index) (k : Nat) : Decidable (InRun t k) := by
  unfold InRun
  infer_instance

def atCut (t : Index) (k limit : Nat) : Option Nat :=
  if InRun t k then
    if k - t.start < limit then some (k - t.start) else none
  else if limit ≤ t.run ∨ t.count = t.run then none
  else (t.extra k).filter (· < limit)

def find (t : Index) (k : Nat) := atCut t k t.count

/-- Extend after checking the absence of the key. A gap does not
require moving any old entry, even the first time. -/
def push (t : Index) (k : Nat) : Index :=
  if t.count = 0 then ⟨k, 1, 1, t.extra⟩
  else if t.count = t.run ∧ k = t.start + t.run then
    {t with count := t.count + 1, run := t.run + 1}
  else
    {t with count := t.count + 1, extra := fun x => if x = k then some t.count else t.extra x}

def insert (t : Index) (k : Nat) : Option Index :=
  match find t k with
  | none => some (push t k)
  | some _ => none

structure Valid (t : Index) (xs : List Nat) : Prop where
  size : t.count = xs.length
  bound : t.run ≤ t.count
  different : xs.Nodup
  dense : ∀ i, i < t.run → xs[i]? = some (t.start + i)
  sparse : ∀ k j, t.extra k = some j ↔ t.run ≤ j ∧ xs[j]? = some k

theorem empty_valid : Valid empty [] := by
  constructor <;> simp [empty]

variable {t : Index} {xs : List Nat} {k i : Nat}

theorem unique_pos (h : Valid t xs) {j : Nat} (a : xs[i]? = some k) (b : xs[j]? = some k) : i = j := by
  obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp b
  exact h.different.getElem_inj_iff.mp (hi'.trans hj'.symm)

theorem atCut_exact (h : Valid t xs) (limit : Nat) :
    atCut t k limit = some i ↔ (xs.take limit)[i]? = some k := by
  rw [List.getElem?_take]
  unfold atCut
  have B := h.bound
  have N := h.size
  constructor
  · intro read
    split at read
    · rename_i inRun
      split at read
      · cases read
        rw [ite_eq_left (by assumption), h.dense _ inRun.2, Nat.add_sub_of_le inRun.1]
      · contradiction
    · split at read
      · contradiction
      · rw [Option.filter_eq_some_iff] at read
        rw [ite_eq_left (of_decide_eq_true read.2)]
        exact ((h.sparse k i).mp read.1).2
  · intro written
    split at written
    · rename_i lt
      have inside := (List.getElem?_eq_some_iff.mp written).choose
      split
      · rename_i member
        have key : t.start + (k - t.start) = k := Nat.add_sub_of_le member.1
        have eq := unique_pos h written ((h.dense _ member.2).trans (congrArg some key))
        rw [← eq, ite_eq_left lt]
      · rename_i outside
        unfold InRun at outside
        have tail : t.run ≤ i := by
          by_contra before
          have same := Option.some.inj ((h.dense i (by omega)).symm.trans written)
          omega
        rw [ite_eq_right (by omega), Option.filter_eq_some_iff]
        exact ⟨(h.sparse k i).mpr ⟨tail, written⟩, decide_eq_true lt⟩
    · contradiction

theorem find_exact (h : Valid t xs) : find t k = some i ↔ xs[i]? = some k := by
  simpa only [find, h.size, List.take_length] using atCut_exact (k := k) (i := i) h t.count

theorem missing (h : Valid t xs) : find t k = none ↔ k ∉ xs := by
  rw [List.mem_iff_getElem?]
  simp only [← find_exact h]
  cases find t k <;> simp

private theorem extended {ys : List Nat} {v j : Nat} :
    (ys ++ [v])[j]? = if j = ys.length then some v else ys[j]? := by
  rcases Nat.lt_trichotomy j ys.length with lt | eq | gt
  · rw [List.getElem?_append_left lt, ite_eq_right (by omega)]
  · simp [eq]
  · rw [List.getElem?_eq_none_iff.mpr (by simp; omega), ite_eq_right (by omega),
      List.getElem?_eq_none_iff.mpr (by omega)]

theorem valid_push (h : Valid t xs) (fresh : k ∉ xs) : Valid (push t k) (xs ++ [k]) := by
  have uniq : (xs ++ [k]).Nodup := by
    simp only [List.nodup_append, h.different, List.nodup_singleton, List.mem_singleton,
      true_and, forall_eq]
    exact fun i hi e => fresh (e ▸ hi)
  have N := h.size
  have B := h.bound
  have ne : ∀ j, xs[j]? ≠ some k := fun j e => fresh (List.mem_of_getElem? e)
  unfold push
  split
  · rename_i zero
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    refine ⟨rfl, Nat.le_refl _, uniq, ?_, ?_⟩
    · intro j hj
      change j < 1 at hj
      simp [show j = 0 by omega]
    · intro x j
      rw [h.sparse, extended]
      simp only [List.length_nil]
      split
      · subst j
        simp
      · simp
  · split
    · rename_i next
      obtain ⟨full, rfl⟩ := next
      refine ⟨by simp [N], by simp [full], uniq, ?_, ?_⟩
      · intro j hj
        change j < t.run + 1 at hj
        rw [extended]
        split
        · rename_i eq
          simp [show j = t.run by omega]
        · exact h.dense _ (by omega)
      · intro x j
        change t.extra x = some j ↔ t.run + 1 ≤ j ∧ _
        rw [h.sparse, extended]
        by_cases top : j < xs.length
        · simp [show ¬t.run ≤ j by omega, show ¬t.run + 1 ≤ j by omega]
        · rw [List.getElem?_eq_none_iff.mpr (by omega : xs.length ≤ j)]
          split <;> simp_all only [reduceCtorEq, and_false, false_iff, not_and, Option.some.injEq]
          omega
    · refine ⟨by simp [N], Nat.le_trans B (Nat.le_succ _), uniq, ?_, ?_⟩
      · intro j hj
        rw [List.getElem?_append_left (by change j < t.run at hj; omega)]
        exact h.dense j hj
      · intro x j
        change (if x = k then some t.count else t.extra x) = some j ↔ t.run ≤ j ∧ _
        rw [extended]
        by_cases key : x = k
        · subst x
          simp [ne, N]
          omega
        · by_cases eq : j = xs.length
          · subst j
            simp [key, Ne.symm key, h.sparse]
          · simp [key, eq, h.sparse]

theorem insert_some (h : Valid t xs) : insert t k = some (push t k) ↔ k ∉ xs := by
  rw [← missing h]
  unfold insert
  cases find t k <;> simp

theorem duplicate (h : Valid t xs) : insert t k = none ↔ k ∈ xs := by
  rw [← not_not (a := k ∈ xs), ← missing h]
  unfold insert
  cases find t k <;> simp

/-- A later publication cannot change a historical answer. -/
theorem frozen (h : Valid t xs) (fresh : k ∉ xs) (j limit : Nat) (cut : limit ≤ xs.length) :
    atCut (push t k) j limit = atCut t j limit := by
  apply Option.ext
  intro i
  rw [atCut_exact (valid_push h fresh), atCut_exact h, List.take_append_of_le_length cut]

def load : Index → List Nat → Option Index
  | s, [] => some s
  | s, x :: todo => (insert s x).bind (fun next => load next todo)

theorem load_valid (h : Valid t xs) {ys : List Nat} {s : Index} (run : load t ys = some s) :
    Valid s (xs ++ ys) := by
  induction ys generalizing t xs with
  | nil => simp [load] at run; simpa [← run]
  | cons y ys ih =>
    by_cases prior : y ∈ xs
    · simp [load, (duplicate h).mpr prior] at run
    · simp only [load, (insert_some h).mpr prior, Option.bind_some] at run
      simpa using ih (valid_push h prior) run

theorem load_exists (h : Valid t xs) {ys : List Nat} (ok : (xs ++ ys).Nodup) :
    ∃ s, load t ys = some s := by
  induction ys generalizing t xs with
  | nil => exact ⟨_, rfl⟩
  | cons y ys ih =>
    have fresh : y ∉ xs := fun mem =>
      (List.nodup_append.mp ok).2.2 y mem y List.mem_cons_self rfl
    simp only [load, (insert_some h).mpr fresh, Option.bind_some]
    exact ih (valid_push h fresh) (by simpa)

theorem load_iff (xs : List Nat) : (∃ t, load empty xs = some t) ↔ xs.Nodup := by
  constructor
  · rintro ⟨_, loaded⟩
    simpa using (load_valid empty_valid loaded).different
  · intro distinct
    exact load_exists empty_valid (by simpa)

/-- A cut before a run of insertions can be queried against the final
directory. This remains true when the run crosses the first gap. -/
theorem frozen_many (h : Valid t xs) {ys : List Nat} {s : Index} (done : load t ys = some s)
    (j limit : Nat) (cut : limit ≤ xs.length) :
    atCut s j limit = atCut t j limit := by
  apply Option.ext
  intro i
  rw [atCut_exact (load_valid h done), atCut_exact h, List.take_append_of_le_length cut]

/-- The guarded difference works even when the interval's upper endpoint
would not fit in the representation of a key. -/
theorem unsigned_test {width : Nat} (key : k < width) :
    (t.start ≤ k ∧ (k - t.start) % width < t.run) ↔
      ∃ i < t.run, k = t.start + i := by
  rw [Nat.mod_eq_of_lt (by omega : k - t.start < width)]
  constructor
  · rintro ⟨le, lt⟩
    exact ⟨_, lt, (Nat.add_sub_of_le le).symm⟩
  · rintro ⟨i, lt, rfl⟩
    omega

/-- After a first gap, only the newly numbered sparse key changes. -/
theorem after_gap (gap : t.run < t.count) (x : Nat) :
    (push t k).start = t.start ∧ (push t k).run = t.run ∧
    (push t k).extra x = if x = k then some t.count else t.extra x := by
  simp [push, show t.count ≠ 0 by omega, show t.count ≠ t.run by omega]

/-- At the first gap, even if the dense prefix is huge, the entire
dictionary consists of the one exceptional key and its position. -/
theorem first_gap (h : Valid t xs) (nonempty : 0 < t.count) (dense : t.count = t.run)
    (fresh : k ∉ xs) (gap : k ≠ t.start + t.run) (x : Nat) :
    insert t k = some (push t k) ∧ (push t k).extra x =
      if x = k then some t.count else none := by
  have clear : t.extra x = none := by
    cases z : t.extra x with
    | none => rfl
    | some j =>
      have hit := (h.sparse x j).mp z
      have inside := (List.getElem?_eq_some_iff.mp hit.2).choose
      have size := h.size
      omega
  exact ⟨(insert_some h).mpr fresh, by simp [push, Nat.ne_of_gt nonempty, gap, clear]⟩

/-- Retention and numbering are separate. A missing payload can block
a read without making the same declaration name fresh again. -/
def read {α : Type} (t : Index) (values : Nat → Option α) (key : Nat) :=
  (find t key).bind values

theorem released {α : Type} (h : Valid t xs) (here : xs[i]? = some k)
    {values : Nat → Option α} (dropped : values i = none) :
    read t values k = none ∧ insert t k = none := by
  rw [read, (find_exact h).mpr here, Option.bind_some, dropped, duplicate h]
  exact ⟨rfl, List.mem_of_getElem? here⟩

/-- Looking up a duplicate in an immutable file returns the original
occurrence number. Equality of payloads plays no role in this choice. -/
theorem lend_again (h : Valid t xs) (fresh : k ∉ xs)
    {ys : List Nat} {s : Index} (run : load (push t k) ys = some s) :
    find s k = some t.count ∧ insert s k = none := by
  have valid := load_valid (valid_push h fresh) run
  have at_slot : ((xs ++ [k]) ++ ys)[t.count]? = some k := by
    rw [h.size, List.getElem?_append_left (by simp)]
    simp
  exact ⟨(find_exact valid).mpr at_slot, (duplicate valid).mpr (List.mem_of_getElem? at_slot)⟩

/-- Later IDs can be smaller than *all* earlier IDs. A bound on the external
number would answer both halves of this example incorrectly. -/
theorem reversed :
    ∃ t, load empty [91, 92, 0, 93] = some t ∧ t.run = 2 ∧
      atCut t 0 2 = none ∧ atCut t 92 2 = some 1 ∧ find t 0 = some 2 ∧ insert t 92 = none :=
  ⟨push (push (push (push empty 91) 92) 0) 93, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Mettapedia.Machines.Cursor.RecordPositions
