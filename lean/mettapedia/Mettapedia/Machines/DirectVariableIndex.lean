module

public import Mettapedia.Machines.VariableIndex

/-!
# Direct positions until the first collision

A short address can stand for a long variable identity only as long
as each occupied address serves one key. A read confirms the whole
identity. A conflicting insertion indexes the old prefix by full keys
before extending it. Cutting a suffix preserves all the earlier positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DirectVariableIndex

open VariableIndex

variable {K A : Type} [DecidableEq K]

inductive Index (K A : Type) where
  | direct (slots : A → Option ℕ)
  | full (keys : K → Option ℕ)

def propose (address : K → A) : Index K A → K → Option ℕ
  | .direct slots => slots ∘ address
  | .full keys => keys

def reindex (xs : List K) (x : K) :=
  if x ∈ xs then some (xs.idxOf x) else none

theorem reindex_complete (xs : List K) : Complete xs (reindex xs) := by
  intro x hx
  have within := List.idxOf_lt_length_iff.mpr hx
  exact ⟨xs.idxOf x, by simp [reindex, hx], List.getElem?_eq_some_iff.mpr
    ⟨within, List.idxOf_get within⟩⟩

/-- The caller appends a key after a negative lookup. In direct mode,
an occupied address can therefore hold a different key. -/
def enter [DecidableEq A] (address : K → A) (xs : List K) (x : K) : Index K A → Index K A
  | .direct slots =>
    if slots (address x) = none then
      .direct (Function.update slots (address x) (some xs.length))
    else
      .full (Function.update (reindex xs) x (some xs.length))
  | .full keys => .full (Function.update keys x (some xs.length))

theorem enter_complete [DecidableEq A] (address : K → A) {xs : List K} {index : Index K A}
    (complete : Complete xs (propose address index)) (x : K) :
    Complete (xs ++ [x]) (propose address (enter address xs x index)) := by
  cases index with
  | full keys => exact complete_append x complete
  | direct slots =>
    rw [enter]
    split
    · rename_i free
      intro y hy
      rcases List.mem_append.mp hy with old | new
      · obtain ⟨p, proposed, found⟩ := complete y old
        change slots (address y) = some p at proposed
        have different : address y ≠ address x := by
          intro same
          rw [same, free] at proposed
          contradiction
        have within := (List.getElem?_eq_some_iff.mp found).choose
        exact ⟨p, by simp [propose, different, proposed],
          by rw [List.getElem?_append_left within, found]⟩
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨xs.length, by simp [propose], by simp⟩
    · exact complete_append x (reindex_complete xs)

omit [DecidableEq K] in
theorem distinct_position {xs : List K} {x : K} {i j : ℕ} (distinct : xs.Nodup)
    (a : xs[i]? = some x) (b : xs[j]? = some x) : i = j := by
  obtain ⟨_, hi⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.mp b
  exact distinct.getElem_inj_iff.mp (hi.trans hj.symm)

def retain (n : ℕ) {B : Type} (f : B → Option ℕ) (x : B) :=
  (f x).filter (· < n)

def rollback (n : ℕ) : Index K A → Index K A
  | .direct slots => .direct (retain n slots)
  | .full keys => .full (retain n keys)

omit [DecidableEq K] in
theorem rollback_complete (address : K → A) {xs : List K} {index : Index K A}
    (distinct : xs.Nodup) (complete : Complete xs (propose address index)) (n : ℕ) :
    Complete (xs.take n) (propose address (rollback n index)) := by
  intro x hx
  obtain ⟨i, before⟩ := List.mem_iff_getElem?.mp hx
  have bound : i < n := by
    have := (List.getElem?_eq_some_iff.mp before).choose
    simp at this
    omega
  obtain ⟨j, proposed, original⟩ := complete x (List.mem_of_mem_take hx)
  refine ⟨i, ?_, before⟩
  rw [List.getElem?_take_of_lt bound] at before
  obtain rfl := distinct_position distinct before original
  have keep : propose address (rollback n index) x = retain n (propose address index) x := by
    cases index <;> rfl
  simp [keep, retain, proposed, bound]

/-- At every retained position the observer obtains the original
rank's index. Unrelated keys with the same address are absent. -/
theorem answer_exact (address : K → A) {xs : List K} {index : Index K A}
    (distinct : xs.Nodup) (complete : Complete xs (propose address index)) (x : K) :
    lookup xs (propose address index) x = reindex xs x := by
  by_cases hx : x ∈ xs
  · obtain ⟨i, found⟩ := lookup_complete complete hx
    obtain ⟨j, rebuilt, atJ⟩ := reindex_complete xs x hx
    rw [found, rebuilt, distinct_position distinct (lookup_sound found) atJ]
  · simp [lookup_none hx, reindex, hx]

def initial : Index (ℕ × ℕ) ℕ :=
  enter Prod.fst [] (7,1) (.direct fun _ => none)

theorem dense : lookup [(7,1)] (propose Prod.fst initial) (7,1) = some 0 := by decide

theorem other_frame : lookup [(7,1)] (propose Prod.fst initial) (7,2) = none := by decide

theorem keeps_both :
    let next := enter Prod.fst [(7,1)] (7,2) initial
    lookup [(7,1),(7,2)] (propose Prod.fst next) (7,1) = some 0 ∧
    lookup [(7,1),(7,2)] (propose Prod.fst next) (7,2) = some 1 := by decide

theorem overwriting_loses_one :
    lookup [(7,1),(7,2)] (fun x => if x.1 = 7 then some 1 else none) (7,1) = none := by
  decide

end Mettapedia.Machines.DirectVariableIndex
