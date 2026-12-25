module

public import Mettapedia.Machines.SharedContinuation
public import Mettapedia.Machines.ScopedCommit

/-!
# Stacks that share their older frames

In `SharedContinuation.Arena` many stacks of frames lie in one list, and each is known by its root,
the address of its newest frame. There frames are only added. This module has the other operations
of a stack, and gives frames back.

* `Arena.pop`, `Arena.put`: take frames off a stack, and put frames on it. Other stacks stay as they
  are (`Arena.expand_pop`, `Arena.put_spec`).
* `ScopedCommit.retainBottom n`: give back every frame above the address `n`. A stack with a root up
  to `n` does not change (`Arena.expand_retain`).
* `Arena.chain`: the addresses of the frames of a stack. Frames above the one at `a` lie at higher
  addresses, and the part of a chain up to `a` is the chain of `a` (`Arena.mem_chain_of_mem`).

Addresses stay what they are: a frame is never moved, and frames are given back only from the top.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedContinuation

open Mettapedia.Machines.ScopedCommit (retainBottom)

variable {Frame : Type}

/-! ## Taking frames off and putting frames on -/

/-- The root of a stack after `count` frames are taken away. -/
def Arena.pop (arena : Arena Frame) : ℕ → ℕ → ℕ
  | 0, root => root
  | count + 1, root =>
      match arena.read root with
      | some (_, parent) => Arena.pop arena count parent
      | none => 0

/-- Put frames on the stack with this root, so that the first of them is the newest. -/
def Arena.put (arena : Arena Frame) (root : ℕ) : List Frame → Arena Frame × ℕ
  | [] => (arena, root)
  | frame :: rest =>
      let saved := Arena.put arena root rest
      ((frame, saved.2) :: saved.1, saved.1.length + 1)

theorem Arena.expand_pop (arena : Arena Frame) (valid : arena.Valid) (count : ℕ) {root : ℕ}
    (bound : root ≤ arena.length) :
    arena.expand (arena.pop count root) = (arena.expand root).drop count ∧
      arena.pop count root ≤ root := by
  induction count generalizing root with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ count ih =>
      rcases Nat.eq_zero_or_pos root with rfl | positive
      · simp [pop]
      · obtain ⟨frame, parent, found⟩ := arena.read_exists positive bound
        obtain ⟨-, -, less⟩ := arena.read_bounds valid found
        obtain ⟨same, le⟩ := ih (root := parent) (by omega)
        simp only [pop, found, arena.expand_read valid found, List.drop_succ_cons]
        exact ⟨same, by omega⟩

theorem Arena.put_spec (arena : Arena Frame) (valid : arena.Valid) {root : ℕ}
    (bound : root ≤ arena.length) (frames : List Frame) :
    Arena.Valid (arena.put root frames).1 ∧
      (arena.put root frames).2 ≤ (arena.put root frames).1.length ∧
      Arena.expand (arena.put root frames).1 (arena.put root frames).2 =
        frames ++ arena.expand root ∧
      (arena.put root frames).1.length = arena.length + frames.length ∧
      ∀ old ≤ arena.length, Arena.expand (arena.put root frames).1 old = arena.expand old := by
  induction frames with
  | nil => exact ⟨valid, bound, rfl, rfl, fun _ _ => rfl⟩
  | cons frame rest ih =>
      obtain ⟨valid', bound', same, length, others⟩ := ih
      refine ⟨⟨valid', bound'⟩, le_rfl, ?_, ?_, fun old less => ?_⟩
      · simp [put, expand, same]
      · simp only [put, List.length_cons, length]
        omega
      · simp only [put]
        rw [Arena.expand_old _ frame _ old (by omega)]
        exact others old less

/-- The new root is the newest address, if anything was put on. -/
theorem Arena.put_root (arena : Arena Frame) (root : ℕ) {frames : List Frame} (some : frames ≠ []) :
    (arena.put root frames).2 = (arena.put root frames).1.length := by
  cases frames with
  | nil => exact absurd rfl some
  | cons frame rest => rfl

/-- After frames are put on a stack the arena ends at its new root, or where it ended before if no
frame is new. -/
theorem Arena.length_put (arena : Arena Frame) {root : ℕ} (bound : root ≤ arena.length)
    (frames : List Frame) :
    (arena.put root frames).1.length = max (arena.put root frames).2 arena.length := by
  have grows : arena.length ≤ (arena.put root frames).1.length := by
    induction frames with
    | nil => exact le_rfl
    | cons frame rest ih => exact ih.trans (Nat.le_succ _)
  cases frames with
  | nil => exact (max_eq_right bound).symm
  | cons frame rest => exact (max_eq_left grows).symm

/-! ## Giving frames back -/

theorem Arena.valid_retain (arena : Arena Frame) (valid : arena.Valid) (n : ℕ) :
    Arena.Valid (retainBottom n arena) := arena.valid_drop valid _

theorem length_retain {X : Type} (n : ℕ) (places : List X) :
    (retainBottom n places).length = min n places.length := by
  simp only [retainBottom, List.length_drop]
  omega

/-- A stack whose frames all stay is not changed. -/
theorem Arena.expand_retain (arena : Arena Frame) {n root : ℕ} (inside : root ≤ n)
    (bound : root ≤ arena.length) :
    Arena.expand (retainBottom n arena) root = arena.expand root :=
  arena.expand_drop _ root (by rw [List.length_drop]; omega)

/-! ## The addresses of a stack -/

/-- The addresses of the frames of a stack, the newest first. -/
def Arena.chain : Arena Frame → ℕ → List ℕ
  | [], _ => []
  | (_, parent) :: older, root =>
      if root = older.length + 1 then root :: Arena.chain older parent else Arena.chain older root

theorem Arena.chain_old (arena : Arena Frame) (frame : Frame) (parent root : ℕ)
    (old : root ≤ arena.length) :
    Arena.chain ((frame, parent) :: arena) root = arena.chain root := by
  simp [chain, show root ≠ arena.length + 1 by omega]

@[simp] theorem Arena.chain_zero (arena : Arena Frame) : arena.chain 0 = [] := by
  induction arena with
  | nil => rfl
  | cons node older ih => simp [chain, ih]

theorem Arena.chain_read (arena : Arena Frame) (valid : arena.Valid) {root parent : ℕ}
    {frame : Frame} (found : arena.read root = some (frame, parent)) :
    arena.chain root = root :: arena.chain parent := by
  induction arena with
  | nil => simp [read] at found
  | cons node older ih =>
      rcases node with ⟨head, previous⟩
      rcases valid with ⟨valid, bound⟩
      by_cases atHead : root = older.length + 1
      · have same : head = frame ∧ previous = parent := by simpa [read, atHead] using found
        obtain ⟨rfl, rfl⟩ := same
        rw [chain_old older head previous previous bound]
        simp [chain, atHead]
      · have foundOld : Arena.read older root = some (frame, parent) := by
          simpa [read, atHead] using found
        have bounds := Arena.read_bounds older valid foundOld
        rw [chain_old older head previous parent (by omega)]
        simpa [chain, atHead] using ih valid foundOld

/-- A stack has as many addresses as frames. -/
theorem Arena.length_chain (arena : Arena Frame) (root : ℕ) :
    (arena.chain root).length = (arena.expand root).length := by
  induction arena generalizing root with
  | nil => rfl
  | cons node older ih =>
      rcases node with ⟨head, previous⟩
      simp only [chain, expand]
      split <;> simp [ih]

theorem Arena.chain_retain (arena : Arena Frame) {n root : ℕ} (inside : root ≤ n)
    (bound : root ≤ arena.length) :
    Arena.chain (retainBottom n arena) root = arena.chain root := by
  have less : root ≤ (arena.drop (arena.length - n)).length := by
    rw [List.length_drop]
    omega
  unfold retainBottom
  generalize arena.length - n = count at less ⊢
  clear bound inside
  induction count generalizing arena with
  | zero => rfl
  | succ count ih =>
      cases arena with
      | nil => rfl
      | cons node older =>
          rcases node with ⟨frame, parent⟩
          have smaller : root ≤ older.length := by
            have reduced : root ≤ older.length - count := by
              simpa only [List.drop_succ_cons, List.length_drop] using less
            omega
          rw [chain_old older frame parent root smaller]
          exact ih older less

/-- The addresses of a stack are its root and addresses below it. -/
theorem Arena.mem_chain_bounds (arena : Arena Frame) (valid : arena.Valid) {root a : ℕ}
    (member : a ∈ arena.chain root) : 0 < a ∧ a ≤ root ∧ root ≤ arena.length := by
  induction arena generalizing root with
  | nil => simp [chain] at member
  | cons node older ih =>
      rcases node with ⟨frame, parent⟩
      obtain ⟨valid, bound⟩ := valid
      simp only [chain] at member
      split at member
      · next here =>
          subst here
          rcases List.mem_cons.mp member with rfl | member
          · simp
          · have := ih valid member
            simp only [List.length_cons]
            omega
      · have := ih valid member
        simp only [List.length_cons]
        omega

theorem Arena.root_mem_chain (arena : Arena Frame) {root : ℕ} (positive : 0 < root)
    (bound : root ≤ arena.length) : root ∈ arena.chain root := by
  induction arena with
  | nil => simp at bound; omega
  | cons node older ih =>
      rcases node with ⟨frame, parent⟩
      simp only [chain]
      split
      · exact List.mem_cons_self ..
      · exact ih (by simp only [List.length_cons] at bound; omega)

/-- **Below one of its frames a stack is the stack of that frame.** -/
theorem Arena.mem_chain_of_mem (arena : Arena Frame) (valid : arena.Valid) {root a b : ℕ}
    (here : b ∈ arena.chain root) : a ∈ arena.chain b ↔ a ∈ arena.chain root ∧ a ≤ b := by
  induction arena generalizing root with
  | nil => simp [chain] at here
  | cons node older ih =>
      rcases node with ⟨frame, parent⟩
      obtain ⟨valid', bound⟩ := id valid
      have low := Arena.mem_chain_bounds ((frame, parent) :: older) valid here
      by_cases top : root = older.length + 1
      · have shape : Arena.chain ((frame, parent) :: older) root =
            root :: Arena.chain older parent := by simp [chain, top]
        rw [shape] at here ⊢
        rcases List.mem_cons.mp here with rfl | inside
        · rw [shape]
          refine ⟨fun member => ⟨member, ?_⟩, fun both => both.1⟩
          rcases List.mem_cons.mp member with rfl | member
          · exact le_rfl
          · have := Arena.mem_chain_bounds older valid' member
            omega
        · have under := Arena.mem_chain_bounds older valid' inside
          rw [chain_old older frame parent b (by omega), ih valid' inside, List.mem_cons]
          constructor
          · rintro ⟨member, le⟩
            exact ⟨.inr member, le⟩
          · rintro ⟨rfl | member, le⟩
            · omega
            · exact ⟨member, le⟩
      · have shape : Arena.chain ((frame, parent) :: older) root = Arena.chain older root := by
          simp [chain, top]
        rw [shape] at here ⊢
        have under := Arena.mem_chain_bounds older valid' here
        rw [chain_old older frame parent b (by omega)]
        exact ih valid' here

/-- What is taken off the top of a stack leaves an older part of it. -/
theorem Arena.pop_mem (arena : Arena Frame) (valid : arena.Valid) (count : ℕ) {root : ℕ}
    (bound : root ≤ arena.length) :
    arena.pop count root = 0 ∨ arena.pop count root ∈ arena.chain root := by
  induction count generalizing root with
  | zero =>
      rcases Nat.eq_zero_or_pos root with rfl | positive
      · exact .inl rfl
      · exact .inr (arena.root_mem_chain positive bound)
  | succ count ih =>
      simp only [pop]
      cases found : arena.read root with
      | none => exact .inl rfl
      | some node =>
          obtain ⟨frame, parent⟩ := node
          obtain ⟨-, -, less⟩ := arena.read_bounds valid found
          rw [arena.chain_read valid found]
          exact (ih (root := parent) (by omega)).imp_right (List.mem_cons_of_mem _)

/-- The addresses that putting frames on a stack makes are the next free ones. -/
theorem Arena.mem_chain_put (arena : Arena Frame) (valid : arena.Valid) {root : ℕ}
    (bound : root ≤ arena.length) (frames : List Frame) {a : ℕ} :
    a ∈ Arena.chain (arena.put root frames).1 (arena.put root frames).2 ↔
      arena.length < a ∧ a ≤ arena.length + frames.length ∨ a ∈ arena.chain root := by
  induction frames with
  | nil =>
      simp only [put, List.length_nil, Nat.add_zero]
      exact ⟨.inr, fun h => h.resolve_left (by omega)⟩
  | cons frame rest ih =>
      obtain ⟨-, -, -, length, -⟩ := arena.put_spec valid bound rest
      simp only [put, chain, ite_true, List.mem_cons, ih, length, List.length_cons]
      constructor
      · rintro (rfl | ⟨low, high⟩ | member)
        · exact .inl ⟨by omega, by omega⟩
        · exact .inl ⟨low, by omega⟩
        · exact .inr member
      · rintro (⟨low, high⟩ | member)
        · by_cases top : a = arena.length + rest.length + 1
          · exact .inl top
          · exact .inr (.inl ⟨low, by omega⟩)
        · exact .inr (.inr member)

theorem Arena.chain_put_old (arena : Arena Frame) (valid : arena.Valid) {root : ℕ}
    (bound : root ≤ arena.length) (frames : List Frame) {old : ℕ} (less : old ≤ arena.length) :
    Arena.chain (arena.put root frames).1 old = arena.chain old := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
      obtain ⟨-, -, -, length, -⟩ := arena.put_spec valid bound rest
      simp only [put]
      rw [Arena.chain_old _ frame _ old (by omega)]
      exact ih

#print axioms Arena.expand_pop
#print axioms Arena.put_spec
#print axioms Arena.expand_retain
#print axioms Arena.chain_retain
#print axioms Arena.mem_chain_of_mem
#print axioms Arena.pop_mem
#print axioms Arena.mem_chain_put

end Mettapedia.Machines.SharedContinuation
