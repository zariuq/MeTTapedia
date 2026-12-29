module

public import Mathlib.Data.List.Nodup
public import Lean.Elab.Tactic.Omega

/-!
# Admission, transfer and cancellation

A request owns its place from the moment of admission. The worker takes
ownership when it starts. Requests are identified by tickets rather than
the computation they ask for. Cancelling an offer and finishing a worker
are therefore different operations.

The specification for a bounded service is an arrival list with withdrawn
and completed requests erased. Its first n entries hold places. The machine
maintains two lists and only moves the next waiter on a release.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ResourceAdmission

variable {K : Type} {n : Nat}

structure Book (K : Type) where
  held : List K
  waiting : List K

namespace Book

def order (b : Book K) : List K := b.held ++ b.waiting

structure Valid (n : Nat) (b : Book K) : Prop where
  unique : b.order.Nodup
  bound : b.held.length ≤ n
  full : b.waiting ≠ [] → b.held.length = n

variable {b : Book K}

theorem Valid.split (h : Valid n b) :
    b.held = b.order.take n ∧ b.waiting = b.order.drop n := by
  by_cases e : b.waiting = []
  · simp only [order, e, List.append_nil, List.take_of_length_le h.bound,
      List.drop_eq_nil_of_le h.bound, and_self]
  · rw [← h.full e]
    simp [order]

def offer (n : Nat) (b : Book K) (k : K) : Book K :=
  if b.held.length < n then ⟨b.held ++ [k], b.waiting⟩
  else ⟨b.held, b.waiting ++ [k]⟩

theorem offer_order (h : Valid n b) (k : K) :
    (offer n b k).order = b.order ++ [k] := by
  unfold offer
  split
  · rename_i room
    have empty : b.waiting = [] := by
      by_contra ne
      exact (Nat.ne_of_lt room) (h.full ne)
    simp [order, empty]
  · simp [order]

theorem Valid.offer {k : K} (h : Valid n b) (fresh : k ∉ b.order) :
    Valid n (Book.offer n b k) := by
  constructor
  · rw [offer_order h, List.nodup_append_comm]
    simpa using And.intro fresh h.unique
  · have := h.bound
    unfold Book.offer
    split <;> simp only [List.length_append, List.length_singleton] <;> omega
  · have := h.bound
    unfold Book.offer
    split
    · intro nonempty
      have := h.full nonempty
      omega
    · exact fun _ => show b.held.length = n by omega

variable [DecidableEq K]

def release (b : Book K) (k : K) : Book K :=
  if k ∈ b.held then
    match b.waiting with
    | [] => ⟨b.held.erase k, []⟩
    | w :: ws => ⟨b.held.erase k ++ [w], ws⟩
  else ⟨b.held, b.waiting.erase k⟩

theorem release_order (b : Book K) (k : K) :
    (b.release k).order = b.order.erase k := by
  unfold release order
  split
  · rename_i member
    rw [List.erase_append_left _ member]
    cases b.waiting <;> simp
  · rename_i missing
    exact (List.erase_append_right _ missing).symm

theorem Valid.release (h : Valid n b) (k : K) : Valid n (b.release k) := by
  refine ⟨by rw [release_order]; exact h.unique.erase k, ?_, ?_⟩
  · have bound := h.bound
    unfold Book.release
    split
    · rename_i member
      have pos := List.length_pos_of_mem member
      cases b.waiting <;> simp only [List.length_append, List.length_singleton,
        List.length_erase_of_mem member] <;> omega
    · exact bound
  · unfold Book.release
    split
    · rename_i member
      cases e : b.waiting with
      | nil => exact fun ne => False.elim (ne rfl)
      | cons w ws =>
        have full := h.full (by simp [e])
        have pos := List.length_pos_of_mem member
        simp only [List.length_append, List.length_singleton, List.length_erase_of_mem member]
        omega
    · exact fun ne => h.full fun e => ne (by simp [e])

theorem held_survives {i k : K} (mem : i ∈ b.held) (ne : i ≠ k) :
    i ∈ (b.release k).held := by
  unfold release
  split
  · have m : i ∈ b.held.erase k := (List.mem_erase_of_ne ne).mpr mem
    cases b.waiting <;> simp [m]
  · exact mem

theorem Valid.released (h : Valid n b) (k : K) : k ∉ (b.release k).order := by
  rw [release_order]
  exact h.unique.not_mem_erase

theorem Valid.cancel_twice (h : Valid n b) (k : K) :
    (b.release k).release k = b.release k := by
  have abs := h.released k
  simp only [order, List.mem_append, not_or] at abs
  rw [Book.release, ite_eq_right abs.left, List.erase_of_not_mem abs.right]

theorem next_waiter {k w : K} {ws : List K} (member : k ∈ b.held)
    (head : b.waiting = w :: ws) :
    w ∈ (b.release k).held ∧ (b.release k).waiting = ws := by
  simp [release, member, head]

end Book

/-! The two owners of a place hand it over exactly once. Generation keys
are fresh identities of service declarations, independent of user labels. -/

variable {G : Type}

structure Pool (G K : Type) where
  key : G
  book : Book K
  worker : K → Bool

inductive Event (G K : Type) where
  | offer (k : K)
  | start (k : K)
  | withdraw (k : K)
  | finish (key : G) (k : K)
  | replace (key : G)

namespace Pool

variable {s : Pool G K}

def empty (g : G) : Pool G K := ⟨g, ⟨[], []⟩, fun _ => false⟩

structure Valid (n : Nat) (s : Pool G K) : Prop where
  slots : s.book.Valid n
  owned : ∀ i, s.worker i → i ∈ s.book.held

theorem empty_valid (g : G) : Valid n (empty g : Pool G K) := by
  refine ⟨⟨by simp [empty, Book.order], by simp [empty], by simp [empty]⟩, ?_⟩
  simp [empty]

variable [DecidableEq K]

def remove (s : Pool G K) (k : K) : Pool G K :=
  { s with book := s.book.release k, worker := fun i => if i = k then false else s.worker i }

theorem Valid.remove (h : Valid n s) (k : K) : Valid n (s.remove k) := by
  refine ⟨h.slots.release k, ?_⟩
  intro i owns
  by_cases eq : i = k
  · simp [Pool.remove, eq] at owns
  · simp only [Pool.remove, ite_eq_right eq] at owns
    exact Book.held_survives (h.owned i owns) eq

variable [DecidableEq G]

def step (n : Nat) (s : Pool G K) : Event G K → Pool G K
  | .offer k =>
    if k ∈ s.book.order then s else {s with book := s.book.offer n k}
  | .start k =>
    if k ∈ s.book.held then {s with worker := fun i => decide (i = k) || s.worker i} else s
  | .withdraw k => if s.worker k then s else s.remove k
  | .finish g k => if g = s.key ∧ s.worker k then s.remove k else s
  | .replace g => empty g

theorem Valid.step (h : Valid n s) (e : Event G K) : Valid n (Pool.step n s e) := by
  cases e with
  | offer k =>
    simp only [Pool.step]
    split
    · exact h
    · rename_i fresh
      refine ⟨h.slots.offer fresh, ?_⟩
      intro i owns
      have mem := h.owned i owns
      change i ∈ (s.book.offer n k).held
      unfold Book.offer
      split <;> simp [mem]
  | start k =>
    simp only [Pool.step]
    split
    · rename_i held
      refine ⟨h.slots, ?_⟩
      intro i owns
      simp only [Bool.or_eq_true, decide_eq_true_eq] at owns
      rcases owns with rfl | old
      · exact held
      · exact h.owned i old
    · exact h
  | withdraw k =>
    simp only [Pool.step]
    split
    · exact h
    · exact h.remove k
  | finish g k =>
    simp only [Pool.step]
    split
    · exact h.remove k
    · exact h
  | replace g => exact empty_valid g

theorem Valid.run (h : Valid n s) (events : List (Event G K)) :
    Valid n (events.foldl (Pool.step n) s) := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (h.step e)

theorem bounded_prefix (g : G) (events : List (Event G K)) :
    let b := (events.foldl (step n) (empty g)).book
    b.held = b.order.take n ∧ b.waiting = b.order.drop n ∧ b.order.Nodup := by
  have h := ((empty_valid (n := n) g).run events).slots
  exact ⟨h.split.1, h.split.2, h.unique⟩

theorem before_start {k : K} (h : Valid n s) (pending : s.worker k = false) :
    ∀ i, i ∈ (step n s (.withdraw k)).book.order ↔ i ≠ k ∧ i ∈ s.book.order := by
  intro i
  simp only [step, pending, Bool.false_eq_true, ite_false, remove, Book.release_order]
  exact h.slots.unique.mem_erase_iff

theorem after_start {k : K} (held : k ∈ s.book.held) :
    let started := step n s (.start k)
    step n started (.withdraw k) = started ∧
      (step n started (.finish s.key k)).book.order = s.book.order.erase k := by
  simp [step, held, remove, Book.release_order]

theorem old_exit {g : G} (stale : g ≠ s.key) (k : K) :
    step n s (.finish g k) = s := by
  simp [step, stale]

theorem duplicate_exit (s : Pool G K) (k : K) :
    let after := step n s (.finish s.key k)
    step n after (.finish s.key k) = after := by
  by_cases w : s.worker k <;> simp [step, w, remove]

/-- A label alone cannot distinguish an old completion from a current
one, even if the two incarnations have the same size and ticket number. -/
theorem label_reuse :
    let current : Pool Nat Nat := ⟨2, ⟨[7], []⟩, fun i => decide (i = 7)⟩
    (step 1 current (.finish 1 7)).book.held = [7] ∧
    (step 1 current (.finish 2 7)).book.held = [] := by
  decide

end Pool

/-! A reader can share a place with readers. A writer must be alone.
Priority only governs waiting requests, never preemption. The selection
rule needs a comparison, with no assumption that priorities are integers. -/

structure Policy (K : Type) where
  read : K → Bool
  higher : K → K → Bool

namespace Policy

variable (p : Policy K)

def share (i j : K) : Prop := p.read i ∧ p.read j

def enabled (b : Book K) (i : K) : Bool :=
  b.held.all (fun j => p.read i && p.read j) &&
  b.waiting.all (fun j => !p.higher j i)

def select (b : Book K) : Option K := b.waiting.find? (p.enabled b)

theorem enabled_iff (b : Book K) (i : K) :
    p.enabled b i ↔ (∀ j ∈ b.held, p.share i j) ∧ (∀ j ∈ b.waiting, ¬p.higher j i) := by
  simp [enabled, share, List.all_eq_true]

variable {p} {b : Book K} {i j : K}

theorem blocks_lower (waiting : j ∈ b.waiting) (higher : p.higher j i) :
    ¬p.enabled b i := fun yes => (p.enabled_iff b i).mp yes |>.2 j waiting higher

theorem writer_alone (safe : b.held.Pairwise p.share) (writer : i ∈ b.held)
    (exclusive : ¬p.read i) : b.held = [i] := by
  have only (l : List K) (h : l.Pairwise p.share) (m : i ∈ l) : l = [i] := by
    cases l with
    | nil => simp at m
    | cons a rest =>
      have all := (List.pairwise_cons.mp h).1
      rcases List.mem_cons.mp m with rfl | later
      · cases rest with
        | nil => rfl
        | cons z zs => exact False.elim (exclusive (all z (by simp)).1)
      · exact False.elim (exclusive (all i later).2)
  exact only _ safe writer

theorem selected (h : p.select b = some i) :
    (∀ j ∈ b.held, p.share i j) ∧ (∀ j ∈ b.waiting, ¬p.higher j i) ∧
    ∃ before after, b.waiting = before ++ i :: after ∧ ∀ j ∈ before, ¬p.enabled b j := by
  obtain ⟨yes, before, after, decomposition, earlier⟩ :=
    List.find?_eq_some_iff_append.mp h
  obtain ⟨a, w⟩ := (p.enabled_iff b i).mp yes
  exact ⟨a, w, before, after, decomposition, by simpa using earlier⟩

variable [DecidableEq K]

def grant (b : Book K) (i : K) : Book K := ⟨i :: b.held, b.waiting.erase i⟩

theorem grant_perm (member : i ∈ b.waiting) : b.order.Perm (grant b i).order :=
  ((List.perm_cons_erase member).append_left b.held).trans List.perm_middle

def drain (p : Policy K) : Nat → Book K → Book K
  | 0, b => b
  | steps + 1, b =>
    match p.select b with
    | none => b
    | some i => drain p steps (grant b i)

/-- Every grant removes one waiter. After at most one pass per waiter
the directory contains the same tickets, holds only compatible requests,
and has no eligible waiter left. -/
theorem drain_stable {steps : Nat} (enough : b.waiting.length ≤ steps)
    (safe : b.held.Pairwise p.share) :
    let c := p.drain steps b
    b.order.Perm c.order ∧ c.held.Pairwise p.share ∧ ∀ i ∈ c.waiting, ¬p.enabled c i := by
  induction steps generalizing b with
  | zero =>
    have empty : b.waiting = [] := by simpa using enough
    exact ⟨List.Perm.refl _, safe, by simp [drain, empty]⟩
  | succ steps ih =>
    simp only [drain]
    cases h : p.select b with
    | none => exact ⟨List.Perm.refl _, safe, List.find?_eq_none.mp h⟩
    | some i =>
      have member := List.mem_of_find?_eq_some h
      have less : (grant b i).waiting.length ≤ steps := by
        simp only [grant, List.length_erase_of_mem member]
        omega
      have compat : (grant b i).held.Pairwise p.share :=
        List.pairwise_cons.mpr ⟨(selected h).1, safe⟩
      obtain ⟨perm, final, stopped⟩ := ih less compat
      exact ⟨(grant_perm member).trans perm, final, stopped⟩

def withdraw (b : Book K) (k : K) : Book K := ⟨b.held.erase k, b.waiting.erase k⟩

theorem cancelled_absent (unique : b.order.Nodup) (safe : b.held.Pairwise p.share) (k : K) :
    let c := withdraw b k
    k ∉ (p.drain c.waiting.length c).order := by
  let c := withdraw b k
  have kept : c.held.Pairwise p.share := safe.erase k
  have balance := (drain_stable (Nat.le_refl c.waiting.length) kept).1
  obtain ⟨distinct, pending, _⟩ := List.nodup_append.mp unique
  change k ∉ (p.drain c.waiting.length c).order
  rw [← balance.mem_iff]
  exact fun found => (List.mem_append.mp found).elim distinct.not_mem_erase pending.not_mem_erase

theorem writer_and_readers :
    let p : Policy Nat := ⟨fun i => decide (i ≠ 2), fun j i => decide (j > i)⟩
    let held : Book Nat := ⟨[0], [1, 2, 3]⟩
    p.select held = some 3 ∧ p.select (grant held 3) = none ∧
      p.select (withdraw (grant held 3) 2) = some 1 := by
  decide

end Policy

end Mettapedia.Machines.ResourceAdmission
