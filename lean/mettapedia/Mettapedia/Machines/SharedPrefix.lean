module

public import Mettapedia.Machines.ResumableRegion

/-!
# Many readers of one deterministic production

A request names an absolute position, which may be earlier than
the last request. The producer retains only its residual and the
observations of past transitions. An observation can carry a silent
step, a repeated value, a charge and the new status. A final residual
need not denote successful completion.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.SharedPrefix

open MachineCore

variable {T E : Type} (M : MachineCore T) (note : M.State → M.State → E)

def history : Nat → M.State → List E
  | 0, _ => []
  | n + 1, s =>
    match M.step s with
    | none => []
    | some t => note s t :: history n t

theorem length (n : Nat) (s : M.State) :
    (history M note n s).length = (M.runSlice n s).2 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : M.step s <;> simp [history, h, ih, runSlice]

theorem stopped {s : M.State} (h : M.step s = none) (n : Nat) :
    history M note n s = [] := by
  cases n <;> simp [history, h]

theorem append (m n : Nat) (s : M.State) :
    history M note (m + n) s =
      history M note m s ++ history M note n (M.runSlice m s).1 := by
  induction m generalizing s with
  | zero => simp [history, runSlice]
  | succ m ih =>
    cases h : M.step s with
    | none => simp [Nat.succ_add, history, runSlice, h, stopped M note h]
    | some t => simp [Nat.succ_add, history, runSlice, h, ih]

theorem take_history (m n : Nat) (s : M.State) (le : m ≤ n) :
    (history M note n s).take m = history M note m s := by
  induction m generalizing n s with
  | zero => simp [history]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases h : M.step s with
      | none => simp [history, h]
      | some t => simp [history, h, ih n t (by omega)]

structure Tape (E S : Type) where
  past : List E
  next : S

def start (origin : M.State) : Tape E M.State := ⟨[], origin⟩

def upto (n : Nat) (s : M.State) : Tape E M.State :=
  ⟨history M note n s, (M.runSlice n s).1⟩

variable (price : M.State → Nat)

/-- Produce only beyond the currently known prefix. -/
def extend (tape : Tape E M.State) (target : Nat) : Nat × Tape E M.State :=
  let fuel := target - tape.past.length
  let fresh := upto M note fuel tape.next
  (M.sliceCost price fuel tape.next, ⟨tape.past ++ fresh.past, fresh.next⟩)

theorem extend_upto (s : M.State) (m n : Nat) :
    (extend M note price (upto M note m s) n).2 = upto M note (max m n) s ∧
    M.sliceCost price m s + (extend M note price (upto M note m s) n).1 =
      M.sliceCost price (max m n) s := by
  have split : max m n = m + (n - m) := by omega
  unfold extend upto
  simp only [length, split, append, runSlice_add, sliceCost_add]
  rcases (M.runSlice_used_le m s).eq_or_lt with full | early
  · rw [full]
    exact ⟨rfl, rfl⟩
  · have final := M.runSlice_under_budget_final m s early
    simp only [stopped M note final, runSlice_of_final M _ final,
      sliceCost_of_final M price _ final, and_self]

/-- Every reader sees its own prefix, independently of previous demand. -/
theorem read_after_extend (s : M.State) (m n : Nat) :
    ((extend M note price (upto M note m s) n).2.past.take n) =
      history M note n s := by
  rw [(extend_upto M note price s m n).1]
  exact take_history M note _ _ s (le_max_right m n)

structure Receipt (E S : Type) where
  observed : List (List E)
  cost : Nat
  saved : Tape E S

def serve (tape : Tape E M.State) : List Nat → Receipt E M.State
  | [] => ⟨[], 0, tape⟩
  | n :: ns =>
    let next := extend M note price tape n
    let later := serve next.2 ns
    ⟨next.2.past.take n :: later.observed, next.1 + later.cost, later.saved⟩

def furthest : List Nat → Nat
  | [] => 0
  | n :: ns => max n (furthest ns)

theorem schedule (s : M.State) (ns : List Nat) (m : Nat) :
    let r := serve M note price (upto M note m s) ns
    r.observed = ns.map (fun n => history M note n s) ∧
    r.saved = upto M note (max m (furthest ns)) s ∧
    M.sliceCost price m s + r.cost = M.sliceCost price (max m (furthest ns)) s := by
  induction ns generalizing m with
  | nil => simp [serve, furthest]
  | cons n ns ih =>
    obtain ⟨out, saved, cost⟩ := ih (max m n)
    obtain ⟨next, paid⟩ := extend_upto M note price s m n
    simp only [serve, List.map_cons, read_after_extend]
    simp only [next, out, saved, furthest,
      ← max_assoc, ← Nat.add_assoc, paid, cost, and_self]

theorem from_start (s : M.State) (ns : List Nat) :
    let r := serve M note price (start M s) ns
    r.observed = ns.map (fun n => history M note n s) ∧
    r.saved = upto M note (furthest ns) s ∧
    r.cost = M.sliceCost price (furthest ns) s := by
  have base : upto M note 0 s = start M s := rfl
  simpa only [base, Nat.zero_max, sliceCost_zero, Nat.zero_add] using schedule M note price s ns 0

/-- The window after a reader's previous position. Discarding everything
before the slowest reader cannot change a current or future window. -/
theorem window (s : M.State) (high base fromPos count : Nat) (behind : base ≤ fromPos) :
    let tape := (extend M note price (upto M note high s) (fromPos + count)).2
    ((tape.past.drop base).drop (fromPos - base)).take count =
      history M note count (M.runSlice fromPos s).1 := by
  have slice := read_after_extend M note price s high (fromPos + count)
  simp only [List.drop_drop, Nat.add_sub_of_le behind]
  rw [List.take_drop, slice, append]
  rcases (M.runSlice_used_le fromPos s).eq_or_lt with full | early
  · have size := (length M note fromPos s).trans full
    exact (congrArg (fun n => List.drop n (history M note fromPos s ++
      history M note count (M.runSlice fromPos s).1)) size.symm).trans List.drop_left
  · have final := M.runSlice_under_budget_final fromPos s early
    rw [stopped M note final, List.append_nil]
    exact List.drop_eq_nil_of_le ((length M note fromPos s).le.trans early.le)

theorem furthest_perm {xs ys : List Nat} (perm : xs.Perm ys) : furthest xs = furthest ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [furthest, ih]
  | swap => simp only [furthest, max_left_comm]
  | trans _ _ left right => exact left.trans right

theorem interleaving (s : M.State) {xs ys : List Nat} (perm : xs.Perm ys) :
    let a := serve M note price (start M s) xs
    let b := serve M note price (start M s) ys
    a.observed.Perm b.observed ∧ a.saved = b.saved ∧ a.cost = b.cost := by
  obtain ⟨ox, sx, cx⟩ := from_start M note price s xs
  obtain ⟨oy, sy, cy⟩ := from_start M note price s ys
  simp only
  rw [ox, oy, sx, sy, cx, cy, furthest_perm perm]
  exact ⟨perm.map _, rfl, rfl⟩

namespace Examples

/-- Two occurrences with the same payload and a silent transition
between them. An absolute request can also pass the end of the run. -/
def source : MachineCore (List (Option Nat)) where
  State := List (Option Nat)
  load := id
  step
    | [] => none
    | _ :: xs => some xs

def arrival (s : source.State) (_ : source.State) : Option Nat := s.head?.join

def left : source.State := [some 7, none, some 7]
def right : source.State := [none, some 7, some 7]

theorem two_readers :
    let r := serve source arrival (fun _ => 1) (start source left) [1, 5, 2, 5]
    r.observed = [[some 7], [some 7, none, some 7], [some 7, none], [some 7, none, some 7]] ∧
    r.cost = 3 := by
  obtain ⟨answers, _, spent⟩ := from_start source arrival (fun _ => 1) left [1, 5, 2, 5]
  rw [sliceCost_unit] at spent
  exact ⟨answers, spent⟩

/-- The order and multiplicity of *answers*, the number of advances
and the final status together still do not determine the first page. -/
theorem forgotten_silence :
    (history source arrival 3 left).filterMap id = (history source arrival 3 right).filterMap id ∧
    source.runSlice 3 left = source.runSlice 3 right ∧
    (history source arrival 1 left).filterMap id ≠ (history source arrival 1 right).filterMap id := by
  exact ⟨rfl, rfl, by decide⟩

end Examples

end Mettapedia.Machines.SharedPrefix
