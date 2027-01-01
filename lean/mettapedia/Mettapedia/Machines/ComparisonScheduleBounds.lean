module

public import Mettapedia.Machines.ComparisonSchedule

/-!
# Sharpness and the cost of crossing a batch boundary

The coefficient seventeen is sharp for turns that grow by sixteen.
It is a statement about one discipline for serving two waiting sides,
with the work on a way counted in units of progress. It does not say
that every comparison procedure must adopt that discipline.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ComparisonMarks.Turn

variable {V : Type}

/-- In a round the side may exceed its allowance by at most one
unfinished batch. This bound is per round, even if a side gets
several separate pieces of service. -/
def Within (serial : Nat) (side : Bool) (bound : Nat) : Nat → List (Turn V) → Prop
  | _, [] => True
  | q, t :: ts => paid serial side t ≤ q + bound ∧ Within serial side bound (16*q) ts

theorem extra_per_round {serial q b : Nat} {s : Bool} {rs : List (Turn V)}
    (bounded : Within serial s b q rs) :
    excess serial s q rs ≤ b * rs.length := by
  induction rs generalizing q with
  | nil => simp [excess]
  | cons r rs ih =>
    rw [Within] at bounded
    have := ih bounded.2
    rw [List.length_cons, Nat.mul_succ, excess]
    omega

theorem rounds {q b : Nat} (h : b ≤ q) (n : Nat) : b * n ≤ budget q n := by
  induction n generalizing q with
  | zero => simp [budget]
  | succ n ih =>
    rw [Nat.mul_succ, budget]
    have := ih (q := 16*q) (by omega)
    omega

/-- A batch of 64 can have at most 63 units still open. Full
service on the last side charges the excess of all earlier rounds
to less than one additional traversal. The other work remains
explicit, including any unbounded operation outside the batches. -/
theorem batches {serial q : Nat} {s : Bool} {rs : List (Turn V)} {t : Turn V}
    (initial : 63 ≤ q) (served : short serial s q rs = 0)
    (bounded : Within serial (!s) 63 q (rs ++ [t])) :
    let path := rs.flatten ++ t
    total path ≤ q + 63 + 18 * paid serial s path + other serial path := by
  dsimp only
  have limit := bill serial s q rs t
  dsimp only at limit
  have all := extra_per_round bounded
  rw [List.length_append, List.length_singleton, Nat.mul_succ] at all
  have count := rounds initial rs.length
  have enough := balance serial s q rs
  rw [paid_append] at limit ⊢
  omega

namespace Sharp

/-- The first side starts at 0, leaves it immediately and takes its
full allowance before the second side gets to move. The second side
arrives at 0 one step into its last turn. No intermediate visit to
the positive addresses evicts the initial mark. -/
def mark (side : Bool) (x cost : Nat) : Arrival Nat := ⟨⟨0, side, x⟩, cost, 0⟩

def waiting : Nat → Nat → List (Turn Nat)
  | _, 0 => []
  | q, n+1 => [mark false (2*n+2) q, mark true (2*n+1) q] :: waiting (16*q) n

def earlier (q n : Nat) : Turn Nat :=
  [mark false 0 0, mark true (2*n+3) 0] ++ ((waiting q n).flatten ++ [mark false (2*n+2) (current q n)])

def trace (q n : Nat) : Turn Nat := earlier q n ++ [mark true 0 1]

theorem length (q n : Nat) : (waiting q n).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [waiting, ih]

theorem paid_waiting (s : Bool) (q n : Nat) :
    paid 0 s (waiting q n).flatten = budget q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [waiting, List.flatten_cons, paid_append, ih, budget]
    cases s <;> simp [paid, mark]

theorem full (s : Bool) (q n : Nat) :
    short 0 s q (waiting q n) = 0 ∧ excess 0 s q (waiting q n) = 0 := by
  induction n generalizing q with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [waiting, short, excess, (ih (16*q)).1, (ih (16*q)).2]
    cases s <;> simp [paid, mark]

theorem cost (q n : Nat) :
    total (trace q n) = q + 17 * budget q n + 1 ∧
    paid 0 true (trace q n) = budget q n + 1 := by
  have nums : total (waiting q n).flatten = 2 * budget q n := by
    induction n generalizing q with
    | zero => rfl
    | succ n ih =>
      rw [waiting, List.flatten_cons, budget]
      unfold total at *
      simp only [List.map_append, List.sum_append, ih]
      simp [mark]
      omega
  have h := geometric q n
  constructor
  · unfold total at *
    simp only [trace, earlier, List.map_append, List.sum_append, nums, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, mark]
    omega
  · rw [trace, earlier, paid_append, paid_append, paid_append, paid_waiting]
    simp [paid, mark]

def slot : Address Nat := fun _ n => n

theorem seen (q n : Nat) : Retained slot 1 0 ((trace q n).map Arrival.visit) := by
  refine ⟨[], (mark true (2*n+3) 0 :: ((waiting q n).flatten ++ [mark false (2*n+2) (current q n)])).map Arrival.visit,
    [], false, 0, ?_, by decide, ?_⟩
  · simp [trace, earlier, mark]
  · have away : ∀ a ∈ (waiting q n).flatten, a.visit.value ≠ 0 := by
      induction n generalizing q with
      | zero => simp [waiting]
      | succ n ih =>
        rw [waiting, List.flatten_cons, List.forall_mem_append]
        exact ⟨by simp [mark], ih (16*q)⟩
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    right
    change t.visit.value ≠ 0
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [mark]
    rcases List.mem_append.mp ht with h | h
    · exact away t h
    · simp only [List.mem_singleton] at h
      rw [h]
      simp [mark]

/-- No visit before the last could have ended the comparison.
The parity classes give disjoint reachable sets for that prefix. -/
theorem no_earlier (q n : Nat) :
    search slot 1 0 (fun _ => none) ((earlier q n).map Arrival.visit) = false := by
  let step : Nat → Nat → Prop := fun x y => x % 2 = y % 2
  let start : Starts Nat := fun _ s => s.toNat
  have invariant : ∀ t ∈ (waiting q n).flatten, t.visit.side.toNat = t.visit.value % 2 := by
    induction n generalizing q with
    | zero => simp [waiting]
    | succ n ih =>
      rw [waiting, List.flatten_cons, List.forall_mem_append]
      refine ⟨?_, ih (16*q)⟩
      simp only [List.forall_mem_cons, mark, Bool.toNat_false, Bool.toNat_true,
        List.not_mem_nil, false_implies, implies_true, and_true]
      omega
  have legal : ∀ v ∈ (earlier q n).map Arrival.visit, v.reached step start := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    apply Relation.ReflTransGen.single
    change t.visit.side.toNat % 2 = t.visit.value % 2
    simp only [earlier, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with (rfl | rfl) | past | rfl
    · rfl
    · change 1 = (2 * n + 3) % 2
      omega
    · rw [invariant t past, Nat.mod_mod]
    · change 0 = (2 * n + 2) % 2
      omega
  have stays {u v : Nat} (h : Relation.ReflTransGen step u v) : u % 2 = v % 2 := by
    induction h with
    | refl => rfl
    | tail _ moved ih => exact ih.trans moved
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨x, left, right⟩ := search_sound (initial _ _ _) legal hit
  have impossible : 0 = (1 : Nat) := (stays left).trans (stays right).symm
  contradiction

/-- Every coefficient of at most sixteen fails for any fixed additive
allowance. This holds even with arbitrary space for marks, no wasted
credit and no extra work. -/
theorem sixteen_fails {q : Nat} (hq : 0 < q) (constant : Nat) :
    ∃ n, search slot 1 0 (fun _ => none) ((earlier q n).map Arrival.visit) = false ∧
      search slot 1 0 (fun _ => none) ((trace q n).map Arrival.visit) = true ∧
      16 * paid 0 true (trace q n) + constant < total (trace q n) := by
  let n := constant + 16
  refine ⟨n, no_earlier q n, detected (seen q n) _, ?_⟩
  rw [(cost q n).1, (cost q n).2]
  have scale := rounds (b := 1) hq n
  unfold n at *
  omega

end Sharp
end Mettapedia.Machines.ComparisonMarks.Turn
