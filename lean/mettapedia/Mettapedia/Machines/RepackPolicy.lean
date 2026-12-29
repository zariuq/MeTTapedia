module

public import Mettapedia.Machines.BucketProbe

/-!
# Charging an index rebuild to the work that justifies it

An overflow mark can describe a live collision even after a successful
rebuild. Waiting for enough deletions bounds the total capacity scanned
for repacking. Neither an allocation failure nor a table that always
collides invalidates the bound. Ordinary growth and tracing a collection
are separate charges.

The size chosen after a collection has a different purpose from a
decision to retry growth. Sizing must work between retry points.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RepackPolicy

/-- Ceiling of (live + 2) / 6, without adding to the large operand. -/
def required (live : Nat) : Nat :=
  live / 6 + 1 + if live % 6 = 5 then 1 else 0

theorem enough (live buckets : Nat) :
    required live ≤ buckets ↔ live + 2 ≤ 6 * buckets := by
  unfold required
  split <;> omega

/-- Choose by doubling. This relation includes the stopping test and
every step, so the final capacity need not be guessed. -/
inductive Choose (demand : Nat) : Nat → Nat → Prop where
  | stop {b} : demand ≤ b → Choose demand b b
  | more {b result} : b < demand → Choose demand (2*b) result → Choose demand b result

theorem exists_size (demand b : Nat) (pos : 0 < b) : ∃ result, Choose demand b result := by
  by_cases enough : demand ≤ b
  · exact ⟨b,.stop enough⟩
  · obtain ⟨result,done⟩ := exists_size demand (2*b) (by omega)
    exact ⟨result,.more (by omega) done⟩
termination_by demand - b
decreasing_by omega

variable {live b result : Nat}

theorem Choose.bound (s : Choose (required live) b result) :
    live + 2 ≤ 6 * result ∧ b ≤ result ∧ (result = b ∨ 3 * result < live + 2) := by
  induction s with
  | stop h => exact ⟨(enough _ _).mp h,le_rfl,.inl rfl⟩
  | @more b result short _ ih =>
    have : ¬ live + 2 ≤ 6 * b := mt (enough _ _).mpr (Nat.not_le.mpr short)
    omega

theorem Choose.power (s : Choose (required live) b result) :
    ∃ k : Nat, result = 2^k * b := by
  induction s with
  | stop => exact ⟨0,by simp⟩
  | more _ _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨k+1,by rw [Nat.pow_succ,Nat.mul_assoc]⟩

theorem Choose.least (s : Choose (required live) b result) (k : Nat)
    (room : live + 2 ≤ 6 * (2^k * b)) : result ≤ 2^k * b := by
  induction s generalizing k with
  | @stop b _ =>
    exact Nat.le_mul_of_pos_left b (Nat.two_pow_pos k)
  | more short _ ih =>
    cases k with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at room
      exact False.elim (Nat.not_le.mpr short ((enough _ _).mpr room))
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_assoc] at room ⊢
      exact ih k room

/-- Even the first live trigger at 75% needs a linear number of
insertions after the choice at 60%. This holds for odd sizes too. -/
theorem Choose.headroom (s : Choose (required live) b result)
    (added : Nat) (trigger : result * 7 + result / 2 ≤ live + added) :
    result + result / 2 + 2 ≤ added := by
  have room := s.bound.1
  omega

/-- Size calculations stay in range for an index whose allocated
buckets have 64 bytes and at most ten slots. -/
theorem Choose.range (s : Choose (required live) b result) (old limit : Nat)
    (start : b ≤ old) (allocated : 64 * old ≤ limit)
    (valid : live ≤ 10 * old) (pos : 0 < old) :
    live + 2 ≤ limit ∧ 6 * result ≤ limit ∧ 2 * result ≤ limit := by
  have := s.bound
  omega

/-- A growth retry schedule can say "wait" at a size that is already
too crowded after collection. -/
def growthCheck (n b : Nat) : Bool :=
  b == 0 || (n >= b * 7 + b / 2 && (n >= b * 9 || n % (max 1 (b / 16)) == 0))

theorem retry_control :
    growthCheck 584486 65536 = false ∧
    ¬ Choose (required 584484) 65536 65536 ∧
    Choose (required 584484) 65536 131072 := by
  refine ⟨by decide +kernel, fun e => ?_, .more (by decide +kernel) (.stop (by decide +kernel))⟩
  have := e.bound
  omega

/-- Saturating addition in a bounded counter. Test the remaining
space before doing an addition. -/
def deposit (cap balance removed : Nat) : Nat :=
  if cap ≤ balance ∨ cap - balance ≤ removed then cap else balance + removed

theorem deposit_exact (cap balance removed : Nat) :
    deposit cap balance removed = min cap (balance + removed) := by
  unfold deposit
  split <;> omega

theorem safe_add (cap balance removed limit : Nat) (allocated : cap ≤ limit)
    (room : ¬ (cap ≤ balance ∨ cap - balance ≤ removed)) :
    balance + removed ≤ limit := by omega

theorem accumulate (cap balance a b : Nat) :
    deposit cap (deposit cap balance a) b = deposit cap balance (a+b) := by
  simp only [deposit_exact]
  omega

/-- An empty account cannot trigger a repack. A crowded table may
request twice the current capacity. -/
def due (cap overflow credit : Nat) : Bool :=
  cap != 0 && overflow >= cap / 2 && credit >= cap

def ask (cap live : Nat) : Nat := if 5*cap ≤ live then 2*cap else cap

theorem ask_bound (cap live : Nat) : cap ≤ ask cap live ∧ ask cap live ≤ 2*cap := by
  unfold ask
  split <;> omega

theorem due_after (cap balance removed overflow : Nat) :
    due cap overflow (deposit cap balance removed) = true ↔
      0 < cap ∧ cap / 2 ≤ overflow ∧ cap ≤ balance + removed := by
  simp only [due,deposit_exact,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  omega

/-- A removal can be followed by a decision immediately or much
later. A successful growth or a full collection forgets old credit.
One probe of the policy can attempt at most one repack. -/
inductive Event where
  | remove (cap count : Nat)
  | poll (cap overflow live : Nat)
  | reset

structure Account where
  credit : Nat
  removed : Nat
  scanned : Nat
  requested : Nat
  deriving DecidableEq, Repr

def initial : Account := ⟨0,0,0,0⟩

def update (s : Account) : Event → Account
  | .remove cap n => { s with credit := deposit cap s.credit n, removed := s.removed + n }
  | .poll cap overflow used =>
    if due cap overflow s.credit then
      ⟨0, s.removed, s.scanned + cap, s.requested + ask cap used⟩
    else s
  | .reset => { s with credit := 0 }

def Account.Balanced (s : Account) :=
  s.credit + s.scanned ≤ s.removed ∧ s.scanned ≤ s.requested ∧ s.requested ≤ 2*s.scanned

theorem Account.Balanced.step {s : Account} (ok : s.Balanced) (e : Event) :
    (update s e).Balanced := by
  unfold Balanced at *
  cases e with
  | remove cap n =>
    simp only [update, deposit_exact]
    omega
  | reset =>
    simp only [update]
    omega
  | poll cap overflow used =>
    simp only [update]
    split
    · rename_i h
      simp only [due,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
      have := ask_bound cap used
      dsimp only
      omega
    · exact ok

theorem Account.Balanced.after {s : Account} (ok : s.Balanced) (es : List Event) :
    (es.foldl update s).Balanced := by
  induction es generalizing s with
  | nil => exact ok
  | cons e es ih => exact ih (ok.step e)

def Event.deletions : Event → Nat
  | .remove _ n => n
  | _ => 0

theorem count (es : List Event) (s : Account) :
    (es.foldl update s).removed = s.removed + (es.map Event.deletions).sum := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,← Nat.add_assoc]
    cases e with
    | poll cap pressure used => simp only [update]; split <;> simp [Event.deletions]
    | _ => rfl

/-- Arbitrary capacities, persistent overflow marks and failed
attempts are allowed. The charges count buckets, not key probes. -/
theorem amortized (es : List Event) :
    let work := es.foldl update initial
    work.scanned + work.credit ≤ (es.map Event.deletions).sum ∧
    work.requested ≤ 2 * (es.map Event.deletions).sum := by
  have inv := (show initial.Balanced by simp [Account.Balanced,initial]).after es
  have exactCount := count es initial
  unfold Account.Balanced at inv
  dsimp only [initial] at exactCount inv ⊢
  omega

theorem no_retry {s : Account} {cap overflow used : Nat}
    (attempt : due cap overflow s.credit = true) (next pressure demand : Nat) :
    update (update s (.poll cap overflow used)) (.poll next pressure demand) =
      update s (.poll cap overflow used) := by
  have no : due next pressure 0 = false := by
    by_cases zero : next = 0
    · simp [due,zero]
    · have h : ¬ 0 ≥ next := by omega
      simp [due,h]
  simp only [update,attempt,↓reduceIte,no,Bool.false_eq_true]

theorem doubling_control :
    [Event.remove 128 128,.poll 128 64 640, .poll 128 64 640].foldl update initial =
      ⟨0,128,128,256⟩ := by decide +kernel

theorem missing_pressure :
    [Event.remove 128 260,.poll 128 63 640].foldl update initial =
      ⟨128,260,0,0⟩ := by decide +kernel

section Publication

open BucketProbe

variable {B K I T : Type} [DecidableEq B] [DecidableEq K]
  {p : Layout B K I T} {t : Table B I T}

/-- The accounting decision is made before the attempt. The physical
layout can change only if both allocation and rebuilding succeed. -/
def maintain (s : Account) (cap pressure live ways : Nat) (allocated : Bool)
    (p : Layout B K I T) (t : Table B I T) (entries : List (Entry I T)) :
    Account × Table B I T :=
  (update s (.poll cap pressure live),
   if due cap pressure s.credit && allocated then rebuild ways p t entries else t)

theorem maintain_exact (s : Account) (cap pressure live ways : Nat) (allocated : Bool)
    (ok : Visible p t) (unique : Canonical p t)
    (entries : List (Entry I T)) (complete : ∀ i, i ∈ entries.map Entry.id ↔ Stored t i) (key : K) :
    lookup p (maintain s cap pressure live ways allocated p t entries).2 key = lookup p t key := by
  dsimp only [maintain]
  split
  · exact rebuild_exact ok unique entries complete key
  · rfl

theorem allocation_failure {s : Account} {cap pressure : Nat}
    (attempt : due cap pressure s.credit = true) (live ways : Nat) (entries : List (Entry I T)) :
    let result := maintain s cap pressure live ways false p t entries
    result.1.credit = 0 ∧ result.1.scanned = s.scanned + cap ∧ result.2 = t := by
  simp [maintain, update,attempt]

end Publication

end Mettapedia.Machines.RepackPolicy
