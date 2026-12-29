module

public import Mathlib.Data.List.Basic
public import Mettapedia.Machines.GuardedDispatch

/-!
# Rotation with cancellations, awakenings and unequal visit sizes

Deleting other queued jobs cannot increase the wait of a continuously
runnable occurrence. A wake enters at the rear. A successful visit can
be silent: service is indexed by the identity of the worker, not by
the value it may or may not have returned.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RotatingService

variable {J : Type} [DecidableEq J] {i j : J} {before after : List J}
    {width : ℕ} {tr : List (J × ℕ)}

private theorem survivors (f : J → Bool) (kept : f i = true)
    (xs : List J) : (xs.filter f).idxOf i ≤ xs.idxOf i := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : x = i
    · subst x; simp [kept]
    cases hit : f x <;> simp [hit,h] <;> omega

/-- A trace while i stays runnable. The rear includes the previous
worker if retained, as well as any jobs newly woken between visits.
The trace records actual allocations, not answers. -/
inductive Visits (i : J) (width : ℕ) :
    List J → List (J × ℕ) → List J → Prop where
  | stop (queue : List J) : Visits i width queue [] queue
  | pop {x xs events final} (budget : ℕ) (keep : J → Bool) (rear : List J)
      (retain : keep i = true)
      (present : i ∈ xs.filter keep ++ rear)
      (bound : (xs.filter keep ++ rear).length ≤ width)
      (rest : Visits i width (xs.filter keep ++ rear) events final) :
      Visits i width (x::xs) ((x,budget)::events) final

def paid (target : J) : List (J × ℕ) → ℕ
  | [] => 0
  | (x,n)::xs => (if x = target then n else 0) + paid target xs

def positive (target : J) (events : List (J × ℕ)) :=
  ∀ n, (target,n) ∈ events → 0 < n

/-- A visit to the watched job replenishes at most one queue width
of potential. A visit to anyone else strictly decreases the distance. -/
theorem Visits.bound (path : Visits i width before tr after)
    (start : i ∈ before) (supply : positive i tr) :
    tr.length + after.idxOf i ≤ before.idxOf i + width * paid i tr := by
  induction path with
  | stop => simp [paid]
  | @pop x xs events final n keep rear retain present bound _ ih =>
    have later := ih present (fun k hk => supply k (List.mem_cons_of_mem _ hk))
    by_cases h : x = i
    · subst x
      have ahead := List.idxOf_lt_length_of_mem present
      have one := Nat.mul_le_mul_left width (supply n List.mem_cons_self)
      simp only [List.length_cons,paid,ite_true,Nat.mul_add]
      omega
    · have old : i ∈ xs := (List.mem_cons.mp start).resolve_left (Ne.symm h)
      have there : i ∈ xs.filter keep := List.mem_filter.mpr ⟨old,retain⟩
      rw [List.idxOf_append_of_mem there] at later
      have less := survivors keep retain xs
      simp [paid,h]
      omega

theorem service (path : Visits i width before tr after)
    (start : i ∈ before) (cap : before.length ≤ width) (supply : positive i tr)
    {demand : ℕ} (slots : width * demand ≤ tr.length) :
    demand ≤ paid i tr := by
  have spend := path.bound start supply
  have ahead := List.idxOf_lt_length_of_mem start
  by_contra! h
  have := Nat.mul_le_mul_left width (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

open MachineCore SharedPrefix GuardedDispatch

variable {T E : Type} (M : MachineCore T) (note : M.State → M.State → E)

/-- Accumulate the observed transitions of a single worker while
other workers get their own visits. Their events do not count for it. -/
def observe (target : J) : List (J × ℕ) → M.State → List E × M.State
  | [], s => ([],s)
  | (x,n)::xs, s =>
    if x = target then
      let tail := observe target xs (M.runSlice n s).1
      (history M note n s ++ tail.1, tail.2)
    else observe target xs s

theorem observe_exact (s : M.State) :
    observe M note i tr s = (history M note (paid i tr) s, (M.runSlice (paid i tr) s).1) := by
  induction tr generalizing s with
  | nil => rfl
  | cons event tr ih =>
    obtain ⟨x,n⟩ := event
    by_cases h : x = i
    · simp [observe,paid,h,ih,SharedPrefix.append,runSlice_add]
    · simp [observe,paid,h,ih]

/-- Every requested finite portion of a guarded worker's history is
visible by this bound, unless the worker leaves the runnable queue
earlier. A blocked or interrupted prefix need not be a completed run. -/
theorem by_deadline (allow : M.State → Bool) (s : M.State)
    (path : Visits i width before tr after)
    (start : i ∈ before) (cap : before.length ≤ width) (supply : positive i tr)
    {demand : ℕ} (slots : width * demand ≤ tr.length) :
    (observe (guarded M allow) note i tr s).1.take demand =
      ((history M Prod.mk demand s).takeWhile fun pair => allow pair.1).map
        (fun pair => note pair.1 pair.2) := by
  rw [observe_exact]
  exact (take_history (guarded M allow) note _ _ s (service path start cap supply slots)).trans
    (exact_history M allow note demand s)

theorem greedy_misses {x : J} (other : j ≠ x) (q : ℕ) (n : ℕ) (s : M.State) :
    observe M note j (List.replicate n (x,q)) s = ([],s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,observe,Ne.symm other,ih]

end Mettapedia.Machines.RotatingService
