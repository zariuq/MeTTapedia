module

public import Mettapedia.Machines.ContextualCBPV
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Multiset.Sort

/-!
# Active allowances and return to an enclosing scope

Suppose each charged event costs one unit in every scope that encloses it.
While the scopes stay put, their intersection is all an admission test can
observe. Returning from a scope exposes a different intersection. We count
the distinguishable states when the observer can return through any number
of callers and ask whether a finite amount of work fits.

An allowance can be absent, meaning unbounded. The clock counts charged
events, independently of how the computation is divided into physical slices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScopedAllowances

open ContextualCBPV.EpisodeAccounting

/-- Every active finite grant must cover the proposed work. The innermost
scope is first. -/
def Fits (xs : List (Option Nat)) (work : Nat) : Prop :=
  ∀ n, some n ∈ xs → work ≤ n

def allows (limit : Option Nat) (work : Nat) : Prop :=
  ∀ n, limit = some n → work ≤ n

@[simp] theorem allows_some (n k : Nat) : allows (some n) k ↔ k ≤ n := by
  simp [allows]

@[simp] theorem allows_none (k : Nat) : allows none k := by
  simp [allows]

theorem allows_grant (x y : Option Nat) (k : Nat) :
    allows (grant x y) k ↔ allows x k ∧ allows y k := by
  cases x <;> cases y <;> simp [grant, le_min_iff]

def active (xs : List (Option Nat)) : Option Nat := xs.foldr grant none

theorem fits_iff (xs : List (Option Nat)) (k : Nat) :
    Fits xs k ↔ allows (active xs) k := by
  induction xs with
  | nil => simp [Fits, active]
  | cons x xs ih =>
    change Fits (x :: xs) k ↔ allows (grant x (active xs)) k
    rw [allows_grant, ← ih]
    simp only [Fits, allows, List.mem_cons]
    constructor
    · exact fun h => ⟨fun n e => h n (.inl e.symm), fun n hn => h n (.inr hn)⟩
    · rintro ⟨h, t⟩ n (e | hn)
      · exact h n e.symm
      · exact t n hn

theorem allows_ext {a b : Option Nat} (h : ∀ k, allows a k ↔ allows b k) : a = b := by
  cases a <;> cases b
  · rfl
  · rename_i b
    have := (h (b + 1)).mp (allows_none _)
    simp at this
  · rename_i a
    have := (h (a + 1)).mpr (allows_none _)
    simp at this
  · rename_i a b
    simp only [allows_some] at h
    exact congrArg some (le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl))

/-- Equality of this one allowance is necessary and sufficient for all
observations that stay within the current scopes. -/
theorem active_eq_iff (xs ys : List (Option Nat)) :
    active xs = active ys ↔ ∀ k, Fits xs k ↔ Fits ys k := by
  simp only [fits_iff]
  exact ⟨fun e _ => e ▸ Iff.rfl, allows_ext⟩

/-- Charge the enclosing accounts together. -/
def spend (xs : List (Option Nat)) (k : Nat) : List (Option Nat) :=
  xs.map (Option.map (· - k))

theorem fits_spend {xs : List (Option Nat)} {k : Nat} (paid : Fits xs k) (n : Nat) :
    Fits (spend xs k) n ↔ Fits xs (k + n) := by
  constructor
  · intro h q hq
    have hn := h (q - k) (List.mem_map.mpr ⟨some q, hq, rfl⟩)
    have := paid q hq
    omega
  · intro h q hq
    obtain ⟨_ | v, hv, e⟩ := List.mem_map.mp hq
    · contradiction
    · simp only [Option.map_some, Option.some.injEq] at e
      have := h v hv
      omega

def deadline (now : Nat) (xs : List (Option Nat)) : Option Nat :=
  (active xs).map (now + ·)

theorem deadline_iff (now : Nat) (xs : List (Option Nat)) (work : Nat) :
    allows (deadline now xs) (now + work) ↔ Fits xs work := by
  rw [fits_iff, deadline]
  cases active xs <;> simp

/-- Each child can compute its deadline from just its request and its
parent's deadline. No walk of the caller stack is required. -/
theorem deadline_cons (now : Nat) (x : Option Nat) (xs : List (Option Nat)) :
    deadline now (x :: xs) = grant (x.map (now + ·)) (deadline now xs) := by
  change (grant x (active xs)).map _ = grant _ ((active xs).map _)
  cases x <;> cases active xs <;> simp [grant]

/-- Moving the clock once has exactly the same effect as charging every
enclosing scope. This holds for any slice length, including zero. -/
theorem deadline_spend (now : Nat) {xs : List (Option Nat)} {k : Nat} (paid : Fits xs k) :
    deadline (now + k) (spend xs k) = deadline now xs := by
  induction xs with
  | nil => simp [spend, deadline, active]
  | cons x xs ih =>
    have tail : Fits xs k := fun n hn => paid n (List.mem_cons_of_mem _ hn)
    change deadline (now + k) (x.map (· - k) :: spend xs k) = _
    rw [deadline_cons, deadline_cons now, ih tail]
    cases x with
    | none => rfl
    | some v =>
      have := paid v (by simp)
      simp only [Option.map_some]
      rw [show now + k + (v - k) = now + v by omega]

/-- Intersection visible after each possible return. -/
def profile : List (Option Nat) → List (Option Nat)
  | [] => []
  | x :: xs => active (x :: xs) :: profile xs

theorem profile_eq_iff (xs ys : List (Option Nat)) (depth : xs.length = ys.length) :
    profile xs = profile ys ↔ ∀ returns k, Fits (xs.drop returns) k ↔ Fits (ys.drop returns) k := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa using depth.symm
    simp [this]
  | cons x xs ih =>
    cases ys with
    | nil => simp at depth
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at depth
      rw [profile, profile, List.cons.injEq, active_eq_iff, ih ys depth]
      constructor
      · rintro ⟨now, later⟩ (_ | n)
        · exact now
        · exact later n
      · intro all
        exact ⟨all 0, fun n => all (n+1)⟩

theorem active_does_not_determine_return :
    active [some 2, some 5] = active [some 2, some 3] ∧
    Fits [some 5] 4 ∧ ¬ Fits [some 3] 4 := by
  simp [active, grant, Fits]

section Counting

variable {α : Type*} [LinearOrder α]

/-- In a finite alphabet of allowances, keep each effective limit where
it becomes visible. The same description works for an infinite alphabet. -/
def constrain (x : α) : List α → List α
  | [] => [x]
  | y :: ys => min x y :: y :: ys

def effective (xs : List α) : List α := xs.foldr constrain []

theorem effective_cons (x : α) (xs : List α) :
    effective (x :: xs) = constrain x (effective xs) := by
  simp [effective]

@[simp] theorem length_effective (xs : List α) : (effective xs).length = xs.length := by
  induction xs with
  | nil => simp [effective]
  | cons x xs ih =>
    rw [effective_cons, List.length_cons, ← ih]
    cases effective xs <;> simp [constrain]

theorem effective_sorted (xs : List α) : (effective xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [effective]
  | cons x xs ih =>
    rw [effective_cons]
    generalize effective xs = ys at *
    cases ys with
    | nil => simp [constrain]
    | cons y ys =>
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_right _ _).trans ((List.pairwise_cons.mp ih).1 z hz)

theorem effective_fixed (xs : List α) (sorted : xs.Pairwise (· ≤ ·)) :
    effective xs = xs := by
  induction xs with
  | nil => simp [effective]
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    rw [effective_cons, ih tail]
    cases xs with
    | nil => simp [constrain]
    | cons y ys => simp [constrain, min_eq_left (first y (by simp))]

variable (read : α → Option Nat)
  (meets : ∀ a b, grant (read a) (read b) = read (min a b))

private theorem head_profile (xs : List (Option Nat)) :
    (profile xs).head?.join = active xs := by
  cases xs <;> simp [profile, active]

include meets in
theorem effective_profile (xs : List α) :
    profile (xs.map read) = (effective xs).map read := by
  induction xs with
  | nil => simp [profile, effective]
  | cons x xs ih =>
    rw [List.map_cons, profile, effective_cons]
    change grant (read x) (active (xs.map read)) :: _ = _
    rw [← head_profile, ih]
    cases effective xs with
    | nil => cases h : read x <;> simp [constrain, grant, h]
    | cons y ys => simp [constrain, meets]

/-- The observer knows the nesting depth. Its code is a multiset because
the effective limits are nondecreasing on return. Order of the original
requests remains significant. -/
def encode (d : Nat) (xs : List α) (hd : xs.length = d) : Sym α d :=
  ⟨↑(effective xs), by simp [hd]⟩

variable (faithful : Function.Injective read)

include meets faithful in
theorem encode_eq_iff {d : Nat} {xs ys : List α} (hx : xs.length = d) (hy : ys.length = d) :
    encode d xs hx = encode d ys hy ↔
      ∀ returns k, Fits ((xs.map read).drop returns) k ↔ Fits ((ys.map read).drop returns) k := by
  rw [← profile_eq_iff _ _ (by simp [hx, hy]),
      effective_profile read meets, effective_profile read meets]
  constructor
  · intro h
    have same : (↑(effective xs) : Multiset α) = ↑(effective ys) :=
      congrArg Sym.toMultiset h
    have perm := Multiset.coe_eq_coe.mp same
    exact congrArg (List.map read) (perm.eq_of_pairwise' (effective_sorted _) (effective_sorted _))
  · intro h
    apply Sym.ext
    exact congrArg (fun l : List α => (l : Multiset α)) (List.map_injective_iff.mpr faithful h)

def requests {d : Nat} (s : Sym α d) : List α :=
  (s : Multiset α).sort (· ≤ ·)

@[simp] theorem length_requests {d : Nat} (s : Sym α d) : (requests s).length = d := by
  rw [requests, Multiset.length_sort]
  exact s.property

theorem encode_requests {d : Nat} (s : Sym α d) :
    encode d (requests s) (length_requests s) = s := by
  apply Sym.ext
  change (↑(effective (requests s)) : Multiset α) = ↑s
  rw [requests, effective_fixed _ (Multiset.pairwise_sort _ _)]
  exact Multiset.sort_eq _ _

variable [Fintype α] {State : Type*} [Fintype State]

include meets faithful in
/-- Any representation supporting these probes must distinguish every
nondecreasing profile. The bound is attained by the encoding above. -/
theorem states_needed (d : Nat) (save : List α → State)
    (sound : ∀ xs ys, xs.length = d → ys.length = d → save xs = save ys →
      ∀ returns k, Fits ((xs.map read).drop returns) k ↔ Fits ((ys.map read).drop returns) k) :
    (Fintype.card α + d - 1).choose d ≤ Fintype.card State := by
  classical
  have inj : Function.Injective (fun s : Sym α d => save (requests s)) := by
    intro a b same
    have eq := (encode_eq_iff read meets faithful (length_requests a) (length_requests b)).mpr
      (sound _ _ (length_requests a) (length_requests b) same)
    simpa only [encode_requests] using eq
  simpa only [Sym.card_sym_eq_choose] using Fintype.card_le_of_injective _ inj

end Counting

/-- The finite values from zero to b, together with the unbounded request. -/
def request {b : Nat} (i : Fin (b + 2)) : Option Nat :=
  if i.val ≤ b then some i.val else none

theorem request_injective {b : Nat} : Function.Injective (request (b := b)) := by
  intro x y same
  apply Fin.ext
  unfold request at same
  split at same <;> split at same <;> simp at same <;> omega

theorem request_meet {b : Nat} (x y : Fin (b + 2)) :
    grant (request x) (request y) = request (min x y) := by
  unfold request
  rw [show (min x y).val = min x.val y.val by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (show x.val ≤ y.val from h)]
    · rw [min_eq_right h, min_eq_right (show y.val ≤ x.val from h)]]
  split <;> split <;> split <;> simp [grant] <;> omega

/-- A fixed-length binary record for these observations cannot use fewer
bits than the logarithm of the number of profiles. No entropy distribution
on the calls is assumed. -/
theorem bit_capacity {b d bits : Nat} (save : List (Fin (b + 2)) → (Fin bits → Bool))
    (sound : ∀ xs ys, xs.length = d → ys.length = d → save xs = save ys →
      ∀ returns k, Fits ((xs.map request).drop returns) k ↔
        Fits ((ys.map request).drop returns) k) :
    (b + 1 + d).choose d ≤ 2 ^ bits := by
  have size := states_needed request request_meet request_injective d save sound
  simpa [Fintype.card_fun, show b + 2 + d - 1 = b + 1 + d by omega] using size

/-- Two different requests can never be distinguished here, even by
returning and trying again in the caller. -/
theorem redundant_inner_request :
    ∀ returns k, Fits ([some 9, some 3].drop returns) k ↔
      Fits ([none, some 3].drop returns) k := by
  apply (profile_eq_iff _ _ (by decide)).mp
  decide

end Mettapedia.Machines.ScopedAllowances
