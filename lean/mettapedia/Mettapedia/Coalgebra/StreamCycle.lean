module

public import Mettapedia.Coalgebra.StreamGSLT
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Order

/-!
# Comparing two streams by a repeated pair of states

A comparison at depth n observes n heads and has visited n+1 state
pairs. A repeated pair closes the equality argument, even over infinite
carriers. Equal observed labels alone do not. Finite carriers give a
uniform upper bound on the number of observations required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.StreamCycle

open StreamFinality StreamGSLT
universe u v w

variable {L : Type u} (p : Coalgebra.{u,v} L) (q : Coalgebra.{u,w} L)
    (x : p.Carrier) (y : q.Carrier)

def pairAt (i : ℕ) := (advance p i x, advance q i y)

def Matches (n : ℕ) :=
  ∀ i : Fin n, unfold p x i.val = unfold q y i.val

def Repeats (n : ℕ) :=
  ∃ i j : Fin (n+1), i < j ∧ pairAt p q x y i.val = pairAt p q x y j.val

theorem after (i k : ℕ) : unfold p (advance p i x) k = unfold p x (i + k) := by
  induction i generalizing x with
  | zero => simp [advance]
  | succ i ih =>
    rw [advance, ih, Nat.succ_add, unfold_succ]

theorem cycle {n : ℕ} (same : Matches p q x y n) (seen : Repeats p q x y n) :
    unfold p x = unfold q y := by
  obtain ⟨i, j, earlier, pair⟩ := seen
  have move := Prod.mk.inj pair
  have lt : i.val < j.val := earlier
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k < n
    · exact same ⟨k,small⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le
      (show j.val ≤ k by omega)
    rw [← after p x, ← after q y, ← move.1, ← move.2, after, after]
    exact ih _ (by omega)

theorem finite [Fintype p.Carrier] [Fintype q.Carrier] {n : ℕ}
    (enough : Fintype.card p.Carrier * Fintype.card q.Carrier ≤ n) :
    Repeats p q x y n := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n+1) => pairAt p q x y k.val)
    (by simpa only [Fintype.card_fin,Fintype.card_prod] using Nat.lt_succ_of_le enough)
  rcases lt_or_gt_of_ne ne with a|b
  · exact ⟨i,j,a,eq⟩
  · exact ⟨j,i,b,eq.symm⟩

theorem finite_exact [Fintype p.Carrier] [Fintype q.Carrier] {n : ℕ}
    (enough : Fintype.card p.Carrier * Fintype.card q.Carrier ≤ n) :
    Matches p q x y n ↔ unfold p x = unfold q y :=
  ⟨fun h => cycle p q x y h (finite p q x y enough), fun h i => congrFun h i.val⟩

inductive Verdict where
  | equal | different | pending
  deriving DecidableEq, Repr

section Check

variable [DecidableEq L] [DecidableEq p.Carrier] [DecidableEq q.Carrier]

def check (n : ℕ) : Verdict :=
  if ∀ i : Fin n, unfold p x i.val = unfold q y i.val then
    if ∃ i j : Fin (n+1), i < j ∧ pairAt p q x y i.val = pairAt p q x y j.val
    then .equal else .pending
  else .different

theorem equal_iff (n : ℕ) :
    check p q x y n = .equal ↔ unfold p x = unfold q y ∧ Repeats p q x y n := by
  constructor
  · intro test
    unfold check at test
    split at test
    · rename_i h
      split at test
      · rename_i seen
        exact ⟨cycle p q x y h seen,seen⟩
      · contradiction
    · contradiction
  · rintro ⟨h,seen⟩
    unfold Repeats at seen
    rw [check, ite_eq_left (fun i : Fin n => congrFun h i.val), ite_eq_left seen]

theorem different_iff (n : ℕ) :
    check p q x y n = .different ↔ ∃ k < n, unfold p x k ≠ unfold q y k := by
  unfold check
  split
  · rename_i h
    have no : ¬∃ k < n, unfold p x k ≠ unfold q y k := by
      rintro ⟨k,hk,hne⟩
      exact hne (h ⟨k,hk⟩)
    split <;> simp only [no, reduceCtorEq]
  · rename_i h
    simp only [Fin.forall_iff] at h
    push Not at h
    exact iff_of_true rfl h

theorem pending_iff (n : ℕ) :
    check p q x y n = .pending ↔ Matches p q x y n ∧ ¬ Repeats p q x y n := by
  unfold check Matches Repeats
  split <;> simp_all

end Check

abbrev clock : Coalgebra.{0,0} ℕ := ⟨ℕ, id, Nat.succ⟩

theorem clock_advance (n s : ℕ) : advance clock n s = s + n := by
  induction n generalizing s with
  | zero => rfl
  | succ i ih =>
    change advance clock i (s + 1) = _
    rw [ih]
    change s + 1 + i = s + (i + 1)
    omega

/-- This particular cycle procedure will never close even the comparison
of two copies of the counter. This is not a failure of stream equality. -/
theorem always_pending (n : ℕ) : check clock clock 0 0 n = .pending := by
  refine (pending_iff clock clock 0 0 n).mpr ⟨fun _ => rfl, ?_⟩
  rintro ⟨i,j,lt,hit⟩
  simp [pairAt, clock_advance] at hit
  exact (ne_of_lt lt) (Fin.ext hit)

abbrev still : Coalgebra.{0,0} Bool := ⟨Unit, fun _ => true, id⟩
abbrev alternating : Coalgebra.{0,0} Bool := ⟨Bool, fun _ => true, Bool.not⟩
abbrev changed : Coalgebra.{0,0} Bool := ⟨Bool, id, fun _ => false⟩

theorem two_comparisons :
    check still alternating () true 1 = .pending ∧
    check still alternating () true 2 = .equal ∧
    check still changed () true 1 = .pending ∧
    check still changed () true 2 = .different := by decide

end Mettapedia.Coalgebra.StreamCycle
