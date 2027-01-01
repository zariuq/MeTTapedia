module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.List.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Indexing a recursive predicate by its finite set of exceptional inputs

Each row emits finitely many keys. Hitting a key ends the scan.
The state passed to the next row is independent of the query. A window
may encode all emitted keys if and only if membership in that window
recovers the predicate on every query. Candidates stay in a list.
-/

@[expose] public section

namespace Mettapedia.Algorithms.FiniteScan

set_option autoImplicit false

def bit (i : Int) : Nat := 1 <<< i.toNat

theorem clear_iff (m : Nat) (i : Int) :
    m &&& bit i = 0 ↔ ¬m.testBit i.toNat = true := by
  rw [Nat.eq_iff_testBit_eq]
  simp only [bit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_and, Nat.testBit_two_pow,
    Nat.zero_testBit]
  constructor
  · intro h
    simpa using h i.toNat
  · intro h j
    by_cases hj : i.toNat = j
    · subst j
      simp [h]
    · simp [hj]

/-- Every member must have a distinct, representable position. -/
def Stores (m : Nat) (offset : Int) (s : Finset Int) : Prop :=
  ∀ i : Int, i ∈ s ↔ 0 ≤ i + offset ∧ m.testBit (i + offset).toNat = true

theorem Stores.add {m : Nat} {d x : Int} {s : Finset Int}
    (h : Stores m d s) (hx : 0 ≤ x + d) :
    Stores (m ||| bit (x + d)) d (Insert.insert x s) := by
  intro i
  simp only [Finset.mem_insert, h i, bit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hi : 0 ≤ i + d
  · have eq : (x + d).toNat = (i + d).toNat ↔ i = x := by omega
    simp [hi, eq, or_comm]
  · have ne : i ≠ x := by omega
    simp [hi, ne]

/-- A new least key moves all the previous positions by the same amount.
No key may be dropped in this change of origin. -/
theorem Stores.shift {m : Nat} {d : Int} {s : Finset Int}
    (h : Stores m d s) (n : Nat) : Stores (m <<< n) (d + n) s := by
  intro i
  rw [h, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have pos : (i + (d + ↑n)).toNat - n = (i + d).toNat := by omega
  rw [pos]
  constructor
  · rintro ⟨hl, hm⟩
    exact ⟨by omega, by omega, hm⟩
  · rintro ⟨hl, hn, hm⟩
    exact ⟨by omega, hm⟩

variable {α σ : Type*} (emit : α → σ → Finset Int) (next : α → σ → σ)

/-- On a miss, the tail sees the updated state. -/
def hits (q : Int) : List α → σ → Bool
  | [], _ => false
  | x :: xs, s => if q ∈ emit x s then true else hits q xs (next x s)

/-- The set is computed without a query. -/
def keys : List α → σ → Finset Int
  | [], _ => ∅
  | x :: xs, s => emit x s ∪ keys xs (next x s)

theorem hits_iff (q : Int) (xs : List α) (s : σ) :
    hits emit next q xs s = true ↔ q ∈ keys emit next xs s := by
  induction xs generalizing s with
  | nil => simp [hits, keys]
  | cons x xs ih =>
    by_cases h : q ∈ emit x s <;> simp [hits, keys, h, ih]

/-- Every stored key must fit. Queries may be anywhere on the integer line. -/
def Fits (lo : Int) (width : Nat) (ks : Finset Int) : Prop :=
  ∀ k ∈ ks, lo ≤ k ∧ k < lo + width

def member (lo : Int) (width mask : Nat) (q : Int) : Bool :=
  decide (lo ≤ q ∧ q < lo + width) && mask.testBit (q - lo).toNat

theorem encodable (ks : Finset Int) (lo : Int) (width : Nat) :
    Fits lo width ks ↔ ∃ mask < 2 ^ width, ∀ q, member lo width mask q = true ↔ q ∈ ks := by
  constructor
  · intro fit
    have builds (xs : Finset Int) (sub : xs ⊆ ks) : ∃ m, Stores m (-lo) xs := by
      induction xs using Finset.induction_on with
      | empty => exact ⟨0, by simp [Stores]⟩
      | @insert x xs _ ih =>
        obtain ⟨m, hm⟩ := ih (fun _ hx => sub (Finset.mem_insert_of_mem hx))
        have := (fit x (sub (Finset.mem_insert_self x xs))).1
        exact ⟨_, hm.add (x := x) (by omega)⟩
    obtain ⟨m, hm⟩ := builds ks (fun _ h => h)
    refine ⟨m % (2 ^ width), Nat.mod_lt _ (Nat.pow_pos (by decide)), fun q => ?_⟩
    simp only [member, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
      sub_eq_add_neg]
    constructor
    · exact fun ⟨⟨hl, _⟩, _, hb⟩ => (hm q).mpr ⟨by omega, hb⟩
    · intro h
      have range := fit q h
      exact ⟨range, by omega, ((hm q).mp h).2⟩
  · rintro ⟨mask, _, exactKeys⟩ q h
    simpa [member] using (Bool.and_eq_true _ _).mp ((exactKeys q).mpr h) |>.1

/-- A single index serves every candidate list in the same order, including
repeated occurrences, for either a positive or a negative guard. -/
theorem index_iff (xs : List α) (s : σ) (lo : Int) (width : Nat) :
    Fits lo width (keys emit next xs s) ↔
      ∃ mask < 2 ^ width, ∀ (cs : List Int) (keep : Bool),
        cs.filter (fun q => hits emit next q xs s == keep) =
          cs.filter (fun q => member lo width mask q == keep) := by
  rw [encodable]
  constructor
  · rintro ⟨m, bound, hm⟩
    refine ⟨m, bound, fun cs keep => List.filter_congr fun q _ => ?_⟩
    have eq := Bool.eq_iff_iff.mpr ((hits_iff emit next q xs s).trans (hm q).symm)
    rw [eq]
  · rintro ⟨m, bound, hm⟩
    refine ⟨m, bound, fun q => ?_⟩
    rw [← hits_iff emit next]
    have eq := hm [q] true
    cases h : hits emit next q xs s <;> cases k : member lo width m q <;>
      simp [h, k] at eq ⊢

/-- Two keys a full window apart rule out every possible origin. -/
theorem too_far {width : Nat} {ks : Finset Int} {a b : Int}
    (ha : a ∈ ks) (hb : b ∈ ks) (apart : a + width ≤ b) (lo : Int) :
    ¬ Fits lo width ks := by
  intro fit
  have := (fit a ha).1
  have := (fit b hb).2
  omega

end Mettapedia.Algorithms.FiniteScan
