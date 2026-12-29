module

public import Mettapedia.OSLF.Syntax.SortedConstructorRepresentatives
public import Mathlib.Data.Fintype.Sigma

/-!
# Saturation by one enabled constructor at a time

A step selects any enabled tuple of retained terms, inserts the resulting
new tree in its actual bucket, and never replaces an existing tree. A run
may idle only once the table is closed. Every schedule terminates within
k times the number of sorted observation states. The terms inserted
after n steps have height at most n.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.SortedConstructors.Sampling

universe u v w

variable {S : Signature.{u,v}} {A : Algebra.{u,v,w} S} {k j : ℕ}

variable {T : Table A} {s : S.Srt} {p q : Term S s}

abbrev Proposal (S : Signature.{u,v}) := Σ c : S.Constructor, Children S c

def node (z : Proposal S) : Term S (S.output z.1) := .node z.1 z.2

def Enabled (T : Table A) (k : ℕ) (z : Proposal S) : Prop :=
  (∀ r, Kept T (z.2 r)) ∧ ¬ Kept T (node z) ∧ (T (key A (node z))).card < k

theorem closed_iff_no_enabled : Closed T k ↔ ∀ z, ¬ Enabled T k z := by
  constructor
  · rintro closed ⟨c,a⟩ ⟨kept,missing,room⟩
    exact (Nat.not_le.mpr room) ((closed c a kept).resolve_left missing)
  · intro no c a kept
    by_cases included : Kept T (.node c a)
    · exact .inl included
    · exact .inr (le_of_not_gt fun h => no ⟨c,a⟩ ⟨kept,included,h⟩)

noncomputable def add (T : Table A) {s : S.Srt} (t : Term S s) : Table A := by
  classical
  exact Function.update T (key A t) (insert t (T (key A t)))

theorem add_at (T : Table A) (t : Term S s) :
    add T t (key A t) = by classical exact insert t (T (key A t)) := by
  classical
  exact Function.update_self _ _ _

theorem add_other {i : Key A} (h : i ≠ key A p) : add T p i = T i := by
  classical
  exact Function.update_of_ne h _ _

theorem Valid.add (valid : Valid T) (t : Term S s) : Valid (Sampling.add T t) := by
  classical
  intro i x h
  by_cases e : i = key A t
  · subst i
    rw [add_at] at h
    rcases Finset.mem_insert.mp h with same|m
    · exact congrArg A.evaluate same
    · exact valid _ _ m
  · rw [add_other e] at h
    exact valid _ _ h

theorem Bounded.add (bounded : Bounded T k) (t : Term S s)
    (room : (T (key A t)).card < k) : Bounded (Sampling.add T t) k := by
  classical
  intro i
  by_cases e : i = key A t
  · subst i
    rw [add_at]
    exact (Finset.card_insert_le _ _).trans room
  · rw [add_other e]
    exact bounded _

/-- Height counts nodes on the longest branch, starting at one for a leaf. -/
def Shallow : (n : ℕ) → {s : S.Srt} → Term S s → Prop
  | 0,_,_ => False
  | n+1,_,.node _ a => ∀ j, Shallow n (a j)

theorem Shallow.succ {n : ℕ} (h : Shallow n p) : Shallow (n+1) p := by
  induction n generalizing s p with
  | zero => cases h
  | succ n ih =>
    cases p with
    | node c a => exact fun j => ih (h j)

def Height (T : Table A) (n : ℕ) : Prop := ∀ i, ∀ t ∈ T i, Shallow n t

theorem Height.add {n : ℕ} (before : Height T n) {z : Proposal S}
    (h : Enabled T k z) : Height (Sampling.add T (node z)) (n+1) := by
  classical
  intro i x m
  by_cases e : i = key A (node z)
  · subst i
    rw [add_at] at m
    rcases Finset.mem_insert.mp m with rfl|old
    · exact fun j => before _ _ (h.1 j)
    · exact (before _ _ old).succ
  · rw [add_other e] at m
    exact (before _ _ m).succ

inductive Run (A : Algebra.{u,v,w} S) (k : ℕ) : ℕ → Table A → Prop where
  | start : Run A k 0 (fun _ => ∅)
  | insert {n : ℕ} {T : Table A} {z : Proposal S}
      (previous : Run A k n T) (h : Enabled T k z) : Run A k (n+1) (add T (node z))
  | idle {n : ℕ} {T : Table A} (previous : Run A k n T)
      (closed : Closed T k) : Run A k (n+1) T

variable {n : ℕ}

theorem Run.invariant (run : Run A k n T) : Valid T ∧ Bounded T k ∧ Height T n := by
  induction run with
  | start => simp [Valid,Bounded,Height]
  | insert _ h ih => exact ⟨ih.1.add _,ih.2.1.add _ h.2.2,ih.2.2.add h⟩
  | idle _ _ ih => exact ⟨ih.1,ih.2.1,fun i t m => (ih.2.2 i t m).succ⟩

section Size

variable [Fintype (Key A)]

def mass (T : Table A) : ℕ := ∑ i, (T i).card

def capacity (A : Algebra.{u,v,w} S) [Fintype (Key A)] (k : ℕ) :=
  Fintype.card (Key A) * k

theorem Bounded.mass_le (bounded : Bounded T k) : mass T ≤ capacity A k := by
  calc
    mass T ≤ ∑ _ : Key A, k := Finset.sum_le_sum (fun i _ => bounded i)
    _ = capacity A k := by simp [capacity]

theorem mass_grows {z : Proposal S} (e : Enabled T k z) : mass T < mass (add T (node z)) := by
  classical
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : i = key A (node z)
    · subst i
      rw [add_at]
      exact Finset.card_le_card (Finset.subset_insert _ _)
    · rw [add_other h]
  · refine ⟨key A (node z),Finset.mem_univ _,?_⟩
    rw [add_at,Finset.card_insert_of_notMem e.2.1]
    exact Nat.lt_succ_self _

theorem Run.mass_or_closed (run : Run A k n T) : n ≤ mass T ∨ Closed T k := by
  induction run with
  | start => exact .inl (Nat.zero_le _)
  | idle _ closed => exact .inr closed
  | @insert _ _ z _ h ih =>
    have bound := ih.resolve_right fun closed => closed_iff_no_enabled.mp closed z h
    exact .inl (Nat.succ_le_of_lt (lt_of_le_of_lt bound (mass_grows h)))

theorem Run.closed (run : Run A k n T) (steps : capacity A k ≤ n) : Closed T k := by
  rcases run.mass_or_closed with enough|done
  · apply closed_iff_no_enabled.mpr
    intro z h
    have le := (run.invariant.2.1.add _ h.2.2).mass_le
    exact (mass_grows h).not_ge (le.trans (steps.trans enough))
  · exact done

end Size

end Mettapedia.OSLF.SortedConstructors.Sampling

