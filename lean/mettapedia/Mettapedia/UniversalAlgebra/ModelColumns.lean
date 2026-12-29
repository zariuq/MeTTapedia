module

public import Mettapedia.UniversalAlgebra.BoundedTerm
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Simultaneous evaluation in a finite presentation

Rows enumerate assignments of positions, not necessarily distinct values.
Operations use coordinates, variables are projected columns, and the same
two columns may be compared either pointwise or by a first disagreement.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.Columns

universe u v w

variable {S : Signature.{u}} {A : Type v} {I : Type w} {n k : ℕ}

/-- Enumerate tuples with the first argument most significant. -/
def address (n k : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) :=
  (Equiv.arrowCongr (Fin.revPerm : Equiv.Perm (Fin k)) (Equiv.refl _)).trans
    finFunctionFinEquiv

theorem digit (i : Fin (n ^ k)) (j : Fin k) :
    ((address n k).symm i j).val = (i.val / n ^ (Fin.rev j).val) % n := by
  rfl

/-- The first coordinate occupies a whole block of suffixes. -/
theorem head_block (x : Fin (k+1) → Fin n) :
    (address n (k+1) x).val =
      (x 0).val * n^k + (address n k (fun i => x i.succ)).val := by
  change (finFunctionFinEquiv (fun j => x (Fin.rev j))).val =
    _ + (finFunctionFinEquiv (fun j : Fin k => x (Fin.rev j).succ)).val
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_castSucc, Fin.rev_castSucc,
    Fin.val_castSucc, Fin.rev_last, Fin.val_last]
  exact Nat.add_comm _ _

theorem tail_digit (x : Fin (k+1) → Fin n) :
    (address n (k+1) x).val =
      (address n k (fun i => x i.castSucc)).val * n + (x (Fin.last k)).val := by
  change (finFunctionFinEquiv (fun j => x (Fin.rev j))).val =
    (finFunctionFinEquiv (fun j : Fin k => x (Fin.rev j).castSucc)).val * n + _
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.rev_succ, Fin.val_succ,
    Fin.rev_zero, Fin.val_zero, pow_zero, mul_one, pow_succ, ← mul_assoc, ← Finset.sum_mul]
  exact Nat.add_comm _ _

/-- Positions may repeat a value. A section chooses one representative
for operations and equality. No default element is needed. -/
structure Numbering (n : ℕ) (A : Type v) where
  value : Fin n → A
  code : A → Fin n
  retrieve : Function.LeftInverse value code

variable (e : Numbering n A) (M : Model S A)

/-- A curried family of one-dimensional arrays. Indices address the
input tuple. The stored entries are representative output positions. -/
def table (op : S.Operation) (i : Fin (n ^ S.arity op)) : Fin n :=
  e.code (M.interpret op (e.value ∘ ((address n _).symm i)))

/-- The algebra of columns for any family of inputs. -/
def power (I : Type w) : Model S (I → Fin n) where
  interpret op args i := table e M op (address n _ (fun j => args j i))

theorem gather (op : S.Operation) (args : Fin (S.arity op) → I → A) (i : I) :
    (power e M I).interpret op (fun j => e.code ∘ args j) i =
      e.code (M.interpret op (fun j => args j i)) := by
  simp [power, table, Function.comp_def, e.retrieve _]

/-- At every position, evaluating an arbitrary bounded term in the
column algebra produces the representative of its ordinary value. -/
theorem pointwise (rows : I → Fin k → A) (t : Term S) (ht : t.VariablesBelow k) (i : I) :
    t.evaluateBelow (power e M I) (fun j r => e.code (rows r j)) ht i =
      e.code (t.evaluateBelow M (rows i) ht) := by
  induction t generalizing i with
  | var => rfl
  | op op args ih =>
    rw [Term.evaluateBelow, Term.evaluateBelow]
    let vals := fun j r => (args j).evaluateBelow M (rows r) (ht j)
    refine Eq.trans ?_ (gather e M op vals i)
    apply congrArg (fun as => (power e M I).interpret op as i)
    funext j
    funext r
    exact ih j (ht j) r

/-- A tuple of positions is an assignment over the original carrier.
Two different rows can be the same assignment. -/
def row (i : Fin (n ^ k)) : Fin k → A := e.value ∘ (address n k).symm i

theorem covers : Function.Surjective (row (k := k) e) := by
  intro v
  refine ⟨address n k (e.code ∘ v), ?_⟩
  funext j
  simp [row, e.retrieve _]

def compute (t : Term S) (ht : t.VariablesBelow k) : Fin (n ^ k) → Fin n :=
  t.evaluateBelow (power e M _) (fun j i => e.code (row e i j)) ht

variable {l r : Term S} (hl : l.VariablesBelow k) (hr : r.VariablesBelow k)

theorem at_row (i : Fin (n ^ k)) :
    compute e M l hl i = compute e M r hr i ↔
      l.evaluateBelow M (row e i) hl = r.evaluateBelow M (row e i) hr := by
  rw [compute, compute, pointwise e M (row e), pointwise e M (row e),
    e.retrieve.injective.eq_iff]

/-- Equality of columns is equivalent to the law over the entire carrier,
including a possibly empty assignment space. -/
theorem law_iff :
    compute e M l hl = compute e M r hr ↔
      ∀ v, l.evaluateBelow M v hl = r.evaluateBelow M v hr := by
  rw [funext_iff]
  constructor
  · intro h v
    obtain ⟨i, rfl⟩ := covers e v
    exact (at_row e M hl hr i).mp (h i)
  · exact fun h i => (at_row e M hl hr i).mpr (h _)

theorem first_iff (i : Fin (n ^ k)) :
    (compute e M l hl i ≠ compute e M r hr i ∧
      ∀ j < i, compute e M l hl j = compute e M r hr j) ↔
    (l.evaluateBelow M (row e i) hl ≠ r.evaluateBelow M (row e i) hr ∧
      ∀ j < i, l.evaluateBelow M (row e j) hl = r.evaluateBelow M (row e j) hr) := by
  simp only [ne_eq, at_row]

theorem earlier (x y : Fin k → Fin n) (i : Fin k) (lt : x i < y i)
    (prior : ∀ j < i, x j = y j) : address n k x < address n k y := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [Fin.lt_def, head_block, head_block]
    cases i using Fin.cases with
    | zero =>
      have bound := (address n k (fun j => x j.succ)).isLt
      have step := Nat.mul_le_mul_right (n^k) (show (x 0).val + 1 ≤ (y 0).val from lt)
      rw [Nat.add_mul, one_mul] at step
      omega
    | succ i =>
      have h := ih (fun j => x j.succ) (fun j => y j.succ) i lt
        (fun j hj => prior _ (Fin.succ_lt_succ_iff.mpr hj))
      rw [prior 0 (Fin.succ_pos i)]
      exact Nat.add_lt_add_left h _

theorem earlier_iff (x y : Fin k → Fin n) :
    address n k x < address n k y ↔
      ∃ i, x i < y i ∧ ∀ j < i, x j = y j := by
  constructor
  · intro lt
    let bad := Finset.univ.filter fun i => x i ≠ y i
    have nonempty : bad.Nonempty := by
      by_contra empty
      have eq : x = y := by
        funext i
        by_contra h
        exact empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      exact lt.ne (congrArg _ eq)
    let i := bad.min' nonempty
    have prior (j : Fin k) (hj : j < i) : x j = y j := by
      by_contra h
      exact hj.not_ge (bad.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have diff : x i ≠ y i := (Finset.mem_filter.mp (bad.min'_mem nonempty)).2
    exact ⟨i, diff.lt_or_gt.resolve_right
      (fun h => lt.not_ge (earlier y x i h (fun j hj => (prior j hj).symm)).le), prior⟩
  · rintro ⟨i, h, p⟩
    exact earlier x y i h p

variable {m : ℕ} (keep : Fin m ↪o Fin k) [NeZero n]

/-- Fill unused variables with the first digit. -/
noncomputable def fill (x : Fin m → Fin n) (i : Fin k) : Fin n :=
  if h : ∃ j, keep j = i then x h.choose else 0

@[simp] theorem fill_at (x : Fin m → Fin n) (j : Fin m) :
    fill keep x (keep j) = x j := by
  unfold fill
  split
  · rename_i h
    exact congrArg x (keep.injective h.choose_spec)
  · exact False.elim (by rename_i h; exact h ⟨j,rfl⟩)

theorem fill_order (x y : Fin m → Fin n) (lt : address n m x < address n m y) :
    address n k (fill keep x) < address n k (fill keep y) := by
  obtain ⟨i, less, prior⟩ := (earlier_iff x y).mp lt
  apply earlier _ _ (keep i) (by simpa using less)
  intro j hj
  unfold fill
  split
  · rename_i h
    exact prior h.choose (keep.lt_iff_lt.mp (by rwa [h.choose_spec]))
  · rfl

/-- Among all extensions of a projected assignment, this is the first.
Projection itself need not preserve order. -/
theorem fill_le (y : Fin k → Fin n) :
    address n k (fill keep (y ∘ keep)) ≤ address n k y := by
  by_contra! h
  obtain ⟨i, lt, _⟩ := (earlier_iff _ _).mp h
  unfold fill at lt
  split at lt
  · rename_i h
    simp [h.choose_spec] at lt
  · exact (Fin.not_lt_zero _) lt

/-- The retained positions include every variable occurrence in the term.
Additional positions are harmless. -/
def Reads (t : Term S) : Prop :=
  match t with
  | .var i => ∃ j, (keep j).val = i
  | .op _ args => ∀ j, Reads (args j)

omit [NeZero n] in
theorem agree (t : Term S) (ht : t.VariablesBelow k) (ok : Reads keep t)
    {x y : Fin k → A} (h : ∀ i, x (keep i) = y (keep i)) :
    t.evaluateBelow M x ht = t.evaluateBelow M y ht := by
  induction t with
  | var i =>
    obtain ⟨j, rfl⟩ := ok
    exact h j
  | op op args ih =>
    rw [Term.evaluateBelow, Term.evaluateBelow]
    exact congrArg (M.interpret op) (funext fun j => ih j (ht j) (ok j))

/-- A counterexample at the least tuple address. -/
def First {a : ℕ} (fails : (Fin a → Fin n) → Prop) (x : Fin a → Fin n) : Prop :=
  fails x ∧ ∀ y, fails y → address n a x ≤ address n a y

theorem least_extension (fails : (Fin k → Fin n) → Prop)
    (fixed : ∀ y, fails (fill keep (y ∘ keep)) ↔ fails y) (x : Fin m → Fin n) :
    First (fails ∘ fill keep) x ↔ First fails (fill keep x) := by
  constructor
  · rintro ⟨hit, first⟩
    refine ⟨hit, fun y hy => ?_⟩
    apply le_trans _ (fill_le keep y)
    rcases (first (y ∘ keep) ((fixed y).mpr hy)).eq_or_lt with same | lt
    · exact le_of_eq (congrArg (fun z => address n k (fill keep z))
        ((address n m).injective same))
    · exact (fill_order keep _ _ lt).le
  · rintro ⟨hit, first⟩
    exact ⟨hit, fun y hy => le_of_not_gt fun lt =>
      (first (fill keep y) hy).not_gt (fill_order keep _ _ lt)⟩

def failsAt (x : Fin k → Fin n) : Prop :=
  l.evaluateBelow M (e.value ∘ x) hl ≠ r.evaluateBelow M (e.value ∘ x) hr

theorem restrict_iff (left : Reads keep l) (right : Reads keep r) (y : Fin k → Fin n) :
    failsAt e M hl hr (fill keep (y ∘ keep)) ↔ failsAt e M hl hr y := by
  have same (i : Fin m) :
      (e.value ∘ fill keep (y ∘ keep)) (keep i) = (e.value ∘ y) (keep i) := by simp
  rw [failsAt, failsAt, agree M keep l hl left same, agree M keep r hr right same]

theorem first_restricted (left : Reads keep l) (right : Reads keep r) (x : Fin m → Fin n) :
    First (failsAt e M hl hr ∘ fill keep) x ↔ First (failsAt e M hl hr) (fill keep x) :=
  least_extension keep _ (restrict_iff e M hl hr keep left right) x

/-- The reduced matrix suffices even for duplicate presentations. -/
theorem reduced_iff (left : Reads keep l) (right : Reads keep r) :
    (∀ x : Fin m → Fin n, ¬ failsAt e M hl hr (fill keep x)) ↔
      ∀ v, l.evaluateBelow M v hl = r.evaluateBelow M v hr := by
  constructor
  · intro h v
    let y := e.code ∘ v
    have same : e.value ∘ y = v := funext (fun _ => e.retrieve _)
    have ok := mt (restrict_iff e M hl hr keep left right y).mpr (h (y ∘ keep))
    simpa [failsAt, same] using ok
  · exact fun h x f => f (h _)

omit [NeZero n] in
theorem duplicate_positions (i j : Fin n) (different : i ≠ j) (same : e.value i = e.value j) :
    e.code (e.value i) = e.code (e.value j) ∧
    (e.code (e.value i) ≠ i ∨ e.code (e.value j) ≠ j) := by
  have eq := congrArg e.code same
  refine ⟨eq, ?_⟩
  by_cases h : e.code (e.value i) = i
  · exact .inr fun u => different (h.symm.trans (eq.trans u))
  · exact .inl h

end Mettapedia.UniversalAlgebra.Columns
