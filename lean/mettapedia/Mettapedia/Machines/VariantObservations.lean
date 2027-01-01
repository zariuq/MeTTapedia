module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Setoid.Basic

/-!
# The exact information in an open call

Fix the ordered constructor and literal stream of a call. At each open
position the callee can ask about identity with another position, never
the absolute name. A call key must then distinguish all partitions of
the positions. Conversely the partition suffices, even if subsequent
tests are chosen from earlier answers.

The first occurrence in each block gives a canonical representative.
The number of possible keys is minimal, independently of the choice of
machine words used to store them. This is a result about observations,
not a bound on the byte size of a particular encoding. If one must
observe order or retain a particular outside identity, the interface is
different.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariantObservations

variable {n : Nat} {X Y H A : Type}

/-- The first position in each class. -/
noncomputable def first (r : Setoid (Fin n)) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (r.r i)).min' ⟨i, by simp⟩

theorem member (r : Setoid (Fin n)) (i : Fin n) : r.r i (first r i) := by
  classical
  unfold first
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem before (r : Setoid (Fin n)) {i j : Fin n} (same : r.r i j) :
    first r i ≤ j := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, same⟩)

theorem captures (r : Setoid (Fin n)) (i j : Fin n) :
    first r i = first r j ↔ r.r i j := by
  constructor
  · intro eq
    have a := member r i
    rw [eq] at a
    exact r.trans a (r.symm (member r j))
  · intro h
    exact le_antisymm (before r (r.trans h (member r j)))
      (before r (r.trans (r.symm h) (member r i)))

theorem faithful : Function.Injective (first (n := n)) := by
  intro r t same
  apply Setoid.ext
  intro i j
  rw [← captures, ← captures, same]

noncomputable def key (x : Fin n → X) := first (Setoid.ker x)

theorem equality_test (x : Fin n → X) (i j : Fin n) :
    key x i = key x j ↔ x i = x j :=
  captures (Setoid.ker x) i j

theorem same_key (x : Fin n → X) (y : Fin n → Y) :
    key x = key y ↔ ∀ i j, x i = x j ↔ y i = y j := by
  constructor
  · intro eq i j
    rw [← equality_test x, ← equality_test y, eq]
  · intro eq
    exact congrArg first (Setoid.ext eq)

/-- Every partition occurs, even with just n possible names. -/
theorem realizes (r : Setoid (Fin n)) : key (first r) = first r := by
  have eq : Setoid.ker (first r) = r := Setoid.ext (captures r)
  exact congrArg first eq

inductive Query (n : Nat) (A : Type) where
  | answer (a : A)
  | ask (i j : Fin n) (yes no : Query n A)

def observe [DecidableEq X] (x : Fin n → X) : Query n A → A
  | .answer a => a
  | .ask i j yes no => if x i = x j then observe x yes else observe x no

theorem reuse [DecidableEq X] [DecidableEq Y] (x : Fin n → X) (y : Fin n → Y)
    (same : key x = key y) (q : Query n A) :
    observe x q = observe y q := by
  induction q with
  | answer => rfl
  | ask i j yes no a b =>
    simp only [observe, (same_key x y).mp same i j, a, b]

theorem separated [DecidableEq X] [DecidableEq Y] (x : Fin n → X) (y : Fin n → Y)
    (different : key x ≠ key y) :
    ∃ q : Query n Bool, observe x q ≠ observe y q := by
  by_contra impossible
  apply different
  apply (same_key x y).mpr
  intro i j
  have h := not_not.mp (not_exists.mp impossible (.ask i j (.answer true) (.answer false)))
  simpa [observe] using h

noncomputable abbrev partitions (n : Nat) : Fintype (Setoid (Fin n)) :=
  Fintype.ofInjective first faithful

attribute [local instance] partitions

/-- Constructor information and identity information are independent
when every combination is possible. Any exact reader must distinguish
their full product, including states reached by adaptive queries. -/
theorem minimum [Fintype H] {C : Type} [Fintype C]
    (encode : H → (Fin n → Fin n) → C)
    (header : C → H) (same : C → Fin n → Fin n → Bool)
    (known : ∀ h x, header (encode h x) = h)
    (right : ∀ h x i j, same (encode h x) i j = true ↔ x i = x j) :
    Fintype.card H * Fintype.card (Setoid (Fin n)) ≤ Fintype.card C := by
  let f : H × Setoid (Fin n) → C := fun z => encode z.1 (first z.2)
  have injective : Function.Injective f := by
    rintro ⟨h,r⟩ ⟨g,t⟩ eq
    change encode h (first r) = encode g (first t) at eq
    have hg := congrArg header eq
    rw [known, known] at hg
    apply Prod.ext hg
    apply Setoid.ext
    intro i j
    rw [← captures, ← captures, ← right h, ← right g, eq]
  simpa using Fintype.card_le_of_injective f injective

/-- The order test can distinguish two calls with the same partition. -/
theorem order_extra :
    let a : Fin 2 → Nat := fun i => i.val
    let b : Fin 2 → Nat := fun i => 1 - i.val
    key a = key b ∧ a 0 < a 1 ∧ ¬ b 0 < b 1 := by
  refine ⟨(same_key _ _).mpr ?_, by decide, by decide⟩
  intro i j
  omega

end Mettapedia.Machines.VariantObservations
