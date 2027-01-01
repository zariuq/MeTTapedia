module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# The least tests for a dependent argument list

One comparison can determine several earlier arguments. Other
arguments agree automatically once the preceding ones have been
settled. In a telescope the latter rule applies to proofs in equal
propositions. Using such an argument to establish its own premises
would make the two rules circular.

The minimum below is uniform over all families of answers satisfying
these two rules. More information about a particular call can permit
a smaller set of tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ArgumentBasis

variable {n : Nat}

/-- A direct reference from a later domain to an earlier argument.
An absent reference gives no information in that direction. -/
structure Plan (n : Nat) where
  automatic : Fin n → Bool
  source : Fin n → Option Nat

variable (p : Plan n)

/-- The trusted direction of a comparison. Only an argument independent
of the prefix rule can supply information about i. -/
def Link (i j : Fin n) : Prop :=
  i < j ∧ p.automatic j = false ∧ p.source j = some i.val

instance (i j : Fin n) : Decidable (Link p i j) := by
  unfold Link
  infer_instance

/-- Two local rules on evidence for individual arguments. -/
structure Laws (good : Fin n → Prop) : Prop where
  prior : ∀ i, p.automatic i = true → (∀ j, j < i → good j) → good i
  later : ∀ i j, Link p i j → good j → good i

def Needed (i : Fin n) : Prop :=
  p.automatic i = false ∧ ¬ ∃ j, Link p i j

instance (i : Fin n) : Decidable (Needed p i) := by
  unfold Needed
  infer_instance

def Sufficient (test : Fin n → Prop) : Prop :=
  ∀ good, Laws p good → (∀ i, test i → good i) → ∀ i, good i

variable {p} {good test : Fin n → Prop}

theorem downward (rules : Laws p good) (checked : ∀ i, Needed p i → good i)
    (i : Fin n) (data : p.automatic i = false) : good i := by
  induction i using (measure fun k : Fin n => n - k.val).wf.induction with
  | h i ih =>
    by_cases given : ∃ j, Link p i j
    · obtain ⟨j,h⟩ := given
      apply rules.later i j h
      apply ih j _ h.2.1
      change n - j.val < n - i.val
      have := h.1
      omega
    · exact checked i ⟨data,given⟩

theorem sufficient (p : Plan n) : Sufficient p (Needed p) := by
  intro good rules checked i
  induction i using (measure fun k : Fin n => k.val).wf.induction with
  | h i ih =>
    cases h : p.automatic i with
    | false => exact downward rules checked i h
    | true => exact rules.prior i h (fun j lt => ih j lt)

/-- A missing comparison can fail alone. A later witness for that
argument or a rule deriving it from the prefix would preclude this
particular valuation. -/
theorem separate (i : Fin n) (needed : Needed p i) : Laws p (· ≠ i) where
  prior j automatic _ eq := by
    subst j
    exact Bool.false_ne_true (needed.1.symm.trans automatic)
  later j k link _ eq := by
    subst j
    exact needed.2 ⟨k,link⟩

theorem minimum : Sufficient p test ↔ ∀ i, Needed p i → test i := by
  constructor
  · intro enough i needed
    by_contra miss
    exact enough _ (separate i needed) (fun j used eq => miss (eq ▸ used)) i rfl
  · intro included answer laws observed
    exact sufficient p answer laws fun i h => observed i (included i h)

def basis (p : Plan n) : Finset (Fin n) := Finset.univ.filter (Needed p)

@[simp] theorem member (p : Plan n) (i : Fin n) : i ∈ basis p ↔ Needed p i := by
  simp [basis]

theorem least {observed : List (Fin n)} (ok : Sufficient p (· ∈ observed)) :
    (basis p).card ≤ observed.length := by
  have sub : basis p ⊆ observed.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (minimum.mp ok i ((member ..).mp hi))
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le observed)

theorem exact (p : Plan n) : Sufficient p (· ∈ basis p) :=
  minimum.mpr fun i => (member p i).mpr

/-- If the sole later occurrence is itself automatic, skipping both
would leave the earlier type unconstrained. -/
def proofOnly : Plan 2 where
  automatic i := i.val == 1
  source i := if i.val == 1 then some 0 else none

theorem cannot_drop_both : ¬ Sufficient proofOnly (fun _ => False) := by
  intro enough
  exact minimum.mp enough 0 (by decide)

def chain : Plan 4 where
  automatic i := i.val == 3
  source i := if i.val == 0 then none else some (i.val - 1)

theorem one_test : Sufficient chain (fun i => i.val = 2) := by
  rw [minimum]
  decide

end Mettapedia.Machines.ArgumentBasis
