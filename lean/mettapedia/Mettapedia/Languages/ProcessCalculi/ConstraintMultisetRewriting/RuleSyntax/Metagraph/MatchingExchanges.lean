module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Logic.Equiv.Basic

/-! # When changing partners preserves an additive observation

Two equally numerous finite populations interact once each. A pairing
is a bijection. The contribution at a pair may depend jointly on both
participants. No subtraction in the value type is required. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MatchingExchanges

variable {I J A : Type*}

def total [Fintype I] [AddCommMonoid A] (f : I → J → A) (p : I ≃ J) := ∑ i, f i (p i)

def rectangle [Add A] (f : I → J → A) (a i : I) (b j : J) : Prop :=
  f i j + f a b = f i b + f a j

/-- Two specified, noncompeting edges extend to a perfect pairing. -/
theorem extend_two [DecidableEq J] (base : I ≃ J) {a i : I} {b j : J} (apart : a ≠ i) (diff : b ≠ j) :
    ∃ p : I ≃ J, p a = b ∧ p i = j := by
  let q := base.trans (Equiv.swap (base a) b)
  have first : q a = b := Equiv.swap_apply_left ..
  have other : b ≠ q i := fun eq => apart (q.injective (first.trans eq))
  refine ⟨q.trans (Equiv.swap (q i) j),?_,Equiv.swap_apply_left ..⟩
  change Equiv.swap (q i) j (q a) = b
  rw [first,Equiv.swap_apply_of_ne_of_ne other diff]

/-- At fixed distinct receivers the only terms changed by an exchange
are their two contributions. This is an iff, not just a sufficient law. -/
theorem exchange [Fintype I] [DecidableEq I] [AddCancelCommMonoid A]
    (f : I → J → A) (p : I ≃ J) {a i : I} (ne : a ≠ i) :
    total f p = total f ((Equiv.swap a i).trans p) ↔ rectangle f a i (p a) (p i) := by
  let other := Finset.univ \ {a,i}
  have sub : ({a,i} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  have split_ (g : I → A) : (∑ j, g j) = (∑ j ∈ other, g j) + (g a + g i) := by
    rw [← Finset.sum_pair ne]; exact (Finset.sum_sdiff sub).symm
  have keep : (∑ j ∈ other, f j (p (Equiv.swap a i j))) = ∑ j ∈ other, f j (p j) := by
    apply Finset.sum_congr rfl
    intro j h
    obtain ⟨ha,hi⟩ : j ≠ a ∧ j ≠ i := by simpa [other] using h
    rw [Equiv.swap_apply_of_ne_of_ne ha hi]
  unfold total rectangle
  rw [split_,split_ (fun j => f j (((Equiv.swap a i).trans p) j))]
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,keep,add_right_inj]
  constructor <;> intro h <;> simpa only [add_comm] using h

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [AddCancelCommMonoid A]

/-- One fixed receiver and sender suffice as anchors. Summing the checked
identities adds the same constant on both sides; cancellation removes it.
In particular, no enumeration of the factorially many pairings is needed. -/
theorem anchored_exact (base : I ≃ J) (f : I → J → A) (a : I) (b : J) :
    (∀ p : I ≃ J, total f p = total f base) ↔ ∀ i j, rectangle f a i b j := by
  constructor
  · intro reuse i j
    by_cases h : a = i
    · subst i; exact add_comm ..
    by_cases k : b = j
    · subst j; rfl
    obtain ⟨p,atA,atI⟩ := extend_two base h k
    simpa only [atA,atI] using (exchange f p h).mp
      ((reuse p).trans (reuse ((Equiv.swap a i).trans p)).symm)
  · intro rect p
    have account (q : I ≃ J) :
        total f q + (∑ _ : I, f a b) = (∑ i, f i b) + (∑ j, f a j) := by
      unfold total
      rw [← Finset.sum_add_distrib,← q.sum_comp (f a),←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => rect i (q i)
    exact add_right_cancel ((account p).trans (account base).symm)

/-- Executable admission for a decidable value comparison. The empty
population has only the empty pairing and needs no anchor. -/
def check [DecidableEq A] (f : I → J → A) (a : I) (b : J) : Bool :=
  decide (∀ i j, f i j + f a b = f i b + f a j)

theorem check_exact [DecidableEq A] (base : I ≃ J) (f : I → J → A) (a : I) (b : J) :
    check f a b = true ↔ ∀ p : I ≃ J, total f p = total f base := by
  rw [anchored_exact base f a b]; simp [check,rectangle]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MatchingExchanges
