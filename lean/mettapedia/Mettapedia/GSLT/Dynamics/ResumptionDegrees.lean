module

public import Mettapedia.GSLT.Dynamics.ResumptionEvidence
public import Mathlib.Algebra.Order.Quantale

/-!
# Grades of executions with dependent requests

Mandatory authorization is checked before aggregation. One application of
the same program can have several records with different strengths.
Sequential composition multiplies in order and aggregation joins over
the records of a given answer. Finite lists are only needed by the last
implementation theorem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w w' z
variable {Q : Type u} {R : Q → Type v} {A : Type w} {B : Type w'} {V : Type z}
  [Monoid V] [CompleteLattice V]
  (allow : ∀ q, R q → Prop) (price : ∀ q, R q → V)

noncomputable def degree (p : Computation Q R A) (a : A) : V :=
  ⨆ xs : Transcript R, ⨆ _ : Authorized allow p xs a, score price xs

theorem bundled (f : Computation Q R A) (x : A) :
    degree allow price f x = ⨆ r : {xs // Authorized allow f xs x}, score price r.val := by
  rw [iSup_subtype]
  rfl

theorem degree_bind [IsQuantale V] (p : Computation Q R A)
    (k : A → Computation Q R B) (b : B) :
    degree allow price (bind p k) b = ⨆ a, degree allow price p a * degree allow price (k a) b := by
  simp only [bundled,Quantale.mul_iSup_distrib,Quantale.iSup_mul_distrib]
  apply le_antisymm
  · refine iSup_le fun ⟨xs,run⟩ => ?_
    obtain ⟨a,us,vs,first,last,rfl⟩ := (authorized_bind ..).mp run
    exact le_iSup_of_le a (le_iSup_of_le ⟨vs,last⟩ (le_iSup_of_le ⟨us,first⟩
      (le_of_eq (score_append ..))))
  · refine iSup_le fun a => iSup_le fun ⟨vs,last⟩ => iSup_le fun ⟨us,first⟩ => ?_
    have h := (authorized_bind allow p k (us ++ vs) b).mpr ⟨a,us,vs,first,last,rfl⟩
    exact le_iSup_of_le ⟨us ++ vs,h⟩ (le_of_eq (score_append ..).symm)

theorem supported (p : Computation Q R A) (a : A) :
    degree allow price p a ≠ ⊥ ↔
      ∃ xs, Authorized allow p xs a ∧ score price xs ≠ ⊥ := by
  simp [degree, ne_eq, iSup_eq_bot, not_forall]

theorem score_positive (unit : (1 : V) ≠ ⊥)
    (products : ∀ x y : V, x * y ≠ ⊥ ↔ x ≠ ⊥ ∧ y ≠ ⊥) (xs : Transcript R) :
    score price xs ≠ ⊥ ↔ Available (fun q r => price q r ≠ ⊥) xs := by
  induction xs with
  | nil => simp [score,unit,Available]
  | cons e xs ih =>
    obtain ⟨q,r⟩ := e
    rw [available_cons]
    change price q r * score price xs ≠ ⊥ ↔ _
    rw [products,ih]

theorem degree_support (unit : (1 : V) ≠ ⊥)
    (products : ∀ x y : V, x * y ≠ ⊥ ↔ x ≠ ⊥ ∧ y ≠ ⊥)
    (p : Computation Q R A) (a : A) :
    degree allow price p a ≠ ⊥ ↔
      ∃ xs, Authorized (fun q r => allow q r ∧ price q r ≠ ⊥) p xs a := by
  rw [supported]
  refine exists_congr fun xs => ?_
  rw [score_positive price unit products]
  simp only [Authorized, Available, forall_and, and_assoc]

/-- At every response occurrence the implementation returns its true
coefficient. Agreement at this projection needs no uniqueness, no order
on requests and no law equating a sum with an idempotent join. -/
theorem degree_finite (give : Offers R V)
    (correct : ∀ q r d, (r,d) ∈ give q ↔ allow q r ∧ d = price q r)
    (p : Computation Q R A) (a : A) :
    degree allow price p a =
      ⨆ d : V, ⨆ _ : (a,d) ∈ WeightedResumption.interpret give p, d := by
  rw [← erasure]
  unfold degree
  apply le_antisymm
  · refine iSup_le fun xs => iSup_le fun good => ?_
    have present := (finite_exact allow price give correct p xs a (score price xs)).mpr ⟨good,rfl⟩
    exact le_iSup_of_le _ (le_iSup_of_le (List.mem_map.mpr ⟨_,present,rfl⟩) le_rfl)
  · refine iSup_le fun d => iSup_le fun h => ?_
    obtain ⟨⟨⟨xs,b⟩,e⟩,listed,eq⟩ := List.mem_map.mp h
    change (b,e) = (a,d) at eq
    cases eq
    obtain ⟨good,rfl⟩ := (finite_exact allow price give correct ..).mp listed
    exact le_iSup_of_le xs (le_iSup_of_le good le_rfl)

end Mettapedia.GSLT.Dynamics.ResumptionAlgebra
