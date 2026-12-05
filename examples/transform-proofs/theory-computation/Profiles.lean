/- Two minimal typing interfaces for the proof forms in profile-rules.tcalc.
An admitted feature enables a rule whose typing premises remain necessary. -/
namespace ProfileProbe

inductive Law | proofIrrelevance | deleteReflexiveIndex deriving DecidableEq
abbrev Theory := List Law
inductive Level | prop | data deriving DecidableEq
structure Scope (Name : Type) where
  hasType : Name → Name → Prop
  hasLevel : Name → Level → Prop

inductive Converts {N : Type} (T : Theory) (Γ : Scope N) (A : N) : N → N → Prop where
  | identity (p) : Γ.hasType p A → Converts T Γ A p p
  | irrelevant {p q} : .proofIrrelevance ∈ T → Γ.hasLevel A .prop → Γ.hasType p A →
      Γ.hasType q A → Converts T Γ A p q

theorem distinct_refl_iff {N : Type} (T : Theory) (Γ : Scope N) (A p q : N)
    (diff : p ≠ q) :
    Converts T Γ A p q ↔ .proofIrrelevance ∈ T ∧ Γ.hasLevel A .prop ∧
      Γ.hasType p A ∧ Γ.hasType q A := by
  constructor
  · intro step
    cases step with
    | identity => exact False.elim (diff rfl)
    | irrelevant h s a b => exact ⟨h,s,a,b⟩
  · rintro ⟨h,s,a,b⟩; exact .irrelevant h s a b

theorem irrelevance_toggle {N : Type} (Γ : Scope N) (A p q : N)
    (diff : p ≠ q) (prop : Γ.hasLevel A .prop) (hp : Γ.hasType p A) (hq : Γ.hasType q A) :
    Converts [.proofIrrelevance] Γ A p q ∧ ¬ Converts [] Γ A p q := by
  refine ⟨.irrelevant (by decide) prop hp hq,?_⟩
  intro step
  exact List.not_mem_nil (((distinct_refl_iff [] Γ A p q diff).1 step).1)

inductive IndexProblem | independent | fixedLoop deriving DecidableEq
inductive ReflSplit (T : Theory) : IndexProblem → Prop where
  | solve : ReflSplit T .independent
  | delete : .deleteReflexiveIndex ∈ T → ReflSplit T .fixedLoop

theorem fixed_split_iff (T : Theory) : ReflSplit T .fixedLoop ↔ .deleteReflexiveIndex ∈ T := by
  constructor
  · intro h; cases h with | delete law => exact law
  · exact .delete

theorem split_is_not_theory_blind :
    ¬ ∃ test : IndexProblem → Prop, ∀ T i, test i ↔ ReflSplit T i := by
  rintro ⟨test, correct⟩
  have yes := (correct [.deleteReflexiveIndex] .fixedLoop).2 (.delete (by decide))
  exact List.not_mem_nil ((fixed_split_iff []).1 ((correct [] .fixedLoop).1 yes))

#print axioms distinct_refl_iff
#print axioms irrelevance_toggle
#print axioms fixed_split_iff
#print axioms split_is_not_theory_blind
end ProfileProbe
