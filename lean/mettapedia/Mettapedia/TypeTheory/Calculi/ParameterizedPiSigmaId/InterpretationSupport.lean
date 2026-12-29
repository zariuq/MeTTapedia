module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstantExpansion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking

/-!
# Exact dependencies of a simultaneous interpretation

The observer sees the scoped expression, before normalization.
A local assignment and a declaration assignment can change together.
Their images may contain binders or free variables in the target.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ConstantSubstitution

open ConstantExpansion (constantNames)

variable {H : Type} {n m : Nat}

private theorem raised {v w : Values H m} (c : DeclName) :
    liftValues v c = liftValues w c ↔ v c = w c := by
  refine ⟨fun h => ?_,congrArg (rename wk)⟩
  simpa only [liftValues,inst0_rename_wk] using congrArg (inst0 (v c)) h

theorem separate (t : Tm H n) (v w : Values H m) (ρ σ : Sub H n m) :
    interpret v ρ t = interpret w σ t ↔
      subst ρ t = subst σ t ∧ ∀ c ∈ constantNames t, v c = w c := by
  induction t generalizing m <;>
    simp [interpret,subst,constantNames,raised,or_imp,forall_and,
      and_assoc,and_comm,and_left_comm, *]

theorem exact_support (t : Tm H n) (v w : Values H m) (ρ σ : Sub H n m) :
    interpret v ρ t = interpret w σ t ↔
      (∀ i ∈ t.freeVariables, ρ i = σ i) ∧ ∀ c ∈ constantNames t, v c = w c := by
  rw [separate, subst_eq_iff_agree_freeVariables]

/-- Two target slots suffice to detect any lost name or lost free
variable. This minimality statement quantifies over raw assignments,
not just inhabitants of one fixed type. -/
theorem least (t : Tm H n) (vars : Set (Fin n)) (names : Set DeclName) :
    (∀ (v w : Values H 2) (ρ σ : Sub H n 2),
      (∀ i ∈ vars, ρ i = σ i) → (∀ c ∈ names, v c = w c) →
      interpret v ρ t = interpret w σ t) ↔
    t.freeVariables ⊆ vars ∧ ∀ c ∈ constantNames t, c ∈ names := by
  constructor
  · intro test
    let v : Values H 2 := fun _ => .var 0
    let ρ : Sub H n 2 := fun _ => .var 0
    constructor
    · intro i used
      by_contra missing
      let σ : Sub H n 2 := fun j => .var (if j = i then 1 else 0)
      have same := test v v ρ σ (fun j hj => by
        have ne : j ≠ i := fun e => missing (e ▸ hj)
        simp [ρ,σ,ne]) (fun _ _ => rfl)
      have eq := ((exact_support ..).mp same).1 i used
      simp [ρ,σ] at eq
    · intro c used
      by_contra missing
      let w : Values H 2 := fun k => .var (if k = c then 1 else 0)
      have same := test v w ρ ρ (fun _ _ => rfl) (fun k hk => by
        have ne : k ≠ c := fun e => missing (e ▸ hk)
        simp [v,w,ne])
      have eq := ((exact_support ..).mp same).2 c used
      simp [v,w] at eq
  · rintro ⟨localOK,globalOK⟩ v w ρ σ bound declared
    exact (exact_support ..).mpr ⟨fun i h => bound i (localOK h),
      fun c h => declared c (globalOK c h)⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ConstantSubstitution
