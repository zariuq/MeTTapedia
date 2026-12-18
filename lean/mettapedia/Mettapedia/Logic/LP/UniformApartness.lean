module

public import Mettapedia.Logic.LP.ConjunctiveUnification
public import Mettapedia.Logic.LP.TermEquality

/-!
# Uniform apartness under a finite list of inequations

Variables are shared across both terms and every guard. Substitutions
range over finite first-order terms, including terms with variables.
Thus the most general unifier itself is a permitted counterexample
whenever it respects every guard.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.UniformApartness

open ConjunctiveUnification (Equations moreGeneral_iff)

variable {σ : LPSignature}

def Satisfies (θ : Subst σ) (guards : Equations σ) : Prop :=
  ∀ p ∈ guards, θ.applyTerm p.1 ≠ θ.applyTerm p.2

/-- Factorization is equality of substitutions on the entire variable
type, so the guard terms may also mention variables absent from the query. -/
theorem Satisfies.of_moreGeneral {guards : Equations σ} {μ θ : Subst σ}
    (ok : Satisfies θ guards) (general : μ.moreGeneral θ) : Satisfies μ guards := by
  obtain ⟨ρ,rfl⟩ := moreGeneral_iff.mp general
  intro p mem same
  apply ok p mem
  rw [Subst.applyTerm_comp,Subst.applyTerm_comp,same]

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem systems_iff (eqs guards : Equations σ) :
    (∀ θ : Subst σ, Satisfies θ guards → ¬ Unifies θ eqs) ↔
      unifyTotal eqs = none ∨ ∃ μ, unifyTotal eqs = some μ ∧
        ∃ p ∈ guards, μ.applyTerm p.1 = μ.applyTerm p.2 := by
  constructor
  · intro no
    cases result : unifyTotal eqs with
    | none => exact Or.inl rfl
    | some μ =>
      have blocked : ¬ Satisfies μ guards :=
        fun ok => no μ ok (unifyTotal_sound eqs μ result)
      exact Or.inr ⟨μ,rfl,by simpa [Satisfies] using blocked⟩
  · rintro (fail | ⟨μ,result,p,mem,collapsed⟩) θ ok solves
    · exact (unifyTotal_none_iff_not_unifiable eqs).mp fail ⟨θ,solves⟩
    · exact ok.of_moreGeneral (unifyTotal_mgu eqs μ result θ solves) p mem collapsed

theorem apart_iff (guards : Equations σ) (s t : Term σ) :
    (∀ θ : Subst σ, Satisfies θ guards → θ.applyTerm s ≠ θ.applyTerm t) ↔
      unifyTotal [(s,t)] = none ∨ ∃ μ, unifyTotal [(s,t)] = some μ ∧
        ∃ p ∈ guards, μ.applyTerm p.1 = μ.applyTerm p.2 := by
  simpa only [Unifies,List.forall_mem_singleton] using systems_iff [(s,t)] guards

def check (guards : Equations σ) (s t : Term σ) : Bool :=
  match unifyTotal [(s,t)] with
  | none => true
  | some μ => guards.any fun p => (μ.applyTerm p.1).structuralEqual (μ.applyTerm p.2)

theorem check_iff (guards : Equations σ) (s t : Term σ) :
    check guards s t ↔ ∀ θ : Subst σ, Satisfies θ guards → θ.applyTerm s ≠ θ.applyTerm t := by
  rw [apart_iff]
  cases result : unifyTotal [(s,t)] <;> simp [check,result,Term.structuralEqual_iff]

theorem check_false_iff (guards : Equations σ) (s t : Term σ) :
    check guards s t = false ↔
      ∃ μ, unifyTotal [(s,t)] = some μ ∧ Satisfies μ guards ∧ μ.applyTerm s = μ.applyTerm t := by
  cases result : unifyTotal [(s,t)] with
  | none => simp [check,result]
  | some μ =>
    have same : μ.applyTerm s = μ.applyTerm t :=
      unifyTotal_sound _ _ result _ (List.mem_singleton_self _)
    simp [check,result,same,Satisfies,Bool.eq_false_iff,Term.structuralEqual_iff]

namespace Controls

open ConjunctiveUnification.Controls (sig Fn x gOf occurs_no_unifier)

def pair (s t : Term sig) : Term sig := .app Fn.f ![s,t]

theorem occurs : check [] (x 0) (gOf (x 0)) := by
  rw [check_iff (σ := sig),apart_iff (σ := sig)]
  exact Or.inl ((unifyTotal_none_iff_not_unifiable (σ := sig) _).mpr occurs_no_unifier)

theorem reversed :
    check [(x 1,x 0)] (x 0) (x 1) ∧ check [] (x 0) (x 1) = false := by
  simp only [Bool.eq_false_iff,Ne,check_iff (σ := sig)]
  exact ⟨fun θ ok eq => ok _ (List.mem_singleton_self _) eq.symm,
    fun h => h (fun _ => x 1) (by simp [Satisfies]) rfl⟩

/-- Matching the repeated argument forces the two arguments on the
other side to agree. A guard on a separate variable still permits this. -/
theorem repeated :
    check [(x 1,x 2)] (pair (x 0) (x 0)) (pair (x 1) (x 2)) ∧
    check [(x 1,x 3)] (pair (x 0) (x 0)) (pair (x 1) (x 2)) = false := by
  simp only [Bool.eq_false_iff,Ne,check_iff (σ := sig)]
  constructor
  · intro θ ok eq
    have fields := eq_of_heq (Term.app.inj eq).2
    exact ok _ (List.mem_singleton_self _) ((congrFun fields 0).symm.trans (congrFun fields 1))
  · intro h
    let θ : Subst sig := fun i => if i = 3 then x 3 else x 0
    apply h θ
    · intro p mem
      obtain rfl := List.mem_singleton.mp mem
      exact fun eq => (by decide : (0 : Nat) ≠ 3) (Term.var.inj eq)
    · apply congrArg (Term.app (σ := sig) Fn.f)
      funext i
      match i with
      | ⟨0,_⟩ | ⟨1,_⟩ => rfl
      | ⟨n+2,h⟩ => exact absurd (show n+2 < 2 from h) (by omega)

end Controls

#print axioms Satisfies.of_moreGeneral
#print axioms systems_iff
#print axioms apart_iff
#print axioms check_iff
#print axioms check_false_iff
#print axioms Controls.occurs
#print axioms Controls.reversed
#print axioms Controls.repeated

end Mettapedia.Logic.LP.UniformApartness
