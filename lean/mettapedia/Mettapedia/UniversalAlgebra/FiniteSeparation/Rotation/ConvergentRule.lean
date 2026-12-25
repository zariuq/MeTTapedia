module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.SingleRuleUndecidable
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation.Incompleteness

/-!
# What rotation misses for a convergent rule

The equations between the two terms of the pairs `(ruleInputTerm e, ruleAcceptTerm)`, for the
convergent rule of `ConvergentRules.SingleRuleUndecidable`. For every sound calculus with enumerable
theorems, the pairs that hold in all finite models and that it misses cannot be enumerated
(`missedQueryPair_not_re`), so there are infinitely many (`missedQueryPair_infinite`). For
equational logic with rotation, one infinite model with one assignment refutes all of them
(`rotation_countermodel`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation

open Magma ConvergentRules.SingleRuleUndecidable

/-- The actual pairs of terms, with a fixed right side. -/
def IsQueryPair (p : MagmaTerm × MagmaTerm) : Prop := ∃ e, p = (ruleInputTerm e, ruleAcceptTerm)

/-- The pairs of the family that hold in all finite models and that `P` does not contain. -/
def MissedQueryPair (P : MagmaTerm × MagmaTerm → Prop) (p : MagmaTerm × MagmaTerm) : Prop :=
  IsQueryPair p ∧ ¬ FinSepM [undecidableRule] p.1 p.2 ∧ ¬ P p

/-- `P` has to be sound on the pairs of the family only; it may contain any statements outside of
it. -/
theorem missedQueryPair_not_re {P : MagmaTerm × MagmaTerm → Prop} (enumerable : REPred P)
    (sound : ∀ p, IsQueryPair p → P p → ¬ FinSepM [undecidableRule] p.1 p.2) :
    ¬ REPred (MissedQueryPair P) := by
  intro missed
  have union := re_or enumerable missed
  have pull : REPred fun e => P (ruleInputTerm e, ruleAcceptTerm) ∨ MissedQueryPair P (ruleInputTerm e, ruleAcceptTerm) :=
    Partrec.comp union ruleTermPair_primrec.to_comp
  apply undecidableRule_effective.2.1
  refine pull.of_eq fun e => ?_
  have hp : IsQueryPair (ruleInputTerm e, ruleAcceptTerm) := ⟨e, rfl⟩
  constructor
  · rintro (h | h)
    · exact sound _ hp h
    · exact h.2.1
  · intro h
    by_cases hP : P (ruleInputTerm e, ruleAcceptTerm)
    · exact Or.inl hP
    · exact Or.inr ⟨hp, h, hP⟩

theorem missedQueryPair_infinite {P : MagmaTerm × MagmaTerm → Prop} (enumerable : REPred P)
    (sound : ∀ p, IsQueryPair p → P p → ¬ FinSepM [undecidableRule] p.1 p.2) :
    {p | MissedQueryPair P p}.Infinite :=
  fun finite => missedQueryPair_not_re enumerable sound (re_of_finite finite)

/-- One model refutes all equations of the family that hold in all finite models and that equational
logic with rotation misses. Its carrier is the term model of that calculus, not the algebra of
normal forms of the rule. Its unary polynomial functions obey rotation. -/
theorem rotation_countermodel :
    ∃ (D : Type) (op : D → D → D) (γ : ℕ → D),
      Infinite D ∧ MModels op [undecidableRule] ∧ DedekindFinite op ∧
      ∀ p : MagmaTerm × MagmaTerm, MissedQueryPair (fun q => Rotates [undecidableRule] q.1 q.2) p →
        p.1.eval op γ ≠ p.2.eval op γ := by
  let laws := [undecidableRule]
  let γ := fun n => TermModel.cls laws (.var n)
  have separates : ∀ p : MagmaTerm × MagmaTerm, MissedQueryPair (fun q => Rotates laws q.1 q.2) p →
      p.1.eval (TermModel.op laws) γ ≠ p.2.eval (TermModel.op laws) γ := by
    intro p hp eq
    unfold γ at eq
    rw [TermModel.eval, TermModel.eval, subst_var, subst_var] at eq
    exact hp.2.2 (Quotient.exact eq)
  refine ⟨TermModel laws, TermModel.op laws, γ, ?_, TermModel.models laws,
    TermModel.dedekindFinite laws, separates⟩
  apply not_finite_iff_infinite.mp
  intro finite
  obtain ⟨p, hp⟩ := (missedQueryPair_infinite (rotates_re laws)
    (fun _ _ => not_finSepM_of_rotates)).nonempty
  exact hp.2.1 ⟨TermModel laws, finite, TermModel.op laws, TermModel.models laws, γ, separates p hp⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation
