module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SuppliedJudgments
public import Mettapedia.OSLF.Syntax.BindingTypeModel

/-!
# Models of a definition

To see that a definition does not derive a judgment, take a model of its terms in types (`TypeModel`) and say when each
judgment is true, given the values of its terms. A sequent is valid if its conclusion is true at all values of its
variables at which its hypotheses are.

A sequent that concludes one of its hypotheses is valid. If the claim `l == r` is true exactly when both terms have the
same value, the valid sequents are closed under all inferences of equality (`valid_equality`): equal functions are
functions with equal values, so also below binders. So if the valid sequents are closed under every inference of the
definition, a sequent that is not valid is not derivable, also together with equality (`not_derivable`).

`JudgmentsWithProofs.ProofsOfAnOldSort` has an example.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DefinitionModel

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.TypeModel (Valuation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects relations arities ParameterTerms)
open FamilyFormation

variable {H : Sorts} {V : Type}

/-! ## Truth of judgments -/

section Truth
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
  (M : TypeModel (ParameterTerms cs B))

/-- When a judgment is true, given the values of its terms. -/
abbrev Truth (rs : Schemes H Relation) :=
  (o : Occurrence rs V) → TypeModel.ArgumentValues M.value (SortInstantiation.arities cs rs V o) → Prop

variable {M} (truth : Truth M rs) {Γ : List (Ty H V)}

/-- The truth of a judgment at values of its variables. -/
def Holds (ρ : Valuation M.value Γ) (j : JudgmentAt (SortInstantiation.arities cs rs V) B Γ) : Prop :=
  truth j.head (M.evalArgs j.arguments ρ)

/-- A sequent is valid if its conclusion is true at all values of its variables at which its hypotheses are. -/
def Valid (q : Query rs B) : Prop :=
  ∀ ρ : Valuation M.value q.context, (∀ j ∈ q.hypotheses, Holds truth ρ j) → Holds truth ρ q.conclusion

theorem append_weakenVar (ρ : Valuation M.value Γ) : ∀ {bs : List (Ty H V)} (β : Valuation M.value bs) (s : Ty H V)
    (v : Var Γ s), β.append ρ s (weakenVar (S := ParameterTerms cs B) bs v) = ρ s v
  | [], _, _, _ => rfl
  | _ :: _, β, s, v => append_weakenVar ρ (fun s v => β s (.succ v)) s v

/-- New variables do not change the truth of a judgment. -/
theorem holds_weaken (ρ : Valuation M.value Γ) {bs : List (Ty H V)} (β : Valuation M.value bs)
    (j : JudgmentAt (SortInstantiation.arities cs rs V) B Γ) :
    Holds truth (β.append ρ) (j.weaken bs) = Holds truth ρ j := by
  rw [SuppliedJudgments.weaken_eq]
  refine congrArg (truth j.head) ((M.evalArgs_rename _ j.arguments (β.append ρ)).trans ?_)
  exact congrArg (M.evalArgs j.arguments) (funext fun s => funext fun v => append_weakenVar ρ β s v)

theorem weakened_hold {ρ : Valuation M.value Γ} {hs : Facts rs B Γ} (given : ∀ j ∈ hs, Holds truth ρ j)
    {bs : List (Ty H V)} (β : Valuation M.value bs) :
    ∀ j ∈ hs.map (·.weaken bs), Holds truth (β.append ρ) j := by
  intro j mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact (holds_weaken truth ρ β i).symm ▸ given i original

theorem valid_hypothesis {hs : Facts rs B Γ} {j : JudgmentAt (SortInstantiation.arities cs rs V) B Γ} (mem : j ∈ hs) :
    Valid truth ⟨Γ, hs, j⟩ := fun _ given => given j mem
end Truth

/-! ## Equality, and what is not derivable -/

section Equality
variable {d : Declarations H} {B : Frame (objects d V)}
  {M : TypeModel (ParameterTerms (ParametricSource.constructors d) B)} {truth : Truth M (relations d)}

/-- `l == r` is true exactly when both terms have the same value. -/
def EqualityMeansEqual (truth : Truth M (relations d)) : Prop :=
  ∀ {Γ : List (Ty H V)} {s : Ty H V} (l r : Term (ParameterTerms (ParametricSource.constructors d) B) Γ s)
    (ρ : Valuation M.value Γ),
    Holds truth ρ (equation (cs := ParametricSource.constructors d) (js := d.judgments) l r) ↔ M.eval l ρ = M.eval r ρ

theorem equal_arguments (means : EqualityMeansEqual truth) {Γ : List (Ty H V)} {hs : Facts (relations d) B Γ}
    (ρ : Valuation M.value Γ) (given : ∀ j ∈ hs, Holds truth ρ j) :
    {places : List (List (Ty H V) × Ty H V)} →
      (xs ys : Args (ParameterTerms (ParametricSource.constructors d) B) places Γ) →
        (∀ q ∈ equations (js := d.judgments) hs xs ys, Valid truth q) → M.evalArgs xs ρ = M.evalArgs ys ρ
  | _, .nil, .nil, _ => rfl
  | _, .cons x xs, .cons y ys, all => by
    obtain ⟨first, others⟩ := List.forall_mem_cons.mp all
    refine Prod.ext (funext fun β => ?_) (equal_arguments means ρ given xs ys others)
    exact (means x y (β.append ρ)).mp (first (β.append ρ) (weakened_hold truth given β))

/-- **The valid sequents are closed under the inferences of equality.** -/
theorem valid_equality (means : EqualityMeansEqual truth) : Instances.Holds EqualityLaw (Valid truth) := by
  refine (equality_iff (js := d.judgments) _).mpr ⟨?_, ?_, ?_, ?_⟩
  · exact fun _ _ t ρ _ => (means t t ρ).mpr rfl
  · exact fun e ρ given => (means _ _ ρ).mpr ((means _ _ ρ).mp (e ρ given)).symm
  · exact fun e₁ e₂ ρ given => (means _ _ ρ).mpr (((means _ _ ρ).mp (e₁ ρ given)).trans ((means _ _ ρ).mp (e₂ ρ given)))
  · intro Γ hs s o xs ys all ρ given
    refine (means _ _ ρ).mpr ?_
    rw [M.eval_op, M.eval_op, equal_arguments means ρ given xs ys all]

/-- **A judgment that is false in a model of the inferences is not derivable**, also not with the inferences of
equality. -/
theorem not_derivable [DecidableEq V] {rs : List (Reading d)} (read : readings d = .ok rs)
    (C : GuardedPremises.Interpretation B) (means : EqualityMeansEqual truth)
    (inferences : ∀ r ∈ rs, r.Holds B C (Valid truth)) {q : Query (relations d) B} (fails : ¬ Valid truth q) :
    ¬ DerivesWith (reconstructed d) B C EqualityLaw q := fun derived =>
  fails ((derivesWith_iff_readings read B C _ _).mp derived (Valid truth) (valid_hypothesis truth) inferences
    (valid_equality means))
end Equality

end Mettapedia.GSLT.Compilation.Correctness.DefinitionModel
