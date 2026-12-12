module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.IncrementalPartAdmission

/-! # Waiting for a jointly possible answer without binding the space
For selected, currently addressable parts, distinguish a condition true
in all models, true in some but not all, or true in none. The residual
unifier here is a witness of possibility only: the ask does not publish
it. A blocked ancestor is reported separately. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartWaiting
open Mettapedia.Logic.LP ConjunctiveUnification PrincipalPart JointPartRequests
open IncrementalPartAdmission (extend)
variable {σ : LPSignature} {O : Type} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

inductive Verdict (σ : LPSignature) (O : Type) where
  | inconsistent | inaccessible (why : Fault σ O) | entailed | undecided | apart

def observe (w : JointPartRequests.World σ O) (k : Knowledge σ) (qs : List (Request σ O)) : Verdict σ O :=
  match unifyTotalStructural k with
  | none => .inconsistent
  | some θ => match prepare w θ qs with
    | .error e => .inaccessible e
    | .ok es =>
      if qs.all (ask w θ) then .entailed else if (extend θ es).isSome then .undecided else .apart

def Satisfies (w : JointPartRequests.World σ O) (qs : List (Request σ O)) (δ : Subst σ) : Prop :=
  ∀ q ∈ qs, Holds w δ q

private theorem answers {w : JointPartRequests.World σ O} {k es : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) {qs : List (Request σ O)}
    (ports : prepare w θ qs = .ok es) :
    (extend θ es).isSome = true ↔ ∃ δ, Unifies δ k ∧ Satisfies w qs δ := by
  have b := (unifyTotalStructural_eq_unifyTotal _).symm.trans principal
  have no := IncrementalPartAdmission.no_extension (es := es) (isMGU_of_unifyTotal b)
  rw [unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff] at no
  rw [← Option.ne_none_iff_isSome]
  exact (not_congr no).trans (not_not.trans (exists_congr fun δ => publication principal ports δ))

/-- The three verdicts are necessary and sufficient. In the middle case
there are two models of the *same* knowledge; the negative witness is not
a change of occurrence store. -/
theorem verdicts {w : JointPartRequests.World σ O} {k es : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) {qs : List (Request σ O)}
    (ports : prepare w θ qs = .ok es) :
    (observe w k qs = .entailed ↔ ∀ δ, Unifies δ k → Satisfies w qs δ) ∧
    (observe w k qs = .undecided ↔ (∃ δ, Unifies δ k ∧ Satisfies w qs δ) ∧
                                     ∃ δ, Unifies δ k ∧ ¬ Satisfies w qs δ) ∧
    (observe w k qs = .apart ↔ ¬∃ δ, Unifies δ k ∧ Satisfies w qs δ) := by
  have all := asks_exact (w := w) principal qs
  change qs.all (ask w θ) = true ↔ ∀ δ, Unifies δ k → Satisfies w qs δ at all
  have some_ := answers principal ports
  have sat := unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal)
  have no : (∃ δ, Unifies δ k ∧ ¬ Satisfies w qs δ) ↔ ¬ ∀ δ, Unifies δ k → Satisfies w qs δ := by
    classical
    simp
  have implication : qs.all (ask w θ) = true → (extend θ es).isSome = true :=
    fun yes => some_.mpr ⟨θ,sat,all.mp yes θ sat⟩
  rw [no,← all,← some_]
  cases yes : qs.all (ask w θ) <;> cases poss : (extend θ es).isSome <;>
    simp [observe,principal,ports,yes,poss] at implication ⊢

/-- With the occurrence store unchanged, adding consistent knowledge may
wake an undecided ask. It cannot rescue an apart conjunction. -/
theorem apart_stable {w : JointPartRequests.World σ O} {k es more : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) {qs : List (Request σ O)}
    (ports : prepare w θ qs = .ok es) (no : observe w k qs = .apart) :
    ¬ ∃ δ, Unifies δ (k++more) ∧ Satisfies w qs δ :=
  fun ⟨δ,model,yes⟩ => (verdicts principal ports).2.2.mp no ⟨δ,(unifies_append.mp model).1,yes⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartWaiting
