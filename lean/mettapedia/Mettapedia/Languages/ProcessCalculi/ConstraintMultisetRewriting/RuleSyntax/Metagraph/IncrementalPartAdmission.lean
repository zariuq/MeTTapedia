module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartAdmission
public import Mettapedia.Logic.LP.ConjunctiveUnification

/-! # Reusing a known principal solution when asking or telling at a part
For pure asks no unification call is needed. Otherwise only the new
equations, read under the supplied solution, are solved. The resulting
unifier need not be the same function as a fresh whole-store solve. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.IncrementalPartAdmission
open Mettapedia.Logic.LP ConjunctiveUnification PrincipalPart JointPartRequests JointPartAdmission
variable {σ : LPSignature} {O : Type} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

private theorem isMGU {k : Knowledge σ} {θ : Subst σ} (h : unifyTotalStructural k = some θ) :
    IsMGU θ k := isMGU_of_unifyTotal ((unifyTotalStructural_eq_unifyTotal _).symm.trans h)

def extend (θ : Subst σ) : Knowledge σ → Option (Subst σ)
  | [] => some θ
  | e::es => (unifyTotalStructural (θ.applyEqs (e::es))).map fun η => η ∘ₛ θ

theorem extended {k es : Knowledge σ} {θ μ : Subst σ} (known : IsMGU θ k)
    (ok : extend θ es = some μ) : IsMGU μ (k++es) := by
  cases es with
  | nil => cases ok; simpa using known
  | cons e es =>
    obtain ⟨η,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact known.comp_append (isMGU h)

theorem no_extension {k es : Knowledge σ} {θ : Subst σ} (known : IsMGU θ k) :
    extend θ es = none ↔ unifyTotalStructural (k++es) = none := by
  cases es with
  | nil =>
    simp only [extend,reduceCtorEq,List.append_nil,unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff]
    exact ⟨False.elim,fun no => no ⟨θ,known.1⟩⟩
  | cons e es =>
    simp only [extend,Option.map_eq_none_iff,unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff]
    exact not_congr (unifiable_append_iff known).symm

private theorem ask_is_holds (w : JointPartRequests.World σ O) (θ : Subst σ) (q : Request σ O) :
    ask w θ q = true ↔ Holds w θ q := by
  cases h : w q.occurrence with
  | none => simp [ask,Holds,h]
  | some t => cases hit : follow (θ.applyTerm t) q.path <;> simp [ask,Holds,h,hit]

/-- Observable agreement does not require the two solvers to pick the
same representative of each still-unbound variable. -/
theorem ask_mgu {k : Knowledge σ} {θ : Subst σ} (known : IsMGU θ k)
    (w : JointPartRequests.World σ O) (q : Request σ O) :
    ask w θ q = true ↔ ∀ δ, Unifies δ k → Holds w δ q := by
  rw [ask_is_holds]
  refine ⟨?_,fun all => all θ known.1⟩
  rintro ⟨t,live,hit⟩ δ model
  obtain ⟨η,rfl⟩ := moreGeneral_iff.mp (known.2 δ model)
  exact ⟨t,live,by simp only [Subst.applyTerm_comp,transport η,hit,resume]⟩

theorem agree_on_asks {k : Knowledge σ} {θ μ : Subst σ} (left : IsMGU θ k) (right : IsMGU μ k)
    (w : JointPartRequests.World σ O) (qs : List (Request σ O)) :
    qs.all (ask w θ) = qs.all (ask w μ) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,ask_mgu left,ask_mgu right]

def warm (timing : SetStore.AskTiming) (w : JointPartRequests.World σ O) (k : Knowledge σ)
    (θ : Subst σ) (ts qs : List (Request σ O)) : Outcome σ O :=
  match prepare w θ ts with
  | .error problem => .inaccessible problem
  | .ok eqs => match extend θ eqs with
    | none => .conflict
    | some μ =>
      let atAsk := match timing with | .beforeTells => θ | .afterTells => μ
      if qs.all (ask w atAsk) then .commit (k++eqs) else .notEntailed

theorem warm_exact {k : Knowledge σ} {θ : Subst σ} (known : unifyTotalStructural k = some θ)
    (timing : SetStore.AskTiming) (w : JointPartRequests.World σ O) (ts qs : List (Request σ O)) :
    warm timing w k θ ts qs = run timing w k ts qs := by
  simp only [warm,run,known]
  cases pr : prepare w θ ts with
  | error => rfl
  | ok es =>
    dsimp only
    cases delta : extend θ es with
    | none => rw [(no_extension (isMGU known)).mp delta]
    | some μ =>
      cases full : unifyTotalStructural (k++es) with
      | none => rw [(no_extension (isMGU known)).mpr full] at delta; cases delta
      | some ν =>
        cases timing with
        | beforeTells => rfl
        | afterTells =>
          change (if qs.all (ask w μ) then _ else _) = (if qs.all (ask w ν) then _ else _)
          rw [agree_on_asks (extended (isMGU known) delta) (isMGU full)]

theorem asks_only (timing : SetStore.AskTiming) (w : JointPartRequests.World σ O)
    (k : Knowledge σ) (θ : Subst σ) (qs : List (Request σ O)) :
    warm timing w k θ [] qs = if qs.all (ask w θ) then .commit k else .notEntailed := by
  cases timing <;> simp [warm,prepare,extend]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.IncrementalPartAdmission
