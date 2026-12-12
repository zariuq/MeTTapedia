module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartRequests
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreStep

/-! # Admission of first-order addressed asks and tells
Addresses for writes must be available on entry. Asking after tells can
observe a part newly exposed by a tell to an already available address.
A rejected ask does not assert the negation of its condition. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartAdmission
open Mettapedia.Logic.LP PrincipalPart JointPartRequests
variable {σ : LPSignature} {O : Type}

def At (w : World σ O) (δ : Subst σ) (q : Request σ O) : Prop :=
  ∃ root part, w q.occurrence = some root ∧ follow (δ.applyTerm root) q.path = .hit part

theorem lower_exists (w : World σ O) (θ : Subst σ) (q : Request σ O) :
    (∃ e, lower w θ q = .ok e) ↔ At w θ q := by
  cases h : w q.occurrence with
  | none => simp [lower,At,h]
  | some root => cases seen : follow (θ.applyTerm root) q.path <;> simp [lower,At,h,seen]

theorem prepare_exists (w : World σ O) (θ : Subst σ) (qs : List (Request σ O)) :
    (∃ es, prepare w θ qs = .ok es) ↔ ∀ q ∈ qs, At w θ q := by
  induction qs with
  | nil => simp [prepare]
  | cons q qs ih =>
    rw [List.forall_mem_cons,← lower_exists,← ih]
    cases h : lower w θ q <;> cases t : prepare w θ qs <;>
      simp [prepare,h,t,Bind.bind,Except.bind,Pure.pure,Except.pure]

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

private theorem model {k : Knowledge σ} {θ : Subst σ}
    (h : unifyTotalStructural k = some θ) : Unifies θ k :=
  unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans h)

private theorem solver_exists (k : Knowledge σ) :
    (∃ θ, unifyTotalStructural k = some θ) ↔ ∃ θ, Unifies θ k := by
  rw [unifyTotalStructural_eq_unifyTotal]
  exact ⟨fun ⟨θ,h⟩ => ⟨θ,unifyTotal_sound _ _ h⟩,unifyTotal_complete⟩

theorem available_exact {w : World σ O} {k : Knowledge σ} {θ : Subst σ}
    (h : unifyTotalStructural k = some θ) (qs : List (Request σ O)) :
    (∃ es, prepare w θ qs = .ok es) ↔ ∀ δ, Unifies δ k → ∀ q ∈ qs, At w δ q := by
  rw [prepare_exists]
  refine ⟨?_,fun all => all θ (model h)⟩
  rintro all δ solution q mem
  obtain ⟨root,u,live,hit⟩ := all q mem
  obtain ⟨v,seen⟩ := (always_present h root q.path).mp ⟨u,hit⟩ δ solution
  exact ⟨root,v,live,seen⟩

inductive Outcome (σ : LPSignature) (O : Type) where
  | inconsistent | inaccessible (why : Fault σ O) | conflict | notEntailed
  | commit (knowledge : Knowledge σ)

def run (timing : SetStore.AskTiming) (w : World σ O) (k : Knowledge σ)
    (tells asks : List (Request σ O)) : Outcome σ O :=
  match unifyTotalStructural k with
  | none => .inconsistent
  | some θ => match prepare w θ tells with
    | .error problem => .inaccessible problem
    | .ok eqs => match unifyTotalStructural (k ++ eqs) with
      | none => .conflict
      | some μ =>
        let atAsk := match timing with | .beforeTells => θ | .afterTells => μ
        if asks.all (ask w atAsk) then .commit (k++eqs) else .notEntailed

/-- Independent specification in terms of the entry and permitted successor
models. It does not reference the solver, its principal substitution, the
lowered equations or the sequence of checks in the implementation. -/
def Allowed (timing : SetStore.AskTiming) (w : World σ O) (k : Knowledge σ)
    (tells asks : List (Request σ O)) : Prop :=
  (∀ δ, Unifies δ k → ∀ q ∈ tells, At w δ q) ∧
  (∃ δ, Unifies δ k ∧ ∀ q ∈ tells, Holds w δ q) ∧
  ∀ δ, Unifies δ k →
    (match timing with | .beforeTells => True | .afterTells => ∀ q ∈ tells, Holds w δ q) →
    ∀ q ∈ asks, Holds w δ q

private theorem asked {w : World σ O} {k es : Knowledge σ} {θ μ : Subst σ}
    {tells asks : List (Request σ O)} (h : unifyTotalStructural k = some θ)
    (prepared : prepare w θ tells = .ok es) (solved : unifyTotalStructural (k++es) = some μ)
    (timing : SetStore.AskTiming) :
    asks.all (ask w (match timing with | .beforeTells => θ | .afterTells => μ)) = true ↔
      ∀ δ, Unifies δ k →
        (match timing with | .beforeTells => True | .afterTells => ∀ q ∈ tells, Holds w δ q) →
        ∀ q ∈ asks, Holds w δ q := by
  cases timing with
  | beforeTells => simpa using asks_exact (w := w) h asks
  | afterTells =>
    rw [asks_exact solved]
    exact ⟨fun all δ old hit => all δ ((publication h prepared δ).mpr ⟨old,hit⟩),
      fun all δ m => let s := (publication h prepared δ).mp m; all δ s.1 s.2⟩

theorem commit_exact (timing : SetStore.AskTiming) (w : World σ O) (k : Knowledge σ)
    (tells asks : List (Request σ O)) :
    (∃ out, run timing w k tells asks = .commit out) ↔ Allowed timing w k tells asks := by
  unfold Allowed
  cases h : unifyTotalStructural k with
  | none =>
    have no : ¬∃ δ, Unifies δ k := by rw [← solver_exists,h]; simp
    simp only [run,h,reduceCtorEq,exists_false,false_iff]
    exact fun ⟨_,⟨δ,m,_⟩,_⟩ => no ⟨δ,m⟩
  | some θ =>
    cases pr : prepare w θ tells with
    | error err =>
      have no := (available_exact (w := w) h tells).mpr
      simp only [run,h,pr,reduceCtorEq,exists_false,false_iff]
      intro ⟨available,_,_⟩
      obtain ⟨_,bad⟩ := no available; rw [pr] at bad; cases bad
    | ok es =>
      have available := (available_exact (w := w) h tells).mp ⟨es,pr⟩
      rw [and_iff_right available]
      have joint : (∃ δ, Unifies δ k ∧ ∀ q ∈ tells, Holds w δ q) ↔
          ∃ μ, unifyTotalStructural (k++es) = some μ := by
        rw [solver_exists]
        exact exists_congr fun δ => (publication h pr δ).symm
      rw [joint]
      cases sol : unifyTotalStructural (k++es) with
      | none => simp [run,h,pr,sol]
      | some μ =>
        rw [← asked h pr sol timing]
        cases timing <;> simp [run,h,pr,sol] <;> split <;> simp_all

theorem output_models {timing : SetStore.AskTiming} {w : World σ O} {k out : Knowledge σ}
    {tells asks : List (Request σ O)} (ok : run timing w k tells asks = .commit out) (δ : Subst σ) :
    Unifies δ out ↔ Unifies δ k ∧ ∀ q ∈ tells, Holds w δ q := by
  unfold run at ok
  split at ok
  · cases ok
  · rename_i θ h
    split at ok
    · cases ok
    · rename_i es pr
      split at ok
      · cases ok
      · cases timing <;> dsimp only at ok <;> split at ok <;> cases ok <;> exact publication h pr δ

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartAdmission
