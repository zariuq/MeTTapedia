module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReplay
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FirstOrderLicence
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-! # Current-solution coverage for open atoms on a round prefix
A rigid outer constructor survives substitution even when its arguments
are open. A variable at the root has no such key. A definite match and
a still-possible match are different observations: absence requires
ruling out the latter, not merely counting zero definite occurrences. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixUnification
open Mettapedia.Logic.LP
open RoundPrefixView
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
abbrev Head (σ : LPSignature) := σ.constants ⊕ σ.functionSymbols

def head : Term σ → Option (Head σ)
  | .var _ => none
  | .const c => some (.inl c)
  | .app f _ => some (.inr f)

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem rigid (θ : Subst σ) {t : Term σ} {h : Head σ} (fixed : head t = some h) :
    head (θ.applyTerm t) = some h := by cases t <;> first | exact fixed | cases fixed

inductive Which where | certain | possible
  deriving DecidableEq, Repr

def matchesNow (θ : Subst σ) (q : Which × Term σ) (t : Term σ) : Bool :=
  match q.1 with
  | .certain => decide (θ.applyTerm q.2 = θ.applyTerm t)
  | .possible => (unifyTotalStructural [(θ.applyTerm q.2,θ.applyTerm t)]).isSome

theorem witness (θ : Subst σ) (q : Which × Term σ) (t : Term σ) (hit : matchesNow θ q t = true) :
    ∃ η : Subst σ, η.applyTerm (θ.applyTerm q.2) = η.applyTerm (θ.applyTerm t) := by
  obtain ⟨mode,p⟩ := q
  cases mode with
  | certain =>
    have eq : θ.applyTerm p = θ.applyTerm t := of_decide_eq_true hit
    exact ⟨Subst.id σ,congrArg _ eq⟩
  | possible =>
    change (unifyTotalStructural _).isSome = true at hit
    rw [unifyTotalStructural_eq_unifyTotal] at hit
    obtain ⟨η,ok⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨η,unifyTotal_sound _ _ ok _ (List.mem_singleton_self _)⟩

def provider (hash : Head σ → Fin n) : RoundPrefixReplay.Provider (Term σ) (Which × Term σ) (Subst σ) n :=
  ⟨fun t => (head t).map hash,fun θ q => (head (θ.applyTerm q.2)).map hash⟩

theorem covers {I : Type} (hash : Head σ → Fin n) (base : Entries I (Term σ))
    (θ : Subst σ) (q : Which × Term σ) (k : Fin n) (requested : (provider hash).request θ q = some k) :
    Covers (provider hash).key k (matchesNow θ q) base := by
  obtain ⟨hq,pattern,eq⟩ := Option.map_eq_some_iff.mp requested
  intro x _ hm
  obtain ⟨η,shared⟩ := witness θ q x.2 hm
  cases raw : head x.2 with
  | none => exact Or.inr (by simp [provider,raw])
  | some h =>
    have left := rigid η pattern
    have right := rigid η (rigid θ raw)
    rw [shared,right] at left
    cases left; exact Or.inl (by simp [provider,raw,eq])

def ask {I : Type} [DecidableEq I] (hash : Head σ → Fin n) (base : Entries I (Term σ)) (d : Delta I (Term σ))
    (θ : Subst σ) (q : Which × Term σ) :=
  match (provider hash).request θ q with
  | none => scan (matchesNow θ q) (materialize base d)
  | some k => probe (prepare (provider hash).key base) k (matchesNow θ q) d

theorem ask_exact {I : Type} [DecidableEq I] (hash : Head σ → Fin n) (base : Entries I (Term σ))
    (d : Delta I (Term σ)) (θ : Subst σ) (q : Which × Term σ) :
    (ask hash base d θ q).Perm (scan (matchesNow θ q) (materialize base d)) := by
  unfold ask; split
  · exact .refl _
  · rename_i k requested
    exact probe_exact _ _ _ _ _ (covers hash base θ q k requested)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixUnification
