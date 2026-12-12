module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnknownAtPart
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-! # Which parts of an open atom can already be read?
A child port must exist in the current solution; an unknown at an ancestor
is not an atom with no children. A substitution may expose a previously
blocked port, but cannot change a rigid constructor's arity. Paths exclude
the head symbol. Model quantifiers include open substitutions. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPart
open Mettapedia.Logic.LP
variable {σ : LPSignature}

inductive View (σ : LPSignature) where
  | hit (term : Term σ)
  | blocked (v : σ.vars) (port : Nat) (rest : List Nat)
  | invalid

def follow (t : Term σ) : List Nat → View σ
  | [] => .hit t
  | i :: p =>
    match t with
    | .var v => .blocked v i p
    | .const _ => .invalid
    | .app f args => if h : i < σ.functionArity f then follow (args ⟨i,h⟩) p else .invalid

/-- Substitution acts on a hit, resumes a blocked descent at the *same*
remaining path, and cannot repair a rigidly invalid address. -/
def resume (δ : Subst σ) : View σ → View σ
  | .hit t => .hit (δ.applyTerm t)
  | .blocked v i p => follow (δ v) (i::p)
  | .invalid => .invalid

theorem transport (δ : Subst σ) (t : Term σ) (p : List Nat) :
    follow (δ.applyTerm t) p = resume δ (follow t p) := by
  induction p generalizing t with
  | nil => simp [follow,resume]
  | cons i p ih =>
    cases t with
    | var => rfl
    | const => rfl
    | app f args =>
      simp only [Subst.applyTerm_app, follow]
      split
      · apply ih
      · rfl

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
abbrev Knowledge := UnknownAtPart.Knowledge

theorem factor {k : Knowledge σ} {θ δ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (model : Unifies δ k) :
    ∃ η, δ = η ∘ₛ θ := by
  rw [unifyTotalStructural_eq_unifyTotal] at principal
  obtain ⟨η, eq⟩ := unifyTotal_mgu _ _ principal δ model
  exact ⟨η,funext eq⟩

theorem model_view {k : Knowledge σ} {θ δ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (model : Unifies δ k) :
    ∃ η : Subst σ, δ = η ∘ₛ θ ∧ ∀ t p,
      follow (δ.applyTerm t) p = resume η (follow (θ.applyTerm t) p) := by
  obtain ⟨η,rfl⟩ := factor principal model
  exact ⟨η,rfl,fun t p => by rw [Subst.applyTerm_comp,transport]⟩

/-- Checking just the principal solution is both sufficient and necessary
for a port to be present under every model of this knowledge. -/
theorem always_present {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (t : Term σ) (p : List Nat) :
    (∃ u, follow (θ.applyTerm t) p = .hit u) ↔
      ∀ δ, Unifies δ k → ∃ u, follow (δ.applyTerm t) p = .hit u := by
  constructor
  · rintro ⟨u,hit⟩ δ model
    obtain ⟨η,_,all⟩ := model_view principal model
    exact ⟨η.applyTerm u,by rw [all,hit,resume]⟩
  · intro all
    rw [unifyTotalStructural_eq_unifyTotal] at principal
    exact all θ (unifyTotal_sound _ _ principal)

theorem always_equal {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (t goal : Term σ) (p : List Nat) :
    follow (θ.applyTerm t) p = .hit (θ.applyTerm goal) ↔
      ∀ δ, Unifies δ k → follow (δ.applyTerm t) p = .hit (δ.applyTerm goal) := by
  constructor
  · intro hit δ model
    obtain ⟨η,rfl⟩ := factor principal model
    simp only [Subst.applyTerm_comp,transport η,hit,resume]
  · intro all
    rw [unifyTotalStructural_eq_unifyTotal] at principal
    exact all θ (unifyTotal_sound _ _ principal)

theorem permanent_invalid {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) {t : Term σ} {p : List Nat}
    (bad : follow (θ.applyTerm t) p = .invalid) (δ : Subst σ) (model : Unifies δ k) :
    follow (δ.applyTerm t) p = .invalid := by
  obtain ⟨η,_,all⟩ := model_view principal model
  rw [all,bad,resume]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPart
