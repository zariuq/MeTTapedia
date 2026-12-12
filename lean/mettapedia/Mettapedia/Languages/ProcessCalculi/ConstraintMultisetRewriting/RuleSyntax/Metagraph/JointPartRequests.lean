module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPart
public import Mettapedia.Logic.LP.UnificationIdempotence

/-! # Joint constraints on live parts of first-order atoms
The selected occurrences and their paths are fixed on entry. A tell
constrains the state unknown, including its appearances in other atoms.
An ask tests all current models without adding that constraint. The
raw occurrence store need not be rebuilt after a tell. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartRequests
open Mettapedia.Logic.LP PrincipalPart
variable {σ : LPSignature} {O : Type}

structure Request (σ : LPSignature) (O : Type) where
  occurrence : O
  path : List Nat
  wanted : Term σ

abbrev World (σ : LPSignature) (O : Type) := O → Option (Term σ)

def Holds (w : World σ O) (δ : Subst σ) (q : Request σ O) : Prop :=
  ∃ root, w q.occurrence = some root ∧ follow (δ.applyTerm root) q.path = .hit (δ.applyTerm q.wanted)

inductive Fault (σ : LPSignature) (O : Type) where
  | missing (o : O)
  | invalid (o : O) (p : List Nat)
  | blocked (o : O) (v : σ.vars) (port : Nat) (rest : List Nat)

def lower (w : World σ O) (θ : Subst σ) (q : Request σ O) :
    Except (Fault σ O) (Term σ × Term σ) :=
  match w q.occurrence with
  | none => .error (.missing q.occurrence)
  | some root =>
    match follow (θ.applyTerm root) q.path with
    | .hit part => .ok (part,q.wanted)
    | .invalid => .error (.invalid q.occurrence q.path)
    | .blocked v i p => .error (.blocked q.occurrence v i p)

def prepare (w : World σ O) (θ : Subst σ) :
    List (Request σ O) → Except (Fault σ O) (Knowledge σ)
  | [] => .ok []
  | q :: qs => do
    let eqn ← lower w θ q
    let rest ← prepare w θ qs
    return eqn :: rest

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

private theorem absorbed {k : Knowledge σ} {θ δ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (m : Unifies δ k) : δ.Absorbs θ := by
  rw [unifyTotalStructural_eq_unifyTotal] at principal
  exact Subst.absorbs_of_moreGeneral (unifyTotal_relevantIdempotent _ _ principal).absorbs
    (unifyTotal_mgu _ _ principal δ m)

theorem one_exact {w : World σ O} {k : Knowledge σ} {θ δ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (model : Unifies δ k)
    {q : Request σ O} {e : Term σ × Term σ} (ok : lower w θ q = .ok e) :
    δ.applyTerm e.1 = δ.applyTerm e.2 ↔ Holds w δ q := by
  cases h : w q.occurrence with
  | none => simp [lower,h] at ok
  | some root =>
    cases seen : follow (θ.applyTerm root) q.path with
    | blocked | invalid => simp [lower,h,seen] at ok
    | hit part =>
      simp only [lower,h,seen,Except.ok.injEq] at ok
      subst e
      have view := transport δ (θ.applyTerm root) q.path
      rw [(absorbed principal model).applyTerm,seen,resume] at view
      simp [Holds,h,view]

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem cons_models (δ : Subst σ) (e : Term σ × Term σ) (es : Knowledge σ) :
    Unifies δ (e::es) ↔ δ.applyTerm e.1 = δ.applyTerm e.2 ∧ Unifies δ es := by simp [Unifies]

theorem prepared_exact {w : World σ O} {k : Knowledge σ} {θ δ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (model : Unifies δ k)
    (qs : List (Request σ O)) (es : Knowledge σ) (ok : prepare w θ qs = .ok es) :
    Unifies δ es ↔ ∀ q ∈ qs, Holds w δ q := by
  induction qs generalizing es with
  | nil => cases ok; simp [Unifies]
  | cons q qs ih =>
    cases l : lower w θ q with
    | error err => simp [prepare,l,Bind.bind,Except.bind] at ok
    | ok eqn =>
      cases p : prepare w θ qs with
      | error err => simp [prepare,l,p,Bind.bind,Except.bind] at ok
      | ok rest =>
        have eq : eqn::rest = es := by simpa [prepare,l,p,Bind.bind,Except.bind,Pure.pure,Except.pure] using ok
        subst es
        rw [cons_models,one_exact principal model l,ih rest p]
        simp

/-- All the binds use *one* model of the result, not a possibly different
witness for each occurrence. The stored equations are in the old namespace;
the absorption law for the actual unifier justifies this. -/
theorem publication {w : World σ O} {k es : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) {qs : List (Request σ O)}
    (ready : prepare w θ qs = .ok es) (δ : Subst σ) :
    Unifies δ (k ++ es) ↔ Unifies δ k ∧ ∀ q ∈ qs, Holds w δ q := by
  have app : Unifies δ (k++es) ↔ Unifies δ k ∧ Unifies δ es := by
    constructor
    · intro m; exact ⟨fun e h => m e (List.mem_append_left _ h),fun e h => m e (List.mem_append_right _ h)⟩
    · rintro ⟨m,n⟩ e h; exact (List.mem_append.mp h).elim (m e) (n e)
  rw [app]
  exact and_congr_right (fun model => prepared_exact principal model qs es ready)

def ask (w : World σ O) (δ : Subst σ) (q : Request σ O) : Bool :=
  match w q.occurrence with
  | none => false
  | some root => match follow (δ.applyTerm root) q.path with
    | .hit u => decide (u = δ.applyTerm q.wanted)
    | _ => false

theorem ask_exact {w : World σ O} {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (q : Request σ O) :
    ask w θ q = true ↔ ∀ δ, Unifies δ k → Holds w δ q := by
  have sat := unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal)
  cases h : w q.occurrence with
  | none => simp [ask,Holds,h]; exact ⟨θ,sat⟩
  | some root =>
    simp only [Holds,h,Option.some.injEq,exists_eq_left']
    rw [← always_equal principal]
    cases v : follow (θ.applyTerm root) q.path <;> simp [ask,h,v]

theorem asks_exact {w : World σ O} {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (qs : List (Request σ O)) :
    qs.all (ask w θ) = true ↔ ∀ δ, Unifies δ k → ∀ q ∈ qs, Holds w δ q := by
  simp only [List.all_eq_true,ask_exact principal]
  exact ⟨fun h δ m q mem => h q mem δ m,fun h q mem δ m => h δ m q mem⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartRequests
