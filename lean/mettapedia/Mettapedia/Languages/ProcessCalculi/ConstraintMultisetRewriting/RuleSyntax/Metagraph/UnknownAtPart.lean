module

public import Mettapedia.Logic.LP.TotalUnification
public import Mettapedia.Logic.LP.TermEquality
public import Mettapedia.Logic.LP.Narrowing

/-! # Waiting for or binding a live first-order unknown at a selected part
A request at a known variable may test its value in all current solutions,
or add an equation and recompute a principal solution. Neither operation
traverses a hypothetical child of an uninstantiated variable. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnknownAtPart
open Mettapedia.Logic.LP
open FirstOrderRewriting (Context)
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
abbrev Knowledge (σ : LPSignature) := List (Term σ × Term σ)
inductive Mode where | wait | bind
inductive Answer (σ : LPSignature) where
  | inconsistent | incompatible | settled | pending
  | binding (principal : Subst σ)

/-- Role is supplied by the language: only a live constraint variable
can issue this request. A rule formal or opaque datum, including a datum
printed with variable syntax, is not guessed to be a live cell. -/
inductive Role (σ : LPSignature) where
  | live (v : σ.vars) | schematic (v : σ.vars) | opaque

def decideAt (k : Knowledge σ) (v : σ.vars) (wanted : Term σ) (mode : Mode) : Answer σ :=
  match unifyTotal k with
  | none => .inconsistent
  | some current =>
    if current v = current.applyTerm wanted then .settled else
      match unifyTotal ((.var v,wanted)::k) with
      | none => .incompatible
      | some principal => match mode with | .wait => .pending | .bind => .binding principal

def request (k : Knowledge σ) (kind : Role σ) (part wanted : Term σ) (mode : Mode) : Option (Answer σ) :=
  match kind,part with
  | .live v,.var w => if v = w then some (decideAt k v wanted mode) else none
  | _,_ => none

def agrees (v : σ.vars) (t : Term σ) (θ : Subst σ) := θ v = θ.applyTerm t

private theorem entailed_iff {k : Knowledge σ} {current : Subst σ} (start : unifyTotal k = some current)
    (v : σ.vars) (t : Term σ) : agrees v t current ↔ ∀ θ, Unifies θ k → agrees v t θ := by
  constructor
  · intro same θ models
    obtain ⟨after,factor⟩ := unifyTotal_mgu _ _ start θ models
    have fn : θ = after ∘ₛ current := funext factor
    change θ v = θ.applyTerm t
    rw [fn,Subst.applyTerm_comp]
    exact congrArg after.applyTerm same
  · intro all_; exact all_ current (unifyTotal_sound _ _ start)

theorem settled_exact (k : Knowledge σ) (v : σ.vars) (t : Term σ) (mode : Mode) :
    decideAt k v t mode = .settled ↔ (∃ θ, Unifies θ k) ∧ ∀ θ, Unifies θ k → agrees v t θ := by
  cases h : unifyTotal k with
  | none =>
    have no : ¬∃ θ, Unifies θ k := fun ex => by obtain ⟨_,bad⟩ := unifyTotal_complete ex; simp_all
    simp [decideAt,h,no]
  | some cur =>
    have model := unifyTotal_sound _ _ h
    by_cases exact_ : agrees v t cur
    · refine ⟨fun _ => ⟨⟨_,model⟩,(entailed_iff h ..).mp exact_⟩,fun _ => ?_⟩
      change cur v = cur.applyTerm t at exact_
      simp [decideAt,h,exact_]
    · have no := mt (entailed_iff h v t).mpr exact_
      cases next : unifyTotal ((Term.var v,t)::k) <;> cases mode <;> simp_all [decideAt,agrees]

theorem pending_exact (k : Knowledge σ) (v : σ.vars) (t : Term σ) :
    decideAt k v t .wait = .pending ↔
      (∃ yes, Unifies yes k ∧ agrees v t yes) ∧ (∃ no, Unifies no k ∧ ¬ agrees v t no) := by
  cases h : unifyTotal k with
  | none =>
    constructor
    · simp [decideAt,h]
    · rintro ⟨⟨θ,sol,_⟩,_⟩; obtain ⟨_,bad⟩ := unifyTotal_complete ⟨θ,sol⟩; simp_all
  | some cur =>
    have curModel := unifyTotal_sound _ _ h
    constructor
    · intro pending
      by_cases yes : agrees v t cur
      · simp [decideAt,h,agrees] at pending yes; simp_all
      · cases q : unifyTotal ((Term.var v,t)::k) with
        | none => simp [decideAt,h,q] at pending; split at pending <;> cases pending
        | some θ =>
          have both := unifyTotal_sound _ _ q
          exact ⟨⟨θ,fun _ hm => both _ (.tail _ hm),both _ (.head _)⟩,cur,curModel,yes⟩
    · rintro ⟨⟨θ,kOk,match_⟩,δ,other,diff⟩
      have no : ¬ agrees v t cur := fun yes => diff ((entailed_iff h ..).mp yes δ other)
      obtain ⟨θ',q⟩ := unifyTotal_complete (equations := (.var v,t)::k) ⟨θ,by
        intro e hm; rcases List.mem_cons.mp hm with rfl|live; exact match_; exact kOk e live⟩
      simpa [decideAt,h,q,agrees] using no

theorem binding_principal {k : Knowledge σ} {v : σ.vars} {t : Term σ} {θ : Subst σ}
    (ok : decideAt k v t .bind = .binding θ) :
    Unifies θ ((.var v,t)::k) ∧ ∀ δ, Unifies δ ((.var v,t)::k) → θ.moreGeneral δ := by
  cases h : unifyTotal k <;> simp [decideAt,h] at ok
  split at ok
  · cases ok
  · cases q : unifyTotal ((Term.var v,t)::k) <;> simp [q] at ok
    subst θ
    exact ⟨unifyTotal_sound _ _ q,unifyTotal_mgu _ _ q⟩

/-- A binding interprets the entire surrounding context consistently; the
operation cannot update just one occurrence of the same live unknown. -/
theorem binding_in_context {k : Knowledge σ} {v : σ.vars} {t : Term σ} {θ : Subst σ}
    (ok : decideAt k v t .bind = .binding θ) (frame : Context σ) :
    θ.applyTerm (frame.fill (.var v)) = (Narrowing.mapContext θ frame).fill (θ.applyTerm t) := by
  rw [Narrowing.mapContext_fill]
  exact congrArg (Narrowing.mapContext θ frame).fill ((binding_principal ok).1 _ (.head _))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.UnknownAtPart
