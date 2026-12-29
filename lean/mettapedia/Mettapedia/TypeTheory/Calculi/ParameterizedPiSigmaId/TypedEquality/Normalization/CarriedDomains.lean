module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ProductQuestions

/-!
# Checking against the formation carried by the previous application

Formation is obtained once at the cut. In particular there is no
requirement that after substitution the domain of the next operand
be separately synthesizable as an annotated expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.CarriedDomains

open Mettapedia.TypeTheory.UniverseLevel
open LateArguments

variable {H L : Type} [LevelOrder L] {S : Setting H L} {n m : Nat}
    {Γ : Ctx H m} {σ : Sub H n m} {see : Exposure H n}

abbrev Test (R : Rules H) (Γ : Ctx H m) (σ : Sub H n m) :=
  ∀ x A : ATm H n, IsType R Γ (subst σ A.erase) →
    Option (PLift (Typed R Γ (subst σ x.erase) (subst σ A.erase)))

theorem enter {R : Rules H} {A x : ATm H n} {B : ATm H (n+1)}
    (pi : IsType R Γ (subst σ (ATm.pi A B).erase))
    (ok : Typed R Γ (subst σ x.erase) (subst σ A.erase)) :
    IsType R Γ (subst σ (ATm.inst0 x B).erase) := by
  obtain ⟨v,hv,body⟩ := pi.pi_parts.2
  rw [ATm.erase_inst0, subst_inst0]
  exact ⟨v,hv,body.instantiate ok⟩

variable (wf : CtxFormed S.R Γ) (valid : Exposes S.R Γ σ see)
    (test : Test S.R Γ σ)

def read : (T : ATm H n) → IsType S.R Γ (subst σ T.erase) →
    List (ATm H n) → ATm H n × List (ATm H n)
  | T, _, [] => (T,[])
  | T, formed, x :: xs =>
    match h : see T with
    | none => (T,x::xs)
    | some (A,B) =>
      let pi := (TypeEq.isType (S := S) (valid T A B h formed) wf).2
      match test x A pi.pi_parts.1 with
      | none => (T,x::xs)
      | some ok => read (ATm.inst0 x B) (enter pi ok.down) xs

/-- An extensional specification only. The reader does not have to
decide formation; all its calls supply the required evidence. -/
noncomputable def answer {R : Rules H} (check : Test R Γ σ) (q : Need H n) : Bool := by
  classical
  exact if h : IsType R Γ (subst σ q.2.erase) then (check q.1 q.2 h).isSome else false

theorem on_formed {R : Rules H} (check : Test R Γ σ) (x A : ATm H n)
    (dom : IsType R Γ (subst σ A.erase)) :
    answer check (x,A) = (check x A dom).isSome := by
  simp [answer,dom]

theorem sound {R : Rules H} (check : Test R Γ σ) : Sound R Γ σ (answer check) := by
  intro x A yes
  unfold answer at yes
  split at yes
  · obtain ⟨hit,_⟩ := Option.isSome_iff_exists.mp yes
    exact hit.down
  contradiction

theorem agreement (T : ATm H n) (formed : IsType S.R Γ (subst σ T.erase))
    (xs : List (ATm H n)) :
    read wf valid test T formed xs = advance see (answer test) T xs := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rw [read,advance]
    split
    · rename_i h
      rw [h]
    · rename_i A B h
      have pi := (TypeEq.isType (S := S) (valid T A B h formed) wf).2
      simp only [h,on_formed test x A pi.pi_parts.1]
      cases trial : test x A pi.pi_parts.1 with
      | none => rfl
      | some ok => exact ih _ (enter pi ok.down)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.CarriedDomains
