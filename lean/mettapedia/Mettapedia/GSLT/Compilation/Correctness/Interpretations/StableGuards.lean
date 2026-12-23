module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PositiveImages

/-!
# Structural premises under every substitution

A guard tests its operands after the caller has supplied all arguments.
There are two distinct questions. Does evaluation consume a binder, and
is the resulting test true for every assignment? The first test justifies
reading a guard as an ordinary open goal. The second justifies discharging
that goal in an interpretation. A variable in an inequality can pass the
first test and fail the second.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Guard

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {m n : Nat} {ds : Signature}

def fixedHead : Term m → Bool
  | .var _ | .lam _ => false
  | _ => true

def literal : {m : Nat} → Term m → Bool
  | _, .app f x => fixedHead f && literal f && literal x
  | _, .lam b => literal b
  | _, _ => true

theorem literal_operand (t : Term m) (ok : literal t) (σ : Assignment m n) :
    operand σ t = subst σ t := by
  induction t generalizing n with
  | app f x left right =>
    obtain ⟨⟨rigid,fl⟩,xl⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    rw [operand,left fl,right xl]
    cases f <;> first | rfl | cases rigid
  | lam b body => rw [operand,body ok]; rfl
  | _ => rfl

def unaltered : Goal ds m → Bool
  | .absent _ y => literal y.value
  | .apart _ x y => literal x && literal y
  | _ => true

theorem unaltered_at {g : Goal ds m} (ok : unaltered g) (σ : Assignment m n) :
    instanceAt σ g = g.atSub σ := by
  cases g with
  | absent x y => simp only [instanceAt,literal_operand _ ok,Goal.atSub,Endpoint.atSub]
  | apart a x y =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    simp only [instanceAt,literal_operand _ l,literal_operand _ r,Goal.atSub]
  | _ => rfl

private theorem fixed {t : Term m} (empty : t.support = ∅) (σ τ : Assignment m n) :
    subst σ t = subst τ t := by
  apply (subst_eq_iff_agree_freeVariables t σ τ).mpr
  intro i used
  have inside := (Tm.mem_support t i).mpr used
  rw [empty] at inside
  contradiction

theorem distinct {x y : Term m} (left : x.support = ∅) (right : y.support = ∅)
    (ne : x ≠ y) (σ : Assignment m n) : subst σ x ≠ subst σ y := by
  intro same
  let back : Assignment n m := fun _ => .const .anonymous
  have erased := congrArg (subst back) same
  rw [subst_comp,subst_comp,fixed left _ ids,fixed right _ ids,subst_ids,subst_ids] at erased
  exact ne erased

theorem spelling {x : Term m} (empty : x.support = ∅) (σ : Assignment m n) :
    words (subst σ x) = words x := by
  let more : Ren n (m+1) := fun _ => 0
  rw [← words_rename _ more,rename_subst,fixed empty _ (renSub wk),subst_renSub,words_rename]

def fixedTest : Goal ds m → Bool
  | .apart _ x y => decide (x.support = ∅ ∧ y.support = ∅ ∧ x ≠ y)
  | .absent ⟨_, .const (.str .anonymous name)⟩ y =>
    decide (y.value.support = ∅) && (nominalName? name).any (fun x => !(words y.value).contains x)
  | _ => false

theorem fixedTest_at {g : Goal ds m} (ok : fixedTest g) (Γ : Context n)
    (hs : List (Call ds n)) (σ : Assignment m n) :
    separated ⟨_,Γ,hs,g.atSub σ⟩ := by
  unfold fixedTest at ok
  split at ok
  · obtain ⟨x,y,different⟩ := of_decide_eq_true ok
    exact decide_eq_true (distinct x y different σ)
  · obtain ⟨empty,h⟩ := Bool.and_eq_true_iff.mp ok
    simpa only [Goal.atSub,Endpoint.atSub,subst,separated,spelling (of_decide_eq_true empty)] using h
  · contradiction

/-- A formal name can be instantiated by the very constant against
which it was compared. -/
theorem variable_may_coincide (ty : Term 1) (c : DeclName) (Γ : Context n)
    (hs : List (Call ds n)) :
    let q : Goal ds 1 := .apart ty (.var 0) (.const c)
    unaltered q ∧ ¬ fixedTest q ∧
      ¬ separated ⟨_,Γ,hs,instanceAt (fun _ => .const c) q⟩ := by
  simp [unaltered,literal,fixedTest,Tm.support,separated,instanceAt,operand,subst]

#print axioms fixedTest_at
#print axioms variable_may_coincide

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Guard
