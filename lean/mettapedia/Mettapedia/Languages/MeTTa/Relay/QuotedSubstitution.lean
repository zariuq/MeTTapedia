module

public import Mettapedia.OSLF.Syntax.QuotedLambda
public import Mettapedia.OSLF.Syntax.OccurrenceSubstitution

/-!
# Passing and splicing code in a lexical Relay builder

Use the intrinsic quoted lambda calculus. For a builder body `K` with
distinguished input `x` and an available value `@p`, ordinary substitution
is `inst (quote K) (quote p)`. Explicitly splicing that input supplies
`inst (quote K) p`. Both build inert syntax. A written activation inside
the body is itself retained syntax.

The count below includes every nested quotation. Its substitution law uses
the free occurrence profile, so a binder contributes no uses of its own
variable to the surrounding inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.MeTTa.Relay.QuotedSubstitution

open Mettapedia.OSLF.Binding
open QuotedLambda Occurrences

variable {Γ Δ : Ctx sig}

def headMarks {s : sig.Srt} : sig.Op s → Nat
  | .quote => 1
  | _ => 0

mutual

/-- Number of quotation constructors, including those beneath binders. -/
def marks : {Γ : Ctx sig} → {s : sig.Srt} → Term sig Γ s → Nat
  | _, _, .var _ => 0
  | _, _, .op o args => headMarks o + marksArgs args

def marksArgs : {as : List (List sig.Srt × sig.Srt)} → {Γ : Ctx sig} → Args sig as Γ → Nat
  | _, _, .nil => 0
  | _, _, .cons head tail => marks head + marksArgs tail

end

@[simp] theorem marks_quote (p : Term sig Γ .term) : marks (quote p) = marks p + 1 := by
  simp [quote, marks, marksArgs, headMarks, Nat.add_comm]

mutual

theorem marks_rename : ∀ {Γ Δ : Ctx sig} (ρ : Ren sig Γ Δ) {s : sig.Srt} (t : Term sig Γ s),
    marks (rename ρ t) = marks t
  | _, _, _, _, .var _ => rfl
  | _, _, ρ, _, .op _ args => by
    simp only [rename, marks, marksArgs_rename ρ args]

theorem marksArgs_rename : ∀ {Γ Δ : Ctx sig} (ρ : Ren sig Γ Δ)
    {as : List (List sig.Srt × sig.Srt)} (args : Args sig as Γ),
    marksArgs (renameArgs ρ args) = marksArgs args
  | _, _, _, _, .nil => rfl
  | _, _, ρ, _, .cons (bs := bs) head tail => by
    simp only [renameArgs, marksArgs, marks_rename (liftRen ρ bs) head, marksArgs_rename ρ tail]

end

private theorem dot_lift_marks (σ : Sub sig Γ Δ) (bs : Ctx sig) (w : Weights (bs ++ Γ)) :
    dot w (fun s v => marks (liftSub σ bs s v)) =
      dot (fun s v => w s (weakenVar bs v)) (fun s v => marks (σ s v)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [dot]
    simp only [liftSub, marks, weaken, marks_rename, Nat.mul_zero, Nat.zero_add]
    exact ih (fun s v => w s (.succ v))

mutual

/-- Each image contributes its marks once per free occurrence of its slot.
The images may be open, share variables and contain further quotations. -/
theorem marks_bind {Γ Δ : Ctx sig} (σ : Sub sig Γ Δ) :
    ∀ {s : sig.Srt} (t : Term sig Γ s),
      marks (bind σ t) = marks t + dot (profile t) (fun s v => marks (σ s v))
  | _, .var v => by
    rw [OSLF.Binding.bind, marks, Nat.zero_add]
    exact (dot_unit (S := sig) (fun s v => marks (σ s v)) v).symm
  | _, .op _ args => by
    rw [OSLF.Binding.bind, marks, marks, marksArgs_bind σ args, Nat.add_assoc]
    rfl

theorem marksArgs_bind {Γ Δ : Ctx sig} (σ : Sub sig Γ Δ) :
    ∀ {as : List (List sig.Srt × sig.Srt)} (args : Args sig as Γ),
      marksArgs (bindArgs σ args) =
        marksArgs args + dot (fun _ v => countVarArgs v args) (fun s v => marks (σ s v))
  | _, .nil => by
    simp only [bindArgs, marksArgs, countVarArgs, dot_zero, Nat.add_zero]
  | _, .cons (bs := bs) head tail => by
    rw [bindArgs, marksArgs, marksArgs, marks_bind (liftSub σ bs) head,
      marksArgs_bind σ tail, dot_lift_marks, Nat.add_add_add_comm]
    exact congrArg (_ + ·) (dot_add (fun _ v => countVar (weakenVar bs v) head)
      (fun _ v => countVarArgs v tail) (fun s v => marks (σ s v))).symm

end

theorem marks_inst (K : Term sig (.term :: Γ) .term) (p : Term sig Γ .term) :
    marks (inst K p) = marks K + holeCount K * marks p := by
  unfold inst
  rw [marks_bind, dot]
  simp only [extend, marks, dot_zero_right, Nat.add_zero]
  rfl

/-- Passing `@p` as a value retains exactly one more mark per use of the
input than splicing `p`. This includes uses beneath lambdas and nested quotes. -/
theorem value_splice_marks (K : Term sig (.term :: Γ) .term) (p : Term sig Γ .term) :
    marks (inst (quote K) (quote p)) = marks (inst (quote K) p) + holeCount K := by
  change marks (quote (inst K (quote p))) = marks (quote (inst K p)) + holeCount K
  simp only [marks_quote, marks_inst, Nat.mul_add, Nat.mul_one]
  omega

/-- The extra marks distinguish the two pieces of syntax for every payload.
Conversely a vacuous builder factors through weakening. -/
theorem value_eq_splice_iff (K : Term sig (.term :: Γ) .term) (p : Term sig Γ .term) :
    inst (quote K) (quote p) = inst (quote K) p ↔ holeCount K = 0 := by
  constructor
  · intro eq
    have h := value_splice_marks K p
    rw [eq] at h
    omega
  · intro unused
    obtain ⟨body, rfl⟩ := (exists_unweaken_iff K).mpr unused
    change quote (inst (weaken body) (quote p)) = quote (inst (weaken body) p)
    rw [inst_weaken, inst_weaken]

/-- Even after an arbitrary ambient substitution, a held result can reach
the spliced result by a finite reduction path exactly for an unused slot. -/
theorem value_reaches_splice_iff (σ : Sub sig Γ Δ)
    (K : Term sig (.term :: Γ) .term) (p : Term sig Γ .term) :
    Relation.ReflTransGen (QuotedLambda.Step Δ)
      (bind σ (inst (quote K) (quote p))) (bind σ (inst (quote K) p)) ↔
      holeCount K = 0 := by
  rw [ContextualLinearSubstitution.bind_inst, ContextualLinearSubstitution.bind_inst,
    bind_quote, bind_quote]
  let K' := bind (liftSub σ [.term]) K
  change Relation.ReflTransGen (QuotedLambda.Step Δ)
    (quote (inst K' (quote (bind σ p)))) (inst (quote K') (bind σ p)) ↔ _
  rw [quote_has_only_its_reflexive_path, eq_comm]
  have count : holeCount K' = holeCount K := holeCount_lift σ K
  exact (value_eq_splice_iff K' (bind σ p)).trans (by rw [count])

/-- The higher-order head is an arbitrary open term. Only the argument
position is supplied by the builder input. -/
theorem application (f p : Term sig Γ .term) :
    inst (quote (app (weaken f) (.var .zero))) (quote p) = quote (app f (quote p)) ∧
    inst (quote (app (weaken f) (.var .zero))) p = quote (app f p) ∧
    quote (app f (quote p)) ≠ quote (app f p) := by
  have plug (a : Term sig Γ .term) :
      inst (quote (app (weaken f) (.var .zero))) a = quote (app f a) := by
    change quote (app (inst (weaken f) a) a) = _
    rw [inst_weaken]
  refine ⟨plug _, plug _, ?_⟩
  rw [← plug, ← plug, Ne, value_eq_splice_iff]
  exact Nat.succ_ne_zero _

/-- Merely writing an activation inside held code leaves that instruction
in place. Even a finite path cannot turn it into the explicit splice. -/
theorem held_activation_cannot_splice (f p : Term sig Γ .term) :
    ¬ Relation.ReflTransGen (QuotedLambda.Step Γ)
      (inst (quote (app (weaken f) (activate (.var .zero)))) (quote p))
      (quote (app f p)) := by
  change ¬ Relation.ReflTransGen (QuotedLambda.Step Γ)
    (quote (app (inst (weaken f) (quote p)) (activate (quote p)))) _
  rw [inst_weaken, quote_has_only_its_reflexive_path]
  intro eq
  have count := congrArg marks eq
  simp only [marks_quote, app, activate, marks, marksArgs, headMarks] at count
  omega

/-! ## Two roles for one input

After unpacking `@body = x`, give occurrences of `x` the newest slot and
occurrences of `body` the next. The remaining variables are lexical captures.
This records the distinction at construction time, before any reduction. -/

def slots (value splice : Term sig Γ .term) : Sub sig (.term :: .term :: Γ) Γ
  | _, .zero => value
  | s, .succ v => extend splice s v

/-- Below any binder prefix the two slots still refer to the same open
payload. The mark surrounds its weakening only at the value occurrence. -/
theorem slots_under_binders (bs : Ctx sig) (p : Term sig Γ .term) :
    let shifted := rename (fun _ v => weakenVar bs v) p
    let σ := liftSub (slots (quote p) p) bs
    σ .term (weakenVar bs .zero) = quote shifted ∧
    σ .term (weakenVar bs (.succ .zero)) = shifted := by
  dsimp only
  rw [liftSub_weakenVar, liftSub_weakenVar]
  exact ⟨rfl, rfl⟩

/-- Substituting for the lexical captures before building gives the same
syntax as substituting afterwards. Both roles share the very same payload. -/
theorem bind_mixed (σ : Sub sig Γ Δ) (K : Term sig (.term :: .term :: Γ) .term)
    (p : Term sig Γ .term) :
    bind σ (bind (slots (quote p) p) (quote K)) =
      bind (slots (quote (bind σ p)) (bind σ p))
        (bind (liftSub σ [.term, .term]) (quote K)) := by
  rw [bind_comp, bind_comp]
  congr 1
  funext s v
  cases v with
  | zero => exact bind_quote σ p
  | succ v =>
    cases v with
    | zero => rfl
    | succ w =>
      change σ s w = bind (slots (quote (bind σ p)) (bind σ p)) (weaken (weaken (σ s w)))
      simp only [weaken, bind_rename, slots, extend, bind_id]

/-- A simultaneous fill can be factored in either order. Supplying the
splice first fixes the value slot. Supplying the value first weakens it
past the splice slot so that a later splice cannot rewrite the value. -/
theorem fill_orders (K : Term sig (.term :: .term :: Γ) .term) (a b : Term sig Γ .term) :
    bind (slots a b) (quote K) =
      inst (quote (bind (liftSub (extend b) [.term]) K)) a ∧
    bind (slots a b) (quote K) = inst (quote (inst K (weaken a))) b := by
  rw [bind_quote]
  constructor
  · change quote (bind (slots a b) K) =
      quote (bind (extend a) (bind (liftSub (extend b) [.term]) K))
    rw [bind_comp]
    congr 2
    funext s v
    cases v with
    | zero => rfl
    | succ w =>
      change slots a b s (.succ w) = inst (weaken (extend b s w)) a
      exact (inst_weaken (extend b s w) a).symm
  · change quote (bind (slots a b) K) = quote (bind (extend b) (bind (extend (weaken a)) K))
    rw [bind_comp]
    congr 2
    funext s v
    cases v with
    | zero => exact (inst_weaken a b).symm
    | succ w => rfl

/-- Supplying the payload to both slots is correct exactly when there are
no value uses. Supplying the marked value to both slots is correct exactly
when there are no splices. The payload may itself be quoted. -/
theorem mixed_eq_iff (K : Term sig (.term :: .term :: Γ) .term) (p : Term sig Γ .term) :
    (bind (slots (quote p) p) (quote K) = bind (slots p p) (quote K) ↔ holeCount K = 0) ∧
    (bind (slots (quote p) (quote p)) (quote K) = bind (slots (quote p) p) (quote K) ↔
      countVar (.succ .zero) K = 0) := by
  constructor
  · rw [(fill_orders K (quote p) p).1, (fill_orders K p p).1,
      value_eq_splice_iff, holeCount_lift]
  · rw [(fill_orders K (quote p) (quote p)).2, (fill_orders K (quote p) p).2,
      value_eq_splice_iff, holeCount, count_inst]
    rw [countVar_zero_of_weaken, Nat.mul_zero, Nat.add_zero]

/-- The builder `@(λf. f x body)` binds its head. Both occurrences of
an open payload must move past that binder. -/
def underLambda {Γ : Ctx sig} : Term sig (.term :: .term :: Γ) .term :=
  lam (app (app (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero))))

theorem underLambda_separates (p : Term sig Γ .term) :
    bind (slots (quote p) p) (quote underLambda) =
      quote (lam (app (app (.var .zero) (quote (weaken p))) (weaken p))) ∧
    bind (slots (quote p) p) (quote underLambda) ≠ bind (slots p p) (quote underLambda) ∧
    bind (slots (quote p) p) (quote underLambda) ≠
      bind (slots (quote p) (quote p)) (quote underLambda) := by
  obtain ⟨erase, keep⟩ := mixed_eq_iff underLambda p
  refine ⟨rfl, mt erase.mp ?_, Ne.symm (mt keep.mp ?_)⟩ <;> exact Nat.one_ne_zero

end Mettapedia.Languages.MeTTa.Relay.QuotedSubstitution
