module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSubstitution

/-!
# When literal syntax survives closing a context

A substitution can replace a hypothesis by different presentations of
the same value. Literal syntax must distinguish them. For the native
grammar (including the written domains of binders), the exact criterion
for independence from the surrounding substitution is a fresh scope
check. Just two substitutions, differing only by beta expansion, suffice
to detect any failure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.NativeSyntax

variable {Head : Type} {n : Nat}

private theorem shift_injective : Function.Injective (renameRaw Nat.succ (Head := Head)) := by
  intro l r e
  have undo := congrArg (renameRaw Nat.pred) e
  simpa only [renameRaw_comp, Nat.pred_succ, show (fun i : Nat => i) = id from rfl,
    renameRaw_id] using undo

private theorem lift_agree_iff {σ τ : Nat → Raw Head}
    (h : ∀ i, σ i = τ i ↔ i < n) :
    ∀ i, liftSubRaw σ i = liftSubRaw τ i ↔ i < n + 1 := by
  intro i
  cases i with
  | zero => simp [liftSubRaw]
  | succ i =>
    simp only [liftSubRaw, shift_injective.eq_iff, h, Nat.succ_lt_succ_iff]

/-- If two fillers agree precisely on the local slots, comparing their
results recovers *exactly* the terms using at most those slots. -/
theorem equal_fillings_iff (t : Raw Head) (σ τ : Nat → Raw Head)
    (agree : ∀ i, σ i = τ i ↔ i < n) :
    substRaw σ t = substRaw τ t ↔ checkScope n t = true := by
  induction t generalizing n σ τ with
  | var i => simp [substRaw, checkScope, agree]
  | const _ | head _ => simp [substRaw, checkScope]
  | pi _ _ l r | sigma _ _ l r | lamTyped _ _ l r =>
    simp only [substRaw, checkScope, Raw.pi.injEq, Raw.sigma.injEq, Raw.lamTyped.injEq,
      l σ τ agree, r _ _ (lift_agree_iff agree), Bool.and_eq_true]
  | app _ _ l r | pair _ _ l r =>
    simp only [substRaw, checkScope, Raw.app.injEq, Raw.pair.injEq,
      l σ τ agree, r σ τ agree, Bool.and_eq_true]
  | id _ _ _ a l r =>
    simp only [substRaw, checkScope, Raw.id.injEq, a σ τ agree,
      l σ τ agree, r σ τ agree, Bool.and_eq_true, and_assoc]
  | lamBare _ b =>
    simp only [substRaw, checkScope, Raw.lamBare.injEq, b _ _ (lift_agree_iff agree)]
  | fst _ b | snd _ b | refl _ b =>
    simp only [substRaw, checkScope, Raw.fst.injEq, Raw.snd.injEq, Raw.refl.injEq, b σ τ agree]

/-- Exact, including the converse: it suffices to try inserting an
identity redex at every external variable. -/
theorem invariant_iff_closed (t : Raw Head) :
    (∀ σ, substRaw σ t = t) ↔ checkScope 0 t = true := by
  constructor
  · intro h
    let l : Nat → Raw Head := fun i => .var i
    let r : Nat → Raw Head := fun i => .app (.lamBare (.var 0)) (.var i)
    exact (equal_fillings_iff t l r (n := 0) (by simp [l, r])).mp ((h l).trans (h r).symm)
  · intro hscope σ
    obtain ⟨closed, read⟩ := scoped_iff_decoded.mp hscope
    rw [← encode_decode read, ← encode_subst ATm.ids σ (fun i => Fin.elim0 i), ATm.subst_ids]

/-- For *any* two literally different closed inputs, a single-slot
template is insensitive to their difference precisely if it is closed. -/
theorem one_slot_iff (body : ATm Head 1) (a b : ATm Head 0) (hne : a ≠ b) :
    ATm.inst0 a body = ATm.inst0 b body ↔ checkScope 0 (encode body) = true := by
  have act (x : ATm Head 0) :
      encode (ATm.inst0 x body) = substRaw (fun _ => encode x) (encode body) := by
    refine encode_subst (ATm.subst0 x) _ ?_ body
    intro i
    have unique : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    subst i
    rfl
  rw [← encode_injective.eq_iff, act, act]
  exact equal_fillings_iff _ _ _ (by simp [encode_injective.eq_iff, hne])

private theorem not_right_subterm (t : Raw Head) : ∀ f, Raw.app f t ≠ t := by
  induction t with
  | app f t _ ih =>
    intro g eq
    exact ih f (Raw.app.inj eq).2
  | _ => intro g eq; cases eq

/-- Literal preservation of all single-step equivalents is already
decided by the beta rule alone. No condition on the rule package's
head equality, or on its other reductions, is necessary. -/
theorem step_invariance_iff_closed (root : RootComputation Head) (eq : Head → Head → Prop)
    (domain argument : ATm Head 0) (template : ATm Head 1) :
    (∀ a b : ATm Head 0, ATm.Step root eq a b →
        ATm.inst0 a template = ATm.inst0 b template) ↔
      checkScope 0 (encode template) = true := by
  constructor
  · intro inv
    let redex : ATm Head 0 := .app (.lamTyped domain (.var 0)) argument
    have neq : redex ≠ argument := by
      intro e
      exact not_right_subterm (encode argument) _ (congrArg encode e)
    exact (one_slot_iff template _ _ neq).mp
      (inv redex argument (.betaTyped domain (.var 0) argument))
  · intro independent a b _
    by_cases same : a = b
    · rw [same]
    exact (one_slot_iff template a b same).mpr independent

theorem under_inner_binder :
    checkScope 0 (.lamTyped (.head 1) (.var 0) : Raw Nat) = true ∧
    checkScope 0 (.lamTyped (.head 1) (.var 1) : Raw Nat) = false ∧
    checkScope 0 (.lamTyped (.var 0) (.var 0) : Raw Nat) = false := by
  decide

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.NativeSyntax
