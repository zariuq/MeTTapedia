module

public import Mettapedia.GSLT.Compilation.Correctness.RawPatterns
public import Mettapedia.OSLF.Syntax.PatternAsBindingSignature

/-!
# Writing back turns the signature's substitution into the checker's

The authored rule checker computes its explicit-substitution side condition with `instantiateBVarAt`, the de
Bruijn substitution that lifts the replacement under binders and lowers the positions above the substituted one.
In the signature of raw patterns that substitution is plugging, the signature's `bind` at `extend`. This module
proves that writing back turns one into the other, for object syntax:

* a renaming that shifts the positions at and above a cutoff becomes `liftBVars` (`untranslate_rename_shift`);
* a substitution characterized pointwise by `instantiateBVarAt` (`InstAt`) becomes `instantiateBVarAt` on the
  whole term (`untranslate_bind_inst`); plugging is the case at depth zero (`untranslate_bind_extend`);
* weakening becomes `liftBVars 0 1` (`untranslate_weaken`), and the checker's elimination of an unused binder,
  `dropBVar?`, succeeds exactly on patterns lifted by one (`dropBVar?_eq_some_iff`).

The statements follow OSLF's presentation of all patterns as a binding signature (`PatternPresentation`), whose
pattern-level lemmas `liftBVars_liftBVars` and `liftBVars_instantiateBVarAt_bvar` are reused here. The
difference is the carrier: here the terms are the junk-free object syntax of authored judgments, two-sorted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RawPatterns

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList instantiateBVarAt instantiateBVar dropBVarAt?
  dropBVar? lowerBVars? lowerBVarsList? lowerBVars?_eq_some_iff)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.PatternPresentation (liftBVars_liftBVars liftBVars_instantiateBVarAt_bvar)

/-! ## Renamings that shift -/

/-- A renaming **shifts at cutoff `c` by `k`**: positions at or above `c` move up by `k`, the others stay. -/
def ShiftsAtBy {Γ Δ : Ctx signature} (ρ : Ren (Sig objects) Γ Δ) (c k : Nat) : Prop :=
  ∀ (s : Kind) (v : Var Γ s), varIndex (ρ s v) = if c ≤ varIndex v then varIndex v + k else varIndex v

theorem shiftsAtBy_succ {Γ : Ctx signature} {t : Kind} :
    ShiftsAtBy (fun _ v => Var.succ (Γ := Γ) (t := t) v) 0 1 := by
  intro s v
  simp [varIndex]

theorem shiftsAtBy_liftRen {Γ Δ : Ctx signature} {ρ : Ren (Sig objects) Γ Δ} {c k : Nat}
    (shifts : ShiftsAtBy ρ c k) : ∀ (binders : List Kind), ShiftsAtBy (liftRen ρ binders) (c + binders.length) k
  | [] => by exact shifts
  | _ :: binders => by
      intro s v
      cases v with
      | zero => simp [liftRen, varIndex]
      | succ w =>
          have inner := shiftsAtBy_liftRen shifts binders s w
          show varIndex (liftRen ρ binders s w) + 1 =
            if c + (binders.length + 1) ≤ varIndex w + 1 then varIndex w + 1 + k else varIndex w + 1
          rw [inner]
          by_cases above : c + binders.length ≤ varIndex w
          · rw [ite_eq_left above, ite_eq_left (show c + (binders.length + 1) ≤ varIndex w + 1 by omega)]
            omega
          · rw [ite_eq_right above, ite_eq_right (show ¬ c + (binders.length + 1) ≤ varIndex w + 1 by omega)]

/-- Lifting what is written at a sort. -/
def liftWritten (c k : Nat) : (s : Kind) → Written s → Written s
  | .pattern, pattern => liftBVars c k pattern
  | .list, patterns => patterns.map (liftBVars c k)

mutual

/-- **Writing back turns a shifting renaming into `liftBVars`.** -/
theorem untranslate_rename_shift : ∀ {Γ Δ : Ctx signature} {s : Kind} (ρ : Ren (Sig objects) Γ Δ) (c k : Nat),
    ShiftsAtBy ρ c k → (term : Term (Sig objects) Γ s) →
      untranslate noWritten (rename ρ term) = liftWritten c k s (untranslate noWritten term)
  | _, _, s, ρ, c, k, shifts, .var v => by
      change untranslate noWritten (Term.var (ρ s v)) = _
      rw [untranslate.eq_1, untranslate.eq_1]
      cases s with
      | pattern =>
          change Pattern.bvar (varIndex (ρ _ v)) = liftBVars c k (Pattern.bvar (varIndex v))
          rw [shifts]
          simp only [liftBVars, ge_iff_le]
          split <;> rfl
      | list => rfl
  | _, _, _, ρ, c, k, shifts, .op (.inl operator) children => by
      change untranslate noWritten (Term.op (.inl operator) (renameArgs ρ children)) = _
      rw [untranslate.eq_2, untranslate.eq_2]
      exact untranslateNode_rename_shift ρ c k shifts operator children
  | _, _, _, _, _, _, _, .op (.inr (.mk name)) _ => name.elim
termination_by _ _ _ _ _ _ _ term => sizeOf term
decreasing_by simp_wf

theorem untranslateNode_rename_shift : ∀ {Γ Δ : Ctx signature} {s : Kind} (ρ : Ren (Sig objects) Γ Δ)
    (c k : Nat), ShiftsAtBy ρ c k → (operator : Op s) →
      (children : Args (Sig objects) (signature.arity operator) Γ) →
        untranslateNode noWritten operator (renameArgs ρ children) =
          liftWritten c k s (untranslateNode noWritten operator children)
  | _, _, _, ρ, c, k, shifts, .apply label, .cons children .nil => by
      change untranslateNode noWritten (.apply label) (.cons (rename (liftRen ρ []) children) .nil) = _
      rw [untranslateNode.eq_1, untranslateNode.eq_1,
        untranslate_rename_shift (liftRen ρ []) c k (by simpa using shiftsAtBy_liftRen shifts []) children]
      simp [liftWritten, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map]
  | _, _, _, ρ, c, k, shifts, .lambda, .cons body .nil => by
      change untranslateNode noWritten .lambda (.cons (rename (liftRen ρ [.pattern]) body) .nil) = _
      rw [untranslateNode.eq_2, untranslateNode.eq_2,
        untranslate_rename_shift (liftRen ρ [.pattern]) (c + 1) k
          (by simpa using shiftsAtBy_liftRen shifts [.pattern]) body]
      simp [liftWritten, liftBVars]
  | _, _, _, ρ, c, k, shifts, .multiLambda count, .cons body .nil => by
      change untranslateNode noWritten (.multiLambda count)
        (.cons (rename (liftRen ρ (List.replicate count .pattern)) body) .nil) = _
      rw [untranslateNode.eq_3, untranslateNode.eq_3,
        untranslate_rename_shift (liftRen ρ (List.replicate count .pattern)) (c + count) k
          (by simpa using shiftsAtBy_liftRen shifts (List.replicate count .pattern)) body]
      simp [liftWritten, liftBVars]
  | _, _, _, ρ, c, k, shifts, .subst, .cons body (.cons replacement .nil) => by
      change untranslateNode noWritten .subst
        (.cons (rename (liftRen ρ [.pattern]) body) (.cons (rename (liftRen ρ []) replacement) .nil)) = _
      rw [untranslateNode.eq_4, untranslateNode.eq_4,
        untranslate_rename_shift (liftRen ρ [.pattern]) (c + 1) k
          (by simpa using shiftsAtBy_liftRen shifts [.pattern]) body,
        untranslate_rename_shift (liftRen ρ []) c k (by simpa using shiftsAtBy_liftRen shifts []) replacement]
      simp [liftWritten, liftBVars]
  | _, _, _, ρ, c, k, shifts, .collection kind, .cons children .nil => by
      change untranslateNode noWritten (.collection kind) (.cons (rename (liftRen ρ []) children) .nil) = _
      rw [untranslateNode.eq_5, untranslateNode.eq_5,
        untranslate_rename_shift (liftRen ρ []) c k (by simpa using shiftsAtBy_liftRen shifts []) children]
      simp [liftWritten, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map]
  | _, _, _, _, _, _, _, .nil, .nil => by
      change untranslateNode noWritten .nil .nil = _
      rw [untranslateNode.eq_6, untranslateNode.eq_6]
      rfl
  | _, _, _, ρ, c, k, shifts, .cons, .cons head (.cons tail .nil) => by
      change untranslateNode noWritten .cons
        (.cons (rename (liftRen ρ []) head) (.cons (rename (liftRen ρ []) tail) .nil)) = _
      rw [untranslateNode.eq_7, untranslateNode.eq_7,
        untranslate_rename_shift (liftRen ρ []) c k (by simpa using shiftsAtBy_liftRen shifts []) head,
        untranslate_rename_shift (liftRen ρ []) c k (by simpa using shiftsAtBy_liftRen shifts []) tail]
      rfl
termination_by _ _ _ _ _ _ _ _ children => sizeOf children
decreasing_by all_goals first | exact sizeOf_lt_cons _ _ | exact sizeOf_lt_cons_cons _ _ _

end

/-! ## Substitutions characterized by the checker's substitution -/

/-- Substituting at a depth, at a sort. -/
def instWritten (c : Nat) (replacement : Pattern) : (s : Kind) → Written s → Written s
  | .pattern, pattern => instantiateBVarAt c replacement pattern
  | .list, patterns => patterns.map (instantiateBVarAt c replacement)

/-- A substitution **instantiates at depth `c` with `R`** when each variable is sent where the checker's
substitution sends its position. -/
def InstAt {Γ Δ : Ctx signature} (σ : Sub (Sig objects) Γ Δ) (c : Nat) (replacement : Pattern) : Prop :=
  ∀ (s : Kind) (v : Var Γ s),
    untranslate noWritten (σ s v) = instWritten c replacement s (writeVar s v)

theorem instAt_liftSub {Γ Δ : Ctx signature} {σ : Sub (Sig objects) Γ Δ} {c : Nat} {replacement : Pattern}
    (inst : InstAt σ c replacement) : ∀ (binders : List Kind), InstAt (liftSub σ binders) (c + binders.length) replacement
  | [] => by exact inst
  | head :: binders => by
      intro s v
      cases v with
      | zero =>
          change untranslate noWritten (Term.var Var.zero) = _
          rw [untranslate.eq_1]
          cases head with
          | pattern =>
              change Pattern.bvar 0 = instantiateBVarAt (c + (binders.length + 1)) replacement (Pattern.bvar 0)
              simp only [instantiateBVarAt]
              rw [ite_eq_left (show (0 : Nat) < c + (binders.length + 1) by omega)]
          | list => rfl
      | succ w =>
          have inner := instAt_liftSub inst binders s w
          change untranslate noWritten (weaken (liftSub σ binders s w)) = _
          rw [weaken, untranslate_rename_shift _ 0 1 shiftsAtBy_succ, inner]
          cases s with
          | pattern =>
              change liftBVars 0 1 (instantiateBVarAt (c + binders.length) replacement (Pattern.bvar (varIndex w))) =
                instantiateBVarAt (c + (binders.length + 1)) replacement (Pattern.bvar (varIndex w + 1))
              rw [show c + (binders.length + 1) = (c + binders.length) + 1 by omega]
              exact liftBVars_instantiateBVarAt_bvar replacement (c + binders.length) (varIndex w)
          | list => rfl

mutual

/-- **Writing back turns the signature's substitution into the checker's.** -/
theorem untranslate_bind_inst : ∀ {Γ Δ : Ctx signature} {s : Kind} (σ : Sub (Sig objects) Γ Δ) (c : Nat)
    (replacement : Pattern), InstAt σ c replacement → (term : Term (Sig objects) Γ s) →
      untranslate noWritten (bind σ term) = instWritten c replacement s (untranslate noWritten term)
  | _, _, s, σ, _, _, inst, .var v => by
      change untranslate noWritten (σ s v) = _
      rw [inst s v, untranslate.eq_1]
  | _, _, _, σ, c, replacement, inst, .op (.inl operator) children => by
      change untranslate noWritten (Term.op (.inl operator) (bindArgs σ children)) = _
      rw [untranslate.eq_2, untranslate.eq_2]
      exact untranslateNode_bind_inst σ c replacement inst operator children
  | _, _, _, _, _, _, _, .op (.inr (.mk name)) _ => name.elim
termination_by _ _ _ _ _ _ _ term => sizeOf term
decreasing_by simp_wf

theorem untranslateNode_bind_inst : ∀ {Γ Δ : Ctx signature} {s : Kind} (σ : Sub (Sig objects) Γ Δ) (c : Nat)
    (replacement : Pattern), InstAt σ c replacement → (operator : Op s) →
      (children : Args (Sig objects) (signature.arity operator) Γ) →
        untranslateNode noWritten operator (bindArgs σ children) =
          instWritten c replacement s (untranslateNode noWritten operator children)
  | _, _, _, σ, c, replacement, inst, .apply label, .cons children .nil => by
      change untranslateNode noWritten (.apply label) (.cons (bind (liftSub σ []) children) .nil) = _
      rw [untranslateNode.eq_1, untranslateNode.eq_1,
        untranslate_bind_inst (liftSub σ []) c replacement (by simpa using instAt_liftSub inst []) children]
      simp [instWritten, instantiateBVarAt]
  | _, _, _, σ, c, replacement, inst, .lambda, .cons body .nil => by
      change untranslateNode noWritten .lambda (.cons (bind (liftSub σ [.pattern]) body) .nil) = _
      rw [untranslateNode.eq_2, untranslateNode.eq_2,
        untranslate_bind_inst (liftSub σ [.pattern]) (c + 1) replacement
          (by simpa using instAt_liftSub inst [.pattern]) body]
      simp [instWritten, instantiateBVarAt]
  | _, _, _, σ, c, replacement, inst, .multiLambda count, .cons body .nil => by
      change untranslateNode noWritten (.multiLambda count)
        (.cons (bind (liftSub σ (List.replicate count .pattern)) body) .nil) = _
      rw [untranslateNode.eq_3, untranslateNode.eq_3,
        untranslate_bind_inst (liftSub σ (List.replicate count .pattern)) (c + count) replacement
          (by simpa using instAt_liftSub inst (List.replicate count .pattern)) body]
      simp [instWritten, instantiateBVarAt]
  | _, _, _, σ, c, replacement, inst, .subst, .cons body (.cons nested .nil) => by
      change untranslateNode noWritten .subst
        (.cons (bind (liftSub σ [.pattern]) body) (.cons (bind (liftSub σ []) nested) .nil)) = _
      rw [untranslateNode.eq_4, untranslateNode.eq_4,
        untranslate_bind_inst (liftSub σ [.pattern]) (c + 1) replacement
          (by simpa using instAt_liftSub inst [.pattern]) body,
        untranslate_bind_inst (liftSub σ []) c replacement (by simpa using instAt_liftSub inst []) nested]
      simp [instWritten, instantiateBVarAt]
  | _, _, _, σ, c, replacement, inst, .collection kind, .cons children .nil => by
      change untranslateNode noWritten (.collection kind) (.cons (bind (liftSub σ []) children) .nil) = _
      rw [untranslateNode.eq_5, untranslateNode.eq_5,
        untranslate_bind_inst (liftSub σ []) c replacement (by simpa using instAt_liftSub inst []) children]
      simp [instWritten, instantiateBVarAt]
  | _, _, _, _, _, _, _, .nil, .nil => by
      change untranslateNode noWritten .nil .nil = _
      rw [untranslateNode.eq_6, untranslateNode.eq_6]
      rfl
  | _, _, _, σ, c, replacement, inst, .cons, .cons head (.cons tail .nil) => by
      change untranslateNode noWritten .cons
        (.cons (bind (liftSub σ []) head) (.cons (bind (liftSub σ []) tail) .nil)) = _
      rw [untranslateNode.eq_7, untranslateNode.eq_7,
        untranslate_bind_inst (liftSub σ []) c replacement (by simpa using instAt_liftSub inst []) head,
        untranslate_bind_inst (liftSub σ []) c replacement (by simpa using instAt_liftSub inst []) tail]
      rfl
termination_by _ _ _ _ _ _ _ _ children => sizeOf children
decreasing_by all_goals first | exact sizeOf_lt_cons _ _ | exact sizeOf_lt_cons_cons _ _ _

end

/-- **Plugging, written back, is the checker's binder-eliminating substitution**: the side condition
`explicitSubstitution` asks exactly this of its body, replacement and result arguments. -/
theorem untranslate_bind_extend {Γ : Ctx signature} (replacement : Term (Sig objects) Γ .pattern)
    (body : Term (Sig objects) (.pattern :: Γ) .pattern) :
    untranslate noWritten (bind (extend replacement) body) =
      instantiateBVar (untranslate noWritten replacement) (untranslate noWritten body) := by
  refine untranslate_bind_inst (s := .pattern) (extend replacement) 0 (untranslate noWritten replacement) ?_ body
  intro s v
  cases v with
  | zero =>
      change untranslate noWritten replacement = instantiateBVarAt 0 _ (Pattern.bvar 0)
      simp [instantiateBVarAt, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
  | succ w =>
      change untranslate noWritten (Term.var w) = _
      rw [untranslate.eq_1]
      cases s with
      | pattern =>
          change Pattern.bvar (varIndex w) = instantiateBVarAt 0 _ (Pattern.bvar (varIndex w + 1))
          simp [instantiateBVarAt]
      | list => rfl

/-- **Weakening, written back, lifts every position by one.** -/
theorem untranslate_weaken {Γ : Ctx signature} (body : Term (Sig objects) Γ .pattern) :
    untranslate noWritten (weaken (t := Kind.pattern) body) = liftBVars 0 1 (untranslate noWritten body) :=
  untranslate_rename_shift (s := .pattern) _ 0 1 shiftsAtBy_succ body

/-! ## Eliminating an unused binder -/

mutual

/-- **Eliminating an unused binder is lowering by one**, at every cutoff. -/
theorem dropBVarAt?_eq_lowerBVars? : ∀ (cutoff : Nat) (pattern : Pattern),
    dropBVarAt? cutoff pattern = lowerBVars? cutoff 1 pattern
  | cutoff, .bvar index => by
      simp only [dropBVarAt?, lowerBVars?]
      by_cases below : index < cutoff
      · rw [ite_eq_left below, ite_eq_left below]
      · rw [ite_eq_right below, ite_eq_right below]
        by_cases equal : index = cutoff
        · rw [ite_eq_left equal, ite_eq_left (show index < cutoff + 1 by omega)]
        · rw [ite_eq_right equal, ite_eq_right (show ¬ index < cutoff + 1 by omega)]
  | _, .fvar _ => by simp only [dropBVarAt?, lowerBVars?]
  | cutoff, .apply _ arguments => by
      simp only [dropBVarAt?, lowerBVars?, mapM_dropBVarAt?_eq_lowerBVarsList? cutoff arguments]
      cases lowerBVarsList? cutoff 1 arguments <;> rfl
  | cutoff, .lambda _ body => by
      simp only [dropBVarAt?, lowerBVars?, dropBVarAt?_eq_lowerBVars? (cutoff + 1) body]
      cases lowerBVars? (cutoff + 1) 1 body <;> rfl
  | cutoff, .multiLambda arity _ body => by
      simp only [dropBVarAt?, lowerBVars?, dropBVarAt?_eq_lowerBVars? (cutoff + arity) body]
      cases lowerBVars? (cutoff + arity) 1 body <;> rfl
  | cutoff, .subst body replacement => by
      simp only [dropBVarAt?, lowerBVars?, dropBVarAt?_eq_lowerBVars? (cutoff + 1) body,
        dropBVarAt?_eq_lowerBVars? cutoff replacement]
      cases lowerBVars? (cutoff + 1) 1 body <;> cases lowerBVars? cutoff 1 replacement <;> rfl
  | cutoff, .collection _ elements _ => by
      simp only [dropBVarAt?, lowerBVars?, mapM_dropBVarAt?_eq_lowerBVarsList? cutoff elements]
      cases lowerBVarsList? cutoff 1 elements <;> rfl

theorem mapM_dropBVarAt?_eq_lowerBVarsList? : ∀ (cutoff : Nat) (patterns : List Pattern),
    patterns.mapM (dropBVarAt? cutoff) = lowerBVarsList? cutoff 1 patterns
  | _, [] => rfl
  | cutoff, pattern :: patterns => by
      rw [List.mapM_cons, dropBVarAt?_eq_lowerBVars? cutoff pattern,
        mapM_dropBVarAt?_eq_lowerBVarsList? cutoff patterns]
      simp only [lowerBVarsList?]
      cases lowerBVars? cutoff 1 pattern <;> cases lowerBVarsList? cutoff 1 patterns <;> rfl

end

/-- **The checker's unused-binder elimination succeeds exactly on patterns lifted by one**, and then returns the
pattern before lifting. -/
theorem dropBVar?_eq_some_iff {body result : Pattern} :
    dropBVar? body = some result ↔ liftBVars 0 1 result = body := by
  rw [dropBVar?, dropBVarAt?_eq_lowerBVars?]
  exact lowerBVars?_eq_some_iff

#print axioms untranslate_bind_extend
#print axioms untranslate_weaken
#print axioms dropBVar?_eq_some_iff

end Mettapedia.GSLT.Compilation.Correctness.RawPatterns
