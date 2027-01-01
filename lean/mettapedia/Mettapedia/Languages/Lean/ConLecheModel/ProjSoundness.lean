module

public import Mettapedia.Languages.Lean.ConLecheModel.BlockSoundness

/-!
# Soundness of the projection rules

The projection rules read a constructor's type literally: projDF walks it over the parameters and
the earlier projections, projBeta over the constructor's arguments. This module reads such a walk
in a model, then proves each projection rule sound from the premises of its constructor, its
judgments read as holding (`SModel.Holds`), in a model with the projection laws.

* **The literal walk** (`walk_eq`, `walk_final`): a walk of a type `∀ Δ, B` instantiated at
  levels `ls`, over arguments `args`, is at each step the type with the first arguments
  substituted for its first binders (`Expr.substArgs`). Each step's domain is the telescope's
  domain with the earlier arguments substituted, and its body the rest of the telescope, with
  those arguments substituted one binder up (`substArgsAt`). Only the syntax is compared: two
  products with equal values need not have equal domains in the set semantics, where a product
  into propositions is a truth value.
* **A walk read in a model** (`evalS_substArgs`, `evalS_walk_dom`): a step's domain is the
  telescope's domain at the values of the earlier arguments.
* **The guard step** (`hasLooseBVar_walk_body`): a step's body has the bound variable of its
  binder exactly when the rest of the telescope after that binder has it.
* **The telescope of a declared type** (`SModel.standsFor_of_holds`): projDF asks that the type
  former's declared type is written as a telescope over a sort or is equal to one at the use's
  levels; read in a model, both say that the type stands for the telescope (`StandsFor`).
* **The rules** (`SModel.holds_projDF`, `SModel.holds_projBeta`, `SModel.holds_structEta`).
* **Soundness of the specification with its extensions** (`SModel.holds_ext`): every judgment,
  the extensions on, holds in every model of a closed environment with the projection laws
  (`ProjLaws`), each rule by its lemma. Consistency follows (`SModel.no_false_ext`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr (forallTel forallTel_cons substArgs)
open Lean4Lean (VLevel)

universe u

/-! ## 1. Substitution of the first binders, some binders up -/

/-- Substitute arguments for the outer binders of the context of a term `d` binders up: the first
argument for the outermost binder (`Expr.substArgs` at `d = 0`). -/
def substArgsAt (d : Nat) (B : Expr) : List Expr → Expr
  | [] => B
  | a :: as => substArgsAt d (B.inst a (as.length + d)) as

theorem substArgsAt_zero : ∀ (B : Expr) (as : List Expr), substArgsAt 0 B as = substArgs B as
  | _, [] => rfl
  | B, a :: as => by
    show substArgsAt 0 (B.inst a (as.length + 0)) as = substArgs (B.inst a as.length) as
    rw [Nat.add_zero, substArgsAt_zero]

theorem substArgsAt_forallE (d : Nat) : ∀ (A B : Expr) (as : List Expr),
    substArgsAt d (.forallE A B) as = .forallE (substArgsAt d A as) (substArgsAt (d + 1) B as)
  | _, _, [] => rfl
  | A, B, a :: as => by
    show substArgsAt d (.forallE (A.inst a (as.length + d)) (B.inst a (as.length + d + 1))) as =
      .forallE (substArgsAt d (A.inst a (as.length + d)) as)
        (substArgsAt (d + 1) (B.inst a (as.length + (d + 1))) as)
    rw [substArgsAt_forallE d _ _ as, Nat.add_assoc]

theorem substArgsAt_append_one : ∀ (B : Expr) (as : List Expr) (a : Expr),
    substArgsAt 0 B (as ++ [a]) = (substArgsAt 1 B as).inst a
  | _, [], _ => rfl
  | B, b :: as, a => by
    show substArgsAt 0 (B.inst b ((as ++ [a]).length + 0)) (as ++ [a]) =
      (substArgsAt 1 (B.inst b (as.length + 1)) as).inst a
    rw [substArgsAt_append_one _ as a]
    simp

/-! ## 2. Loose bound variables under substitution -/

/-- Instantiating a variable leaves every variable below it as it was. -/
theorem hasLooseBVar_inst_lt (a : Expr) : ∀ (e : Expr) {n j : Nat}, j < n →
    (e.inst a n).hasLooseBVar j = e.hasLooseBVar j
  | .bvar i, n, j, h => by
    simp only [Expr.inst, Expr.instVar]
    by_cases h1 : i < n
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = n
      · subst h2
        rw [ite_eq_left rfl, Expr.hasLooseBVar_liftN_gap a (Nat.zero_le j) (by omega)]
        simp only [Expr.hasLooseBVar]
        exact (beq_eq_false_iff_ne.mpr (by omega)).symm
      · rw [ite_eq_right h2]
        simp only [Expr.hasLooseBVar]
        rw [beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by omega)]
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f x, _, _, h => by
    simp only [Expr.inst, Expr.hasLooseBVar, hasLooseBVar_inst_lt a f h, hasLooseBVar_inst_lt a x h]
  | .lam A b, _, _, h => by
    simp only [Expr.inst, Expr.hasLooseBVar, hasLooseBVar_inst_lt a A h,
      hasLooseBVar_inst_lt a b (Nat.succ_lt_succ h)]
  | .forallE A b, _, _, h => by
    simp only [Expr.inst, Expr.hasLooseBVar, hasLooseBVar_inst_lt a A h,
      hasLooseBVar_inst_lt a b (Nat.succ_lt_succ h)]
  | .letE A v b, _, _, h => by
    simp only [Expr.inst, Expr.hasLooseBVar, hasLooseBVar_inst_lt a A h,
      hasLooseBVar_inst_lt a v h, hasLooseBVar_inst_lt a b (Nat.succ_lt_succ h)]
  | .lit _, _, _, _ => rfl
  | .proj _ _ s, _, _, h => by
    simp only [Expr.inst, Expr.hasLooseBVar, hasLooseBVar_inst_lt a s h]

/-- Universe instantiation leaves the bound variables as they were. -/
theorem hasLooseBVar_instL (ls : List VLevel) : ∀ (e : Expr) (j : Nat),
    (e.instL ls).hasLooseBVar j = e.hasLooseBVar j
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, j => by
    simp only [Expr.instL, Expr.hasLooseBVar, hasLooseBVar_instL ls f j, hasLooseBVar_instL ls a j]
  | .lam A b, j => by
    simp only [Expr.instL, Expr.hasLooseBVar, hasLooseBVar_instL ls A j,
      hasLooseBVar_instL ls b (j + 1)]
  | .forallE A b, j => by
    simp only [Expr.instL, Expr.hasLooseBVar, hasLooseBVar_instL ls A j,
      hasLooseBVar_instL ls b (j + 1)]
  | .letE A v b, j => by
    simp only [Expr.instL, Expr.hasLooseBVar, hasLooseBVar_instL ls A j, hasLooseBVar_instL ls v j,
      hasLooseBVar_instL ls b (j + 1)]
  | .lit _, _ => rfl
  | .proj _ _ s, j => by simp only [Expr.instL, Expr.hasLooseBVar, hasLooseBVar_instL ls s j]

/-- Substituting the first binders `d` binders up leaves every variable below `d` as it was. -/
theorem hasLooseBVar_substArgsAt {d j : Nat} (hj : j < d) :
    ∀ (e : Expr) (as : List Expr), (substArgsAt d e as).hasLooseBVar j = e.hasLooseBVar j
  | _, [] => rfl
  | e, a :: as => by
    show (substArgsAt d (e.inst a (as.length + d)) as).hasLooseBVar j = _
    rw [hasLooseBVar_substArgsAt hj _ as, hasLooseBVar_inst_lt a e (by omega)]

/-! ## 3. The literal walk -/

section Walk

variable {ls : List VLevel} {Δ : List Expr} {B : Expr} {args rTys doms bodies : List Expr}
  {n : Nat}

/-- The domain and body of a step, read off the type at that step. -/
theorem walk_parts {k : Nat} {D Bd : Expr} (hk : k < Δ.length)
    (hr : rTys[k]? = some (substArgs ((forallTel (Δ.drop k) B).instL ls) (args.take k)))
    (hs : rTys[k]? = some (.forallE D Bd)) :
    D = substArgs ((Δ.getD k (.sort .zero)).instL ls) (args.take k) ∧
      Bd = substArgsAt 1 ((forallTel (Δ.drop (k + 1)) B).instL ls) (args.take k) := by
  rw [hr] at hs
  rw [List.drop_eq_getElem_cons hk, forallTel_cons] at hs
  have hd : Δ.getD k (.sort .zero) = Δ[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [hd]
  have h := Option.some.inj hs
  rw [← substArgsAt_zero, show (Expr.forallE Δ[k] (forallTel (Δ.drop (k + 1)) B)).instL ls =
      .forallE (Δ[k].instL ls) ((forallTel (Δ.drop (k + 1)) B).instL ls) from rfl,
    substArgsAt_forallE] at h
  injection h with h1 h2
  rw [← substArgsAt_zero]
  exact ⟨h1.symm, h2.symm⟩

/-- **The literal walk of a telescope**: at each step, the type with the first arguments
substituted for its first binders; each step's domain is the telescope's domain with the earlier
arguments substituted, and its body the rest of the telescope with them substituted one binder
up. -/
theorem walk_eq (hn : n ≤ args.length) (hΔ : n ≤ Δ.length)
    (h0 : rTys[0]? = some ((forallTel Δ B).instL ls))
    (hstep : ∀ k : Fin n, rTys[k.val]? = some (.forallE (doms.getD k.val (.sort .zero))
      (bodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin n, rTys[k.val + 1]? = some ((bodies.getD k.val (.sort .zero)).inst
      (args.getD k.val (.sort .zero)))) :
    ∀ k, k ≤ n → rTys[k]? = some (substArgs ((forallTel (Δ.drop k) B).instL ls) (args.take k)) := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have hr := ih (by omega)
    obtain ⟨-, hbody⟩ := walk_parts (by omega) hr (hstep ⟨k, by omega⟩)
    rw [hnext ⟨k, by omega⟩, hbody]
    have ha : args.getD k (.sort .zero) = args[k]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [ha, ← substArgsAt_append_one, ← List.take_succ_eq_append_getElem (by omega),
      substArgsAt_zero]

/-- The step domains of the walk. -/
theorem walk_dom (hn : n ≤ args.length) (hΔ : n ≤ Δ.length)
    (h0 : rTys[0]? = some ((forallTel Δ B).instL ls))
    (hstep : ∀ k : Fin n, rTys[k.val]? = some (.forallE (doms.getD k.val (.sort .zero))
      (bodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin n, rTys[k.val + 1]? = some ((bodies.getD k.val (.sort .zero)).inst
      (args.getD k.val (.sort .zero)))) {k : Nat} (hk : k < n) :
    doms.getD k (.sort .zero) = substArgs ((Δ.getD k (.sort .zero)).instL ls) (args.take k) ∧
      bodies.getD k (.sort .zero) =
        substArgsAt 1 ((forallTel (Δ.drop (k + 1)) B).instL ls) (args.take k) :=
  walk_parts (by omega) (walk_eq hn hΔ h0 hstep hnext k (by omega)) (hstep ⟨k, hk⟩)

/-- **The domain of a walk's last step** is the telescope's domain there, with all the arguments
substituted. -/
theorem walk_final {F fb : Expr} (hn : n ≤ args.length) (hΔ : n < Δ.length)
    (h0 : rTys[0]? = some ((forallTel Δ B).instL ls))
    (hstep : ∀ k : Fin n, rTys[k.val]? = some (.forallE (doms.getD k.val (.sort .zero))
      (bodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin n, rTys[k.val + 1]? = some ((bodies.getD k.val (.sort .zero)).inst
      (args.getD k.val (.sort .zero))))
    (hfin : rTys[n]? = some (.forallE F fb)) :
    F = substArgs ((Δ.getD n (.sort .zero)).instL ls) (args.take n) := by
  exact (walk_parts hΔ (walk_eq hn (by omega) h0 hstep hnext n (Nat.le_refl _)) hfin).1

/-- **The guard step**: a step's body has the bound variable of its binder exactly when the rest
of the telescope after that binder has it. -/
theorem hasLooseBVar_walk_body (k : Nat) :
    (substArgsAt 1 ((forallTel (Δ.drop (k + 1)) B).instL ls) (args.take k)).hasLooseBVar 0 =
      (forallTel (Δ.drop (k + 1)) B).hasLooseBVar 0 := by
  rw [hasLooseBVar_substArgsAt (by omega), hasLooseBVar_instL]

end Walk

/-! ### Controls: the guard step on two telescopes

At `(α : Prop) (a : α) → Prop` the rest of the telescope after `α` mentions it; at
`(α β : Prop) → Prop` it does not. The step body the walk reaches after substituting an argument
for `α` agrees, computed directly. -/

namespace GuardStepControl

/-- The dependent telescope `(α : Prop) (a : α)`. -/
def depTel : List Expr := [.sort .zero, .bvar 0]

/-- The independent telescope `(α β : Prop)`. -/
def noDepTel : List Expr := [.sort .zero, .sort .zero]

/-- **Positive control**: the rest after `α` depends on it, read off the original telescope and,
directly, off the walk's step body. -/
theorem guardStep_dependent :
    (forallTel (depTel.drop 1) (.sort .zero)).hasLooseBVar 0 = true ∧
      (substArgsAt 1 ((forallTel (depTel.drop 1) (.sort .zero)).instL [])
        ([] : List Expr)).hasLooseBVar 0 = true := ⟨rfl, rfl⟩

/-- **Negative control**: the rest after `α` does not depend on it, in either reading. -/
theorem guardStep_independent :
    (forallTel (noDepTel.drop 1) (.sort .zero)).hasLooseBVar 0 = false ∧
      (substArgsAt 1 ((forallTel (noDepTel.drop 2) (.sort .zero)).instL [])
        [Expr.const `c []]).hasLooseBVar 0 = false := ⟨rfl, rfl⟩

end GuardStepControl

/-! ## 4. A walk read in a model -/

variable {V : Type u} [ConLeche.SetTheory V]

/-- **A term with its first binders substituted** reads as the term at the arguments' values. -/
theorem evalS_substArgs (M : SModel V) (ns : List Nat) (ρ : List V) :
    ∀ (A : Expr) (as : List Expr),
      M.evalS ns ρ (substArgs A as) = M.evalS ns ((as.map (M.evalS ns ρ)).reverse ++ ρ) A
  | _, [] => rfl
  | A, a :: as => by
    rw [Expr.substArgs_cons, evalS_substArgs M ns ρ _ as]
    have h := M.evalS_inst ns ρ a A (as.map (M.evalS ns ρ)).reverse
    rw [List.length_reverse, List.length_map] at h
    rw [h]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]

/-- The domains of a closed product's telescope are closed over the binders before them. -/
theorem closedN_getD_of_forallTel :
    ∀ {Δ : List Expr} {B : Expr} {k : Nat}, (forallTel Δ B).ClosedN k →
      ∀ j < Δ.length, (Δ.getD j (.sort .zero)).ClosedN (k + j)
  | [], _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | A :: Δ, B, k, h, j, hj => by
    rw [forallTel_cons] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := closedN_getD_of_forallTel h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **A step's domain, read in a model**, is the telescope's domain at the values of the earlier
arguments, at the instantiated levels. -/
theorem evalS_walk_dom (M : SModel V) (ns : List Nat) (ρ : List V) {ls : List VLevel}
    {Δ : List Expr} {B : Expr} (hcl : (forallTel Δ B).ClosedN 0) {args : List Expr} {k : Nat}
    (hk : k < Δ.length) (hka : k ≤ args.length) :
    M.evalS ns ρ (substArgs ((Δ.getD k (.sort .zero)).instL ls) (args.take k)) =
      M.evalS (ls.map (VLevel.eval ns)) ((args.take k).map (M.evalS ns ρ)).reverse
        (Δ.getD k (.sort .zero)) := by
  rw [evalS_substArgs, M.evalS_instL]
  have hc := closedN_getD_of_forallTel hcl k hk
  rw [Nat.zero_add] at hc
  have hl : (((args.take k).map (M.evalS ns ρ)).reverse).length = k := by
    simp [List.length_take, Nat.min_eq_left hka]
  have := M.evalS_closedN (ls.map (VLevel.eval ns)) ρ [] (Δ.getD k (.sort .zero))
    ((args.take k).map (M.evalS ns ρ)).reverse (by rw [hl]; exact hc)
  rw [this, List.append_nil]

/-- A list of values fits a telescope when each lies in its domain at the earlier ones. -/
theorem fitsS_teleS_of_getD (M : SModel V) (ns : List Nat) :
    ∀ (Δ : List Expr) (ρ as : List V), as.length = Δ.length →
      (∀ p < Δ.length,
        as.getD p empty ∈ˢ M.evalS ns ((as.take p).reverse ++ ρ) (Δ.getD p (.sort .zero))) →
      FitsS (teleS M ns Δ ρ) as
  | [], _, [], _, _ => trivial
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | A :: Δ, ρ, a :: as, hl, h => by
    refine ⟨by simpa using h 0 (by simp), fitsS_teleS_of_getD M ns Δ (a :: ρ) as
      (by simpa using hl) fun p hp => ?_⟩
    have := h (p + 1) (by simpa using hp)
    simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using this

/-- The parameters followed by the earlier projections, up to the `k`-th. -/
theorem take_params_projs {params : List Expr} {f : Nat → Expr} {i k : Nat} (hk : k ≤ i) :
    (params ++ (List.range i).map f).take (params.length + k) = params ++ (List.range k).map f := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, ← List.map_take,
    List.take_range, Nat.min_eq_left hk]

/-! ## 5. The projection rules hold -/

namespace SModel

variable {M : SModel V} {ns : List Nat} {E : Env} {eqs : Equation → Prop}

/-- **A declared type that is equal to a telescope at a use stands for it** there. -/
theorem standsFor_of_holds {Γ : List LocalDecl} {T : Expr} {Δ : List Expr} {l : VLevel}
    {ls : List VLevel} {A : Expr} (hT : T.ClosedN 0) (hΔ : (forallTel Δ (.sort l)).ClosedN 0)
    (h : M.Holds ns Γ (T.instL ls) ((forallTel Δ (.sort l)).instL ls) A) {ρ : List V}
    (hρ : M.SatS ns Γ ρ) : StandsFor M (ls.map (VLevel.eval ns)) T Δ l := by
  obtain ⟨-, -, -, -, heq, -⟩ := h ρ hρ
  rwa [M.evalS_instL, M.evalS_instL, M.evalS_closed _ ρ hT, M.evalS_closed _ ρ hΔ] at heq

/-- **projDF holds** in a model with the projection laws: the member's projection lies in the
field's type, the walk reading that type as the field's domain at the parameters and the earlier
projections (`walk_final`, `evalS_walk_dom`) and the guard's dependent fields as those whose
step bodies have their binder (`hasLooseBVar_walk_body`). Its premises are the refined
constructor's, in order, its judgments read as holding. -/
theorem holds_projDF {ext : Bool} {pg : ProjGuardPolicy} {U : Nat}
    (hE : EnvClosed E eqs) (hT : ProjTypeLaw M pg E) (hFL : FieldLaw M pg E)
    (hP : PointConstructed M E)
    {Γ : List LocalDecl} {tn : Lean.Name} {indU nP nI nN : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd : Bool} {ctorNm : Lean.Name} {ctorU nF : Nat} {uCtor : Bool} {i : Nat}
    {ls : List VLevel} {params indices : List Expr} {s₁ s₂ : Expr} {fieldLvl : VLevel}
    {fieldTy T : Expr} {ΓT ΔC : List Expr} {lT vT : VLevel} {BC : Expr}
    {rTys stepDoms stepBodies : List Expr} {finalBody : Expr}
    (_hext : ext = true)
    (h1 : E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΓT : T.ArityForm indU (nP + nI) ΓT lT)
    (ihT : T.arity? (nP + nI) = none →
      M.Holds ns Γ (T.instL ls) ((forallTel ΓT (.sort lT)).instL ls) (.sort vT))
    (hΔC : ΔC.length = nP + nF) (hi : i < nF)
    (hps : params.length = nP) (his : indices.length = nI)
    (_hlsI : ls.length = indU) (hlsC : ls.length = ctorU)
    (_hlwf : ∀ l ∈ ls, l.WF U) (_hcwf : (forallTel ΔC BC).LevelWF ctorU)
    (ihS : M.Holds ns Γ ((Expr.const tn ls).appN (params ++ indices))
      ((Expr.const tn ls).appN (params ++ indices)) (.sort (lT.inst ls)))
    (ihs : M.Holds ns Γ s₁ s₂ ((Expr.const tn ls).appN (params ++ indices)))
    (_hrl : rTys.length = nP + i + 1) (_hdl : stepDoms.length = nP + i)
    (_hbl : stepBodies.length = nP + i)
    (hr0 : rTys[0]? = some ((forallTel ΔC BC).instL ls))
    (hstep : ∀ k : Fin (nP + i), rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
      (stepBodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin (nP + i), rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
      ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val (.sort .zero))))
    (ihdep : ∀ k : Fin (nP + i), nP ≤ k.val → ¬ projStructNeverProp pg (lT.inst ls) →
      (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      M.Holds ns Γ (stepDoms.getD k.val (.sort .zero)) (stepDoms.getD k.val (.sort .zero))
        (.sort .zero))
    (hfin : rTys[nP + i]? = some (.forallE fieldTy finalBody))
    (ihF : M.Holds ns Γ fieldTy fieldTy (.sort fieldLvl))
    (hguard : projFieldAllowed pg (lT.inst ls) fieldLvl) :
    M.Holds ns Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy := fun ρ hρ => by
  obtain ⟨hwd1, hwd2, -, -, heq, hmem⟩ := ihs ρ hρ
  obtain ⟨-, -, -, -, -, hSmem⟩ := ihS ρ hρ
  obtain ⟨hwdF, -, -, -, -, hFmem⟩ := ihF ρ hρ
  have hclT : T.ClosedN 0 := hE.type_closed h1
  have hst : StandsFor M (ls.map (VLevel.eval ns)) T ΓT lT := by
    by_cases written : (T.arity? (nP + nI)).isSome = true
    · rw [hΓT.eq_of_written written]; exact .written
    · exact standsFor_of_holds hclT (hΓT.closed hclT) (ihT (by simpa using written)) hρ
  have hcl : (forallTel ΔC BC).ClosedN 0 := hE.type_closed h2
  have hlenA : (params ++ (List.range i).map fun j => Expr.proj tn j s₁).length = nP + i := by
    simp [hps]
  have hvals : ∀ k, k ≤ i →
      ((params ++ (List.range i).map fun j => Expr.proj tn j s₁).take (nP + k)).map (M.evalS ns ρ) =
        params.map (M.evalS ns ρ) ++
          (List.range k).map fun j => M.proj tn j (M.evalS ns ρ s₁) := by
    intro k hk
    rw [← hps, take_params_projs hk, List.map_append, List.map_map]
    rfl
  -- the field's type, read in the model
  have hFeval : M.evalS ns ρ fieldTy = M.evalS (ls.map (VLevel.eval ns))
      (params.map (M.evalS ns ρ) ++
        (List.range i).map fun j => M.proj tn j (M.evalS ns ρ s₁)).reverse
      (ΔC.getD (nP + i) (.sort .zero)) := by
    rw [walk_final (by omega) (by omega) hr0 hstep hnext hfin,
      evalS_walk_dom M ns ρ hcl (by omega) (by omega), hvals i (Nat.le_refl _)]
  -- the guard's dependent fields, read in the model
  have hdep : ¬ projStructNeverProp pg (lT.inst ls) → ∀ k < i,
      (forallTel (ΔC.drop (nP + k + 1)) BC).hasLooseBVar 0 = true →
      M.evalS (ls.map (VLevel.eval ns))
        (params.map (M.evalS ns ρ) ++
          (List.range k).map fun j => M.proj tn j (M.evalS ns ρ s₁)).reverse
        (ΔC.getD (nP + k) (.sort .zero)) ∈ˢ (univ 0 : V) := by
    intro hnp k hk hrel
    have hK : nP + k < nP + i := by omega
    obtain ⟨hd, hbd⟩ := walk_dom (by omega) (by omega) hr0 hstep hnext hK
    have hb : (stepBodies.getD (nP + k) (.sort .zero)).hasLooseBVar 0 = true := by
      rw [hbd, hasLooseBVar_walk_body]; exact hrel
    obtain ⟨-, -, -, -, -, hm⟩ := ihdep ⟨nP + k, hK⟩ (Nat.le_add_right _ _) hnp hb ρ hρ
    rw [hd, evalS_walk_dom M ns ρ hcl (by omega) (by omega), hvals k (by omega)] at hm
    exact hm
  -- the member and its family
  have hS : appList (M.const tn (ls.map (VLevel.eval ns)))
      (params.map (M.evalS ns ρ) ++ indices.map (M.evalS ns ρ)) ∈ˢ
        (univ ((lT.inst ls).eval ns) : V) := by
    have h := hSmem
    rw [evalS_appN, List.map_append] at h
    exact h
  have hx : M.evalS ns ρ s₁ ∈ˢ appList (M.const tn (ls.map (VLevel.eval ns)))
      (params.map (M.evalS ns ρ) ++ indices.map (M.evalS ns ρ)) := by
    have h := hmem
    rw [evalS_appN, List.map_append] at h
    exact h
  have hm := proj_mem_of_laws (hT.at _) (hFL.at _) (hP.at _) h1 h2 hΓT hΔC rfl hlsC ns hst
    (by simp [hps]) (by simp [his]) hS hx hi (by rw [← hFeval]; exact hFmem) hguard hdep
  refine ⟨hwd1, hwd2, hwdF, IsTy_of_mem_univ hFmem, ?_, ?_⟩
  · show M.proj tn i (M.evalS ns ρ s₁) = M.proj tn i (M.evalS ns ρ s₂)
    rw [heq]
  · show M.proj tn i (M.evalS ns ρ s₁) ∈ˢ M.evalS ns ρ fieldTy
    rw [hFeval]
    exact hm

/-- **projBeta holds** in a model with the non-point field law: at a proposition both sides are the
point; at a strict type the projection is not the point, so it is the field, along the fit of the
constructor's arguments that the argument walk reads (`walk_dom`, `evalS_walk_dom`). Its premises
are the refined constructor's, in order, its judgments read as holding. -/
theorem holds_projBeta {ext : Bool} (hE : EnvClosed E eqs) (hL : NonPointFieldLaw M E)
    {Γ : List LocalDecl} {tn : Lean.Name} {indU nP nI nN : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd : Bool} {ctorNm : Lean.Name} {ctorU nF : Nat} {uCtor : Bool} {i : Nat}
    {ls : List VLevel} {args : List Expr} {fieldTy val T : Expr}
    {ΔC : List Expr} {BC : Expr} {aTys aDoms aBodies : List Expr}
    (_hext : ext = true)
    (h1 : E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔC : ΔC.length = nP + nF) (hlsC : ls.length = ctorU)
    (hi : i < nF) (hargs : args.length = nP + nF) (hval : args[nP + i]? = some val)
    (_hal : aTys.length = nP + nF + 1) (_hdl : aDoms.length = nP + nF)
    (_hbl : aBodies.length = nP + nF)
    (ha0 : aTys[0]? = some ((forallTel ΔC BC).instL ls))
    (hastep : ∀ k : Fin (nP + nF), aTys[k.val]? = some (.forallE (aDoms.getD k.val (.sort .zero))
      (aBodies.getD k.val (.sort .zero))))
    (hanext : ∀ k : Fin (nP + nF), aTys[k.val + 1]? = some ((aBodies.getD k.val (.sort .zero)).inst
      (args.getD k.val (.sort .zero))))
    (iha : ∀ k : Fin (nP + nF), M.Holds ns Γ (args.getD k.val (.sort .zero))
      (args.getD k.val (.sort .zero)) (aDoms.getD k.val (.sort .zero)))
    (ihP : M.Holds ns Γ (.proj tn i ((Expr.const ctorNm ls).appN args))
      (.proj tn i ((Expr.const ctorNm ls).appN args)) fieldTy)
    (ihV : M.Holds ns Γ val val fieldTy) :
    M.Holds ns Γ (.proj tn i ((Expr.const ctorNm ls).appN args)) val fieldTy := fun ρ hρ => by
  obtain ⟨hwdP, -, hwdF, htyF, -, hmemP⟩ := ihP ρ hρ
  obtain ⟨hwdV, -, -, -, -, hmemV⟩ := ihV ρ hρ
  refine ⟨hwdP, hwdV, hwdF, htyF, ?_, hmemP⟩
  rcases htyF with h0 | hstr
  · exact (eq_pt_of_mem_univZero h0 hmemP).trans (eq_pt_of_mem_univZero h0 hmemV).symm
  · have hcl : (forallTel ΔC BC).ClosedN 0 := hE.type_closed h2
    -- the arguments fit the constructor's telescope
    have hfit : FitsS (teleS M (ls.map (VLevel.eval ns)) ΔC []) (args.map (M.evalS ns ρ)) := by
      refine fitsS_teleS_of_getD M _ ΔC [] _ (by simp [hargs, hΔC]) fun p hp => ?_
      obtain ⟨hd, -⟩ := walk_dom (by omega) (by omega) ha0 hastep hanext (k := p) (by omega)
      obtain ⟨-, -, -, -, -, hm⟩ := iha ⟨p, by omega⟩ ρ hρ
      rw [hd, evalS_walk_dom M ns ρ hcl (by omega) (by omega)] at hm
      have hg : (args.map (M.evalS ns ρ)).getD p empty =
          M.evalS ns ρ (args.getD p (.sort .zero)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      rw [List.append_nil, ← List.map_take, hg]
      exact hm
    have hP : M.evalS ns ρ (.proj tn i ((Expr.const ctorNm ls).appN args)) =
        M.proj tn i
          (appList (M.const ctorNm (ls.map (VLevel.eval ns))) (args.map (M.evalS ns ρ))) :=
      by show M.proj tn i _ = _; rw [evalS_appN]; rfl
    have hne : M.proj tn i
        (appList (M.const ctorNm (ls.map (VLevel.eval ns))) (args.map (M.evalS ns ρ))) ≠ pt :=
      fun h => hstr.2 (by rw [← h, ← hP]; exact hmemP)
    have hread := (hL.at _) h1 h2 hΔC rfl ls hlsC ns _ hfit i hi hne
    rw [hP, hread, List.getD_eq_getElem?_getD, List.getElem?_map, hval]
    rfl

/-- **structEta holds** in a model with the η law: the member is the constructor at the parameters
and its projections. Its premises are the refined constructor's, in order, its judgments read as
holding. -/
theorem holds_structEta {ext : Bool} (hEta : EtaLaw M E)
    {Γ : List LocalDecl} {tn : Lean.Name} {indU nP nN : Nat} {allNms : List Lean.Name}
    {isRefl uInd : Bool} {ctorNm : Lean.Name} {ctorU nF : Nat} {uCtor : Bool}
    {ls : List VLevel} {params : List Expr} {e T : Expr}
    {ΔC : List Expr} {BC : Expr}
    (_hext : ext = true)
    (h1 : E.lookup tn = some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] false isRefl uInd))
    (h2 : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔC : ΔC.length = nP + nF) (hlsI : ls.length = indU)
    (hps : params.length = nP)
    (ihe : M.Holds ns Γ e e ((Expr.const tn ls).appN params))
    (ihX : M.Holds ns Γ
      ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
      ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
      ((Expr.const tn ls).appN params)) :
    M.Holds ns Γ e
      ((Expr.const ctorNm ls).appN (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
      ((Expr.const tn ls).appN params) := fun ρ hρ => by
  obtain ⟨hwde, -, hwdT, htyT, -, hmeme⟩ := ihe ρ hρ
  obtain ⟨hwdX, -, -, -, -, -⟩ := ihX ρ hρ
  refine ⟨hwde, hwdX, hwdT, htyT, ?_, hmeme⟩
  have hT : M.evalS ns ρ ((Expr.const tn ls).appN params) =
      appList (M.const tn (ls.map (VLevel.eval ns))) (params.map (M.evalS ns ρ)) := by
    rw [evalS_appN]; rfl
  rw [hT] at htyT hmeme
  rw [hEta h1 h2 hΔC ls hlsI ns _ _ (by simp [hps]) htyT hmeme, evalS_appN, List.map_append,
    List.map_map]
  rfl

/-! ## 6. The whole specification -/

/-- **Soundness of the specification with its extensions**: every judgment, with `let`, literals,
projections and structure eta, holds in every model of a closed environment that has the
projection laws, at all universe values. Each rule is its lemma: the core's and the extensions'
in `SpecSoundness`, the projection rules' above. -/
theorem holds_ext {safety : Lean.DefinitionSafety} (hM : M.Models E eqs safety)
    (hE : EnvClosed E eqs) {pg : ProjGuardPolicy} (hL : ProjLaws M pg E) (ns : List Nat)
    {ext : Bool} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) : M.Holds ns Γ e₁ e₂ A := by
  induction H with
  | bvar hl => exact holds_bvar hl
  | symm _ ih => exact holds_symm ih
  | trans _ _ ih1 ih2 => exact holds_trans ih1 ih2
  | sortDF _ _ h => exact holds_sortDF h
  | constDF hc hall _ _ _ hlen hfa => exact holds_constDF hM hE hc hall hlen hfa
  | appDF _ _ ihf iha => exact holds_appDF ihf iha
  | lamDF _ _ ihA ihb => exact holds_lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact holds_forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact holds_defeqDF ihAB ihe
  | beta _ _ ihe ihe' => exact holds_beta ihe ihe'
  | eta _ ihe => exact holds_eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact holds_proofIrrel ihp ih1 ih2
  | delta hc hall hv _ _ _ hlen => exact holds_delta hM hE hc hall hv hlen
  | extra hd hall _ _ _ _ hlen => exact holds_extra hM hE hd hall hlen
  | bvarZeta _ hl => exact holds_bvarZeta hl
  | letDF _ _ _ _ ihA ihv ihb => exact holds_letDF ihA ihv ihb
  | zeta _ _ _ ihv ihb => exact holds_zeta ihv ihb
  | natLitDF _ _ _ ih => exact holds_natLitDF ih
  | strLitDF _ _ _ ih => exact holds_strLitDF ih
  | projDF hext h1 h2 hΓT _ hΔC hi hps his hlsI hlsC hlwf hcwf _ _ hrl hdl hbl hr0 hstep hnext _
      hfin _ hguard ihT ihS ihs ihdep ihF =>
    exact holds_projDF hE hL.typing hL.field hL.point hext h1 h2 hΓT ihT hΔC hi hps his hlsI hlsC
      hlwf hcwf ihS ihs hrl hdl hbl hr0 hstep hnext ihdep hfin ihF hguard
  | projBeta hext h1 h2 hΔC hlsC hi hargs hval hal hdl hbl ha0 hastep hanext _ _ _ iha ihP ihV =>
    exact holds_projBeta hE hL.nonPoint hext h1 h2 hΔC hlsC hi hargs hval hal hdl hbl ha0
      hastep hanext iha ihP ihV
  | structEta hext h1 h2 hΔC hlsI hps _ _ ihe ihX =>
    exact holds_structEta hL.eta hext h1 h2 hΔC hlsI hps ihe ihX

/-- **Consistency of the specification with its extensions**: over a closed environment with a
model that has the projection laws, no closed term has the type `∀ p : Prop, p`. -/
theorem no_false_ext {safety : Lean.DefinitionSafety} (hM : M.Models E eqs safety)
    (hE : EnvClosed E eqs) {pg : ProjGuardPolicy} (hL : ProjLaws M pg E) {ext : Bool} {U : Nat}
    {e : Expr} : ¬ TypedDefEq ext pg E eqs U safety [] e e falseExpr := fun H => by
  have hmem := (holds_ext hM hE hL [] H [] .nil).2.2.2.2.2
  rw [evalS_falseExpr] at hmem
  exact not_mem_empty _ hmem

end SModel

end Mettapedia.Languages.Lean.ConLecheModel
