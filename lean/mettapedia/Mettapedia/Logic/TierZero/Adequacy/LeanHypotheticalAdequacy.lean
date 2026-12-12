module

public import Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresComplete
public import Mettapedia.TypeTheory.TelescopeAdequacy

/-!
# Lean's logic in hypothetical form is adequate

The hypothetical signature of the `LeanLogic` rows (`LeanHypothetical.leanSignature`) derives
exactly lean4lean's judgments, a context read as hypotheses.

* **Reading the rows' patterns** (`readExpr_fv_nil`, `readExpr_inst_x`, `readCall_eqC`, ...): what
  each pattern the rows write reads as, under any assignment.
* **Contexts as hypotheses** (`hyps`): the context `A :: Γ` is the hypothesis `lookup(0, ↑A)` in
  front of those of `Γ`, weakened past it. Its hypotheses are exactly lean4lean's lookups
  (`hyps_var`, `lookup_var`), and a binder slot of `Lam`, `Pi` or `Beta` assumes the hypotheses of
  the extended context (`row_hyps_binder`).
* **What a judgment means** (`Sem`): `eq` is lean4lean's `IsDefEq`, `lookup` its `Lookup` of a
  variable, `level` the equivalence of well-formed levels.
* **Soundness** (`sound`): by induction on derivations, a lemma per row (`var_sound`, ...,
  `proofIrrel_sound`) and one for the environment's rules (`env_sound`).
* **Completeness** (`complete`): by induction on lean4lean's derivations, each rule by its row,
  whose instance assigns the formals (`lamInst`, ...) and whose premises are derived in the
  sequents its slots ask (`lamD`, ...); constants, equations and levels by the environment's rules
  (`constD`, `extraD`, `levelD`). As for `LeanPres`, the environment's terms are closed.
* **Adequacy** (`derives_iff_isDefEq`): `|Γ| ; hyps Γ ⊢ eq(e, e', A)` is derivable exactly when
  `Γ ⊢ e ≡ e' : A` is. With `LeanPres`'s adequacy, the hypothetical form and the contexts-as-terms
  form derive the same judgments (`derives_iff_leanPres`): the flattening that writes the
  hypotheses as a context term preserves and reflects derivability.
* **The flattening is no morphism of telescope signatures**: a `TMorphism` keeps the hypotheses of
  every sequent (`toMap_hyps_length`), and no adequate one maps the hypothetical signature into a
  signature whose schemas assume nothing (`not_adequate_of_assumes_nil`), since `Lam`'s binder
  slot assumes `lookup(x, A)`. Relating the two forms derivation by derivation needs a map that
  sends a use of a hypothesis to a derivation (the lookups that find the variable in the context
  term), where a morphism sends it to a use of a hypothesis.

The rows are the Lean values of `LeanHypothetical`, written as `LeanLogic.module` writes them; that
the module's decoder produces them is not proved here.

Controls (`Controls`): positive, `λ (x : Sort 0). x` is derived in the empty context by `Lam`, whose
binder slot uses its hypothesis by `Var` (`identityDerivation`), and soundness reads it back as
lean4lean's judgment (`identity_isDefEq`); negative, no `lookup` judgment is derivable without
hypotheses (`lookup_not_derivable`), and `level(0, 1)` is not derivable (`level_not_derivable`).

Not covered: the extension `LeanExt` (`let`, `Zeta`, projection steps), whose terms lean4lean's
`VExpr` does not have.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical

open Lean4Lean
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.ParametricJudgment
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning

/-! ## Reading the rows' patterns -/

section Reading

variable (a : Assign model.Val)

theorem readExpr_fv_nil (x : String) : readExpr a [] (fv x) = formalE a x := by
  show (formalE a x).map (rename (· + 0)) = formalE a x
  cases formalE a x <;> simp [rename_id]

theorem readExpr_x : readExpr a ["x"] (fv "x") = some (.bvar 0) := rfl

theorem readExpr_fv_x {y : String} (h : y ≠ "x") :
    readExpr a ["x"] (fv y) = (formalE a y).map VExpr.lift := by
  have hi : ["x"].idxOf? y = none := by simp [List.idxOf?_cons, Ne.symm h]
  simp only [fv, readExpr, hi, List.length_cons, List.length_nil]
  cases formalE a y <;> simp [lift_eq]

theorem readExpr_inst_x (b : String) : readExpr a ["x"] (inst b (fv "x")) = formal1 a b := by
  show (formal1 a b).bind (fun body => (readExpr a ["x"] (fv "x")).map
    fun t' => (rename (liftK 1 (· + 1)) body).inst t') = _
  rw [readExpr_x]
  cases formal1 a b <;> simp [open_bvar]

theorem readExpr_inst_nil (b : String) (t : Pattern) :
    readExpr a [] (inst b t) = (formal1 a b).bind fun B => (readExpr a [] t).map B.inst := by
  show (formal1 a b).bind (fun body => (readExpr a [] t).map
    fun t' => (rename (liftK 1 (· + 0)) body).inst t') = _
  have e : ∀ B : VExpr, rename (liftK 1 (· + 0)) B = B := fun B => by
    have h : liftK 1 (· + 0) = fun i => i := funext fun i => by
      show (if i < 1 then i else i - 1 + 0 + 1) = i
      split <;> omega
    rw [h]
    exact rename_id B
  simp only [e]

theorem readExpr_sort (sc : List String) (l : Pattern) :
    readExpr a sc (sortP l) = (readLevel a l).map .sort := rfl

theorem readExpr_app (sc : List String) (f x : Pattern) :
    readExpr a sc (ap "lean:app" [f, x]) =
      (readExpr a sc f).bind fun f' => (readExpr a sc x).map (.app f') := rfl

theorem readExpr_lam (sc : List String) (A : Pattern) (b : String) :
    readExpr a sc (lamP A b) =
      (readExpr a sc A).bind fun A' => (readExpr a ("x" :: sc) (inst b (fv "x"))).map (.lam A') :=
  rfl

theorem readExpr_pi (sc : List String) (A : Pattern) (b : String) :
    readExpr a sc (piP A b) =
      (readExpr a sc A).bind fun A' =>
        (readExpr a ("x" :: sc) (inst b (fv "x"))).map (.forallE A') :=
  rfl

theorem readExpr_lam_nil (A b : String) :
    readExpr a [] (lamP (fv A) b) =
      (formalE a A).bind fun A' => (formal1 a b).map (.lam A') := by
  rw [readExpr_lam, readExpr_fv_nil, readExpr_inst_x]

theorem readExpr_pi_nil (A b : String) :
    readExpr a [] (piP (fv A) b) =
      (formalE a A).bind fun A' => (formal1 a b).map (.forallE A') := by
  rw [readExpr_pi, readExpr_fv_nil, readExpr_inst_x]

theorem readExpr_eta (A e : String) (h : e ≠ "x") :
    readExpr a [] (ap "lean:lam" [fv A, bind "x" (ap "lean:app" [fv e, fv "x"])]) =
      (formalE a A).bind fun A' =>
        (formalE a e).map fun e' => .lam A' (.app e'.lift (.bvar 0)) := by
  show (readExpr a [] (fv A)).bind (fun A' =>
    ((readExpr a ["x"] (fv e)).bind fun f' => (readExpr a ["x"] (fv "x")).map (VExpr.app f')).map
      (VExpr.lam A')) = _
  rw [readExpr_fv_nil, readExpr_fv_x a h, readExpr_x]
  cases formalE a A <;> cases formalE a e <;> rfl

theorem readLevel_fv (x : String) : readLevel a (fv x) = formalL a x := rfl

theorem readLevel_zero : readLevel a (ap "lean:zero" []) = some .zero := rfl

theorem readLevel_succ (l : Pattern) :
    readLevel a (ap "lean:succ" [l]) = (readLevel a l).map .succ := rfl

theorem readLevel_imax (l m : Pattern) :
    readLevel a (ap "lean:imax" [l, m]) =
      (readLevel a l).bind fun l' => (readLevel a m).map (.imax l') := rfl

theorem readCall_eqC (sc : List String) (p q t : Pattern) :
    readCall model leanDecls sc a (eqC p q t) =
      (readExpr a sc p).bind fun e => (readExpr a sc q).bind fun e' =>
        (readExpr a sc t).map fun T => eqJ e e' T := by
  show (((readExpr a sc p).map LVal.expr).bind fun v =>
    (((readExpr a sc q).map LVal.expr).bind fun v' =>
      (((readExpr a sc t).map LVal.expr).bind fun v'' => some [v'']).map (v' :: ·)).map
        (v :: ·)).map ((⟨0, by decide⟩ : Fin 3), ·) = _
  cases readExpr a sc p <;> cases readExpr a sc q <;> cases readExpr a sc t <;> rfl

theorem readCall_lookupC (sc : List String) (x t : Pattern) :
    readCall model leanDecls sc a (lookupC x t) =
      (readExpr a sc x).bind fun x' => (readExpr a sc t).map fun T => lookupJ x' T := by
  show (((readExpr a sc x).map LVal.expr).bind fun v =>
    (((readExpr a sc t).map LVal.expr).bind fun v' => some [v']).map (v :: ·)).map
      ((⟨1, by decide⟩ : Fin 3), ·) = _
  cases readExpr a sc x <;> cases readExpr a sc t <;> rfl

theorem readCall_levelC (sc : List String) (l m : Pattern) :
    readCall model leanDecls sc a (levelC l m) =
      (readLevel a l).bind fun l' => (readLevel a m).map fun m' => levelJ l' m' := by
  show (((readLevel a l).map LVal.level).bind fun v =>
    (((readLevel a m).map LVal.level).bind fun v' => some [v']).map (v :: ·)).map
      ((⟨2, by decide⟩ : Fin 3), ·) = _
  cases readLevel a l <;> cases readLevel a m <;> rfl

end Reading

/-! ## Contexts as hypotheses -/

/-- The judgments of Lean's hypothetical signature. -/
abbrev leanJudgments (env : VEnv) (U : ℕ) : Signature :=
  (leanSignature env U).signature weakening.wk

/-- The derivations of Lean's hypothetical signature. -/
abbrev Derives (env : VEnv) (U : ℕ) (p : Sequent (judgments model leanDecls)) : Type :=
  Derivation (leanJudgments env U) p

/-- **A lean4lean context as hypotheses**: the variable `0` has the type `A` declared last,
lifted past itself, and the earlier hypotheses are weakened past it. -/
def hyps : List VExpr → List LJ
  | [] => []
  | A :: Γ => lookupJ (.bvar 0) A.lift :: (hyps Γ).map (actJ model leanDecls (· + 1))

/-- **What a judgment means** in a lean4lean context. -/
def Sem (env : VEnv) (U : ℕ) (Γ : List VExpr) : LJ → Prop
  | (⟨0, _⟩, [.expr e, .expr e', .expr A]) => env.IsDefEq U Γ e e' A
  | (⟨1, _⟩, [.expr x, .expr A]) => ∃ i, x = .bvar i ∧ Lookup Γ i A
  | (⟨2, _⟩, [.level l, .level l']) => l.WF U ∧ l'.WF U ∧ l ≈ l'
  | _ => False

variable {env : VEnv} {U : ℕ}

theorem sem_eqJ {Γ : List VExpr} {e e' A : VExpr} :
    Sem env U Γ (eqJ e e' A) ↔ env.IsDefEq U Γ e e' A := Iff.rfl

theorem sem_lookupJ {Γ : List VExpr} {x A : VExpr} :
    Sem env U Γ (lookupJ x A) ↔ ∃ i, x = .bvar i ∧ Lookup Γ i A := Iff.rfl

theorem sem_levelJ {Γ : List VExpr} {l l' : VLevel} :
    Sem env U Γ (levelJ l l') ↔ l.WF U ∧ l'.WF U ∧ l ≈ l' := Iff.rfl

theorem var_map_inv {α β : Type} (g : α → β) :
    ∀ {L : List α} {b : β}, Var (L.map g) b → ∃ a, Nonempty (Var L a) ∧ g a = b
  | [], _, x => nomatch x
  | a :: _, _, .here => ⟨a, ⟨.here⟩, rfl⟩
  | _ :: _, _, .there x =>
      let ⟨a', ⟨y⟩, h⟩ := var_map_inv g x
      ⟨a', ⟨.there y⟩, h⟩

/-- A hypothesis of a context is a variable and its type. -/
theorem hyps_var : ∀ {Γ : List VExpr} {j : LJ}, Var (hyps Γ) j →
    ∃ i A, j = lookupJ (.bvar i) A ∧ Lookup Γ i A
  | [], _, x => nomatch x
  | A :: _, _, .here => ⟨0, A.lift, rfl, .zero⟩
  | _ :: _, _, .there x => by
      obtain ⟨j0, ⟨y⟩, rfl⟩ := var_map_inv _ x
      obtain ⟨i, B, rfl, h⟩ := hyps_var y
      exact ⟨i + 1, B.lift, by rw [act_lookupJ, lift_eq]; rfl, .succ h⟩

/-- A variable and its type are a hypothesis of the context. -/
theorem lookup_var : ∀ {Γ : List VExpr} {i : ℕ} {A : VExpr}, Lookup Γ i A →
    Nonempty (Var (hyps Γ) (lookupJ (.bvar i) A))
  | _, _, _, .zero => ⟨.here⟩
  | _, _, _, .succ (ty := B) h =>
      let ⟨x⟩ := lookup_var h
      ⟨.there (Var.transport rfl (by rw [act_lookupJ, lift_eq]; rfl)
        (x.map (actJ model leanDecls (· + 1))))⟩

/-! ## The rows' premises -/

theorem get_of_eq {α : Type} {o : Option α} {x : α} (h : o = some x) (hs : o.isSome) :
    o.get hs = x := by
  subst h
  rfl

/-- The judgment of a row's premise is its call, read. -/
theorem row_premise {n : ℕ} {H : List LJ} {j : LJ} (o : Fin leanRows.length)
    (i : Instance model leanDecls leanRows[o] j) (s : Fin (slots leanRows[o]).length) :
    readCall model leanDecls (names (slots leanRows[o])[s].scope) i.assign
        (slots leanRows[o])[s].call =
      some ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).concl :=
  (Option.some_get _).symm

/-- The hypothesis `lookup(x, A)` of a binder slot, read under the binder. -/
theorem readFacts_binder (a : Assign model.Val) {A : VExpr} (hA : formalE a "A" = some A) :
    readFacts model leanDecls 1 a [([("x", E)], lookupC (fv "x") (fv "A"))] =
      some [lookupJ (.bvar 0) A.lift] := by
  show (readCall model leanDecls ["x"] a (lookupC (fv "x") (fv "A"))).bind
    (fun j => (some []).map (actJ model leanDecls (· + (1 - 1)) j :: ·)) = _
  rw [readCall_lookupC, readExpr_x, readExpr_fv_x a (by decide), hA]
  show some [lookupJ (rename (· + 0) (.bvar 0)) (rename (· + 0) A.lift)] = _
  rw [rename_add_zero, rename_add_zero]

/-- The hypotheses of a binder slot: the context extended by `A`. -/
theorem row_hyps_binder {n : ℕ} {H : List LJ} {j : LJ} (o : Fin leanRows.length)
    (i : Instance model leanDecls leanRows[o] j) (s : Fin (slots leanRows[o]).length)
    (hsc : (slots leanRows[o])[s].scope = [("x", E)])
    (hf : (slots leanRows[o])[s].facts = [([("x", E)], lookupC (fv "x") (fv "A"))])
    {A : VExpr} (hA : formalE i.assign "A" = some A) {Γ : List VExpr} (hH : H = hyps Γ) :
    ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).hyps =
      hyps (A :: Γ) := by
  have e := readFacts_binder i.assign hA
  rw [← hf, ← show (slots leanRows[o])[s].scope.length = 1 by rw [hsc]; rfl] at e
  show List.append (α := LJ) (Option.get (readFacts model leanDecls
      (slots leanRows[o])[s].scope.length i.assign (slots leanRows[o])[s].facts) _)
    (weakenHyps (Jd := judgments model leanDecls) weakening.wk (Γ := n)
      (((slots leanRows[o])[s].scope.map Prod.snd).reverse) H) = _
  rw [get_of_eq e, hsc, hH]
  rfl

/-! ## Soundness -/

/-- The schema of the row at a position. -/
abbrev rowOp (k : ℕ) (h : k < leanRows.length := by decide) : Fin leanRows.length := ⟨k, h⟩

/-- Soundness's induction hypothesis for a row instance: each premise means what it says in the
context its hypotheses stand for. -/
def PremisesSound (env : VEnv) (U : ℕ) {n : ℕ} {H : List LJ} {j : LJ} (o : Fin leanRows.length)
    (i : Instance model leanDecls leanRows[o] j) : Prop :=
  ∀ s Γ', ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).hyps =
      hyps Γ' →
    Sem env U Γ'
      ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).concl

theorem prem {n : ℕ} {H : List LJ} {j : LJ} {o : Fin leanRows.length}
    {i : Instance model leanDecls leanRows[o] j} (ih : PremisesSound env U (n := n) (H := H) o i)
    (s : Fin (slots leanRows[o]).length) {Γ' : List VExpr}
    (hy : ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).hyps =
      hyps Γ') {j' : LJ}
    (hr : readCall model leanDecls (names (slots leanRows[o])[s].scope) i.assign
      (slots leanRows[o])[s].call = some j') : Sem env U Γ' j' := by
  have h := ih s Γ' hy
  rwa [Option.some.inj ((row_premise (env := env) (U := U) o i s).symm.trans hr)] at h

section Rows

variable {n : ℕ} {H : List LJ} {j : LJ} {Γ : List VExpr}

theorem var_sound (i : Instance model leanDecls leanRows[rowOp 0] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign (eqC (fv "x") (fv "x") (fv "T")) = some j :=
    i.concl
  simp only [readCall_eqC, readExpr_fv_nil, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hc
  obtain ⟨x, hx, x', hx', T, hT, rfl⟩ := hc
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := lookupJ x T) (by
    show readCall model leanDecls [] i.assign
      (lookupC (fv "x") (fv "T")) = _
    simp only [readCall_lookupC, readExpr_fv_nil, hx, hT, Option.bind_some, Option.map_some])
  obtain ⟨k, rfl, hk⟩ := sem_lookupJ.mp h0
  exact VEnv.IsDefEq.bvar hk

theorem symm_sound (i : Instance model leanDecls leanRows[rowOp 1] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign (eqC (fv "b") (fv "a") (fv "T")) = some j :=
    i.concl
  simp only [readCall_eqC, readExpr_fv_nil, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hc
  obtain ⟨b, hb, a, ha, T, hT, rfl⟩ := hc
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ a b T) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "a") (fv "b") (fv "T")) = _
    simp only [readCall_eqC, readExpr_fv_nil, ha, hb, hT, Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.symm h0

theorem trans_sound (i : Instance model leanDecls leanRows[rowOp 2] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign (eqC (fv "a") (fv "c") (fv "T")) = some j :=
    i.concl
  simp only [readCall_eqC, readExpr_fv_nil, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hc
  obtain ⟨a, ha, c, hc, T, hT, rfl⟩ := hc
  obtain ⟨b, hb⟩ : ∃ b, formalE i.assign "b" = some b := by
    have r := row_premise (env := env) (U := U) (n := n) (H := H) _ i ⟨0, by decide⟩
    change readCall model leanDecls [] i.assign (eqC (fv "a") (fv "b") (fv "T")) = _ at r
    simp only [readCall_eqC, readExpr_fv_nil, ha, hT, Option.bind_some] at r
    cases h : formalE i.assign "b" with
    | none => simp [h] at r
    | some b => exact ⟨b, rfl⟩
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ a b T) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "a") (fv "b") (fv "T")) = _
    simp only [readCall_eqC, readExpr_fv_nil, ha, hb, hT, Option.bind_some, Option.map_some])
  have h1 := prem ih ⟨1, by decide⟩ hH (j' := eqJ b c T) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "b") (fv "c") (fv "T")) = _
    simp only [readCall_eqC, readExpr_fv_nil, hb, hc, hT, Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.trans h0 h1

theorem sortEq_sound (i : Instance model leanDecls leanRows[rowOp 3] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign
      (eqC (sortP (fv "l")) (sortP (fv "m")) (sortP (ap "lean:succ" [fv "l"]))) = some j :=
    i.concl
  simp only [readCall_eqC, readExpr_sort, readLevel_fv, readLevel_succ, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨l, hl, rfl⟩, _, ⟨m, hm, rfl⟩, _, ⟨_, ⟨l', hl', rfl⟩, rfl⟩, rfl⟩ := hc
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := levelJ l m) (by
    show readCall model leanDecls [] i.assign
      (levelC (fv "l") (fv "m")) = _
    simp only [readCall_levelC, readLevel_fv, hl, hm, Option.bind_some, Option.map_some])
  obtain ⟨wl, wm, e⟩ := sem_levelJ.mp h0
  exact VEnv.IsDefEq.sortDF wl wm e

theorem app_sound (i : Instance model leanDecls leanRows[rowOp 4] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign (eqC (ap "lean:app" [fv "f", fv "a"])
      (ap "lean:app" [fv "g", fv "c"]) (inst "B" (fv "a"))) = some j := i.concl
  simp only [readCall_eqC, readExpr_app, readExpr_inst_nil, readExpr_fv_nil,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨f, hf, a, ha, rfl⟩, _, ⟨g, hg, c, hc, rfl⟩, _, ⟨B, hB, a', ha', rfl⟩, rfl⟩ := hc
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain ⟨A, hA⟩ : ∃ A, formalE i.assign "A" = some A := by
    have r := row_premise (env := env) (U := U) (n := n) (H := H) _ i ⟨1, by decide⟩
    change readCall model leanDecls [] i.assign (eqC (fv "a") (fv "c") (fv "A")) = _ at r
    simp only [readCall_eqC, readExpr_fv_nil, ha, hc, Option.bind_some] at r
    cases h : formalE i.assign "A" with
    | none => simp [h] at r
    | some A => exact ⟨A, rfl⟩
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ f g (.forallE A B)) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "f") (fv "g") (piP (fv "A") "B")) = _
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_pi_nil, hf, hg, hA, hB, Option.bind_some,
      Option.map_some])
  have h1 := prem ih ⟨1, by decide⟩ hH (j' := eqJ a c A) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "a") (fv "c") (fv "A")) = _
    simp only [readCall_eqC, readExpr_fv_nil, ha, hc, hA, Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.appDF h0 h1

theorem lam_sound (i : Instance model leanDecls leanRows[rowOp 5] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign
      (eqC (lamP (fv "A") "b") (lamP (fv "C") "d") (piP (fv "A") "B")) = some j := i.concl
  simp only [readCall_eqC, readExpr_lam_nil, readExpr_pi_nil, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨A, hA, b, hb, rfl⟩, _, ⟨C, hC, d, hd, rfl⟩, _, ⟨A', hA', B, hB, rfl⟩, rfl⟩ := hc
  obtain rfl := Option.some.inj (hA.symm.trans hA')
  obtain ⟨u, hu⟩ : ∃ u, formalL i.assign "u" = some u := by
    have r := row_premise (env := env) (U := U) (n := n) (H := H) _ i ⟨0, by decide⟩
    change readCall model leanDecls [] i.assign (eqC (fv "A") (fv "C") (sortP (fv "u"))) = _ at r
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv, hA, hC,
      Option.bind_some] at r
    cases h : formalL i.assign "u" with
    | none => simp [h] at r
    | some u => exact ⟨u, rfl⟩
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ A C (.sort u)) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "A") (fv "C") (sortP (fv "u"))) = _
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv, hA, hC, hu,
      Option.bind_some, Option.map_some])
  have h1 := prem ih ⟨1, by decide⟩
    (row_hyps_binder _ i ⟨1, by decide⟩ rfl rfl hA hH) (j' := eqJ b d B) (by
      show readCall model leanDecls ["x"] i.assign
        (eqC (inst "b" (fv "x")) (inst "d" (fv "x")) (inst "B" (fv "x"))) = _
      simp only [readCall_eqC, readExpr_inst_x, hb, hd, hB, Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.lamDF h0 h1

theorem pi_sound (i : Instance model leanDecls leanRows[rowOp 6] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign (eqC (piP (fv "A") "b") (piP (fv "C") "d")
      (sortP (ap "lean:imax" [fv "u", fv "v"]))) = some j := i.concl
  simp only [readCall_eqC, readExpr_pi_nil, readExpr_sort, readLevel_imax, readLevel_fv,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨A, hA, b, hb, rfl⟩, _, ⟨C, hC, d, hd, rfl⟩, _, ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩,
    rfl⟩ := hc
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ A C (.sort u)) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "A") (fv "C") (sortP (fv "u"))) = _
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv, hA, hC, hu,
      Option.bind_some, Option.map_some])
  have h1 := prem ih ⟨1, by decide⟩
    (row_hyps_binder _ i ⟨1, by decide⟩ rfl rfl hA hH) (j' := eqJ b d (.sort v)) (by
      show readCall model leanDecls ["x"] i.assign
        (eqC (inst "b" (fv "x")) (inst "d" (fv "x")) (sortP (fv "v"))) = _
      simp only [readCall_eqC, readExpr_inst_x, readExpr_sort, readLevel_fv, hb, hd, hv,
        Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.forallEDF h0 h1

theorem conv_sound (i : Instance model leanDecls leanRows[rowOp 7] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign (eqC (fv "e") (fv "f") (fv "B")) = some j :=
    i.concl
  simp only [readCall_eqC, readExpr_fv_nil, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hc
  obtain ⟨e, he, f, hf, B, hB, rfl⟩ := hc
  obtain ⟨A, hA⟩ : ∃ A, formalE i.assign "A" = some A := by
    have r := row_premise (env := env) (U := U) (n := n) (H := H) _ i ⟨1, by decide⟩
    change readCall model leanDecls [] i.assign (eqC (fv "e") (fv "f") (fv "A")) = _ at r
    simp only [readCall_eqC, readExpr_fv_nil, he, hf, Option.bind_some] at r
    cases h : formalE i.assign "A" with
    | none => simp [h] at r
    | some A => exact ⟨A, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, formalL i.assign "u" = some u := by
    have r := row_premise (env := env) (U := U) (n := n) (H := H) _ i ⟨0, by decide⟩
    change readCall model leanDecls [] i.assign (eqC (fv "A") (fv "B") (sortP (fv "u"))) = _ at r
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv, hA, hB,
      Option.bind_some] at r
    cases h : formalL i.assign "u" with
    | none => simp [h] at r
    | some u => exact ⟨u, rfl⟩
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ A B (.sort u)) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "A") (fv "B") (sortP (fv "u"))) = _
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv, hA, hB, hu,
      Option.bind_some, Option.map_some])
  have h1 := prem ih ⟨1, by decide⟩ hH (j' := eqJ e f A) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "e") (fv "f") (fv "A")) = _
    simp only [readCall_eqC, readExpr_fv_nil, he, hf, hA, Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.defeqDF h0 h1

theorem beta_sound (i : Instance model leanDecls leanRows[rowOp 8] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign
      (eqC (ap "lean:app" [lamP (fv "A") "e", fv "a"]) (inst "e" (fv "a")) (inst "B" (fv "a"))) =
        some j := i.concl
  simp only [readCall_eqC, readExpr_app, readExpr_lam_nil, readExpr_inst_nil, readExpr_fv_nil,
    Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨_, ⟨A, hA, e, he, rfl⟩, a, ha, rfl⟩, _, ⟨e', he', a', ha', rfl⟩, _,
    ⟨B, hB, a'', ha'', rfl⟩, rfl⟩ := hc
  obtain rfl := Option.some.inj (he.symm.trans he')
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain rfl := Option.some.inj (ha.symm.trans ha'')
  have h0 := prem ih ⟨0, by decide⟩
    (row_hyps_binder _ i ⟨0, by decide⟩ rfl rfl hA hH) (j' := eqJ e e B) (by
      show readCall model leanDecls ["x"] i.assign
        (eqC (inst "e" (fv "x")) (inst "e" (fv "x")) (inst "B" (fv "x"))) = _
      simp only [readCall_eqC, readExpr_inst_x, he, hB, Option.bind_some, Option.map_some])
  have h1 := prem ih ⟨1, by decide⟩ hH (j' := eqJ a a A) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "a") (fv "a") (fv "A")) = _
    simp only [readCall_eqC, readExpr_fv_nil, ha, hA, Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.beta h0 h1

theorem eta_sound (i : Instance model leanDecls leanRows[rowOp 9] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign
      (eqC (ap "lean:lam" [fv "A", bind "x" (ap "lean:app" [fv "e", fv "x"])]) (fv "e")
        (piP (fv "A") "B")) = some j := i.concl
  simp only [readCall_eqC, readExpr_eta i.assign "A" "e" (by decide), readExpr_fv_nil,
    readExpr_pi_nil, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨_, ⟨A, hA, e, he, rfl⟩, e', he', _, ⟨A', hA', B, hB, rfl⟩, rfl⟩ := hc
  obtain rfl := Option.some.inj (he.symm.trans he')
  obtain rfl := Option.some.inj (hA.symm.trans hA')
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ e e (.forallE A B)) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "e") (fv "e") (piP (fv "A") "B")) = _
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_pi_nil, he, hA, hB, Option.bind_some,
      Option.map_some])
  exact VEnv.IsDefEq.eta h0

theorem proofIrrel_sound (i : Instance model leanDecls leanRows[rowOp 10] j)
    (ih : PremisesSound env U (n := n) (H := H) _ i) (hH : H = hyps Γ) : Sem env U Γ j := by
  have hc : readCall model leanDecls [] i.assign (eqC (fv "h") (fv "k") (fv "p")) = some j :=
    i.concl
  simp only [readCall_eqC, readExpr_fv_nil, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hc
  obtain ⟨h, hh, k, hk, p, hp, rfl⟩ := hc
  have h0 := prem ih ⟨0, by decide⟩ hH (j' := eqJ p p (.sort .zero)) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "p") (fv "p") (sortP (ap "lean:zero" []))) = _
    simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_zero, hp,
      Option.bind_some, Option.map_some])
  have h1 := prem ih ⟨1, by decide⟩ hH (j' := eqJ h h p) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "h") (fv "h") (fv "p")) = _
    simp only [readCall_eqC, readExpr_fv_nil, hh, hp, Option.bind_some, Option.map_some])
  have h2 := prem ih ⟨2, by decide⟩ hH (j' := eqJ k k p) (by
    show readCall model leanDecls [] i.assign
      (eqC (fv "k") (fv "k") (fv "p")) = _
    simp only [readCall_eqC, readExpr_fv_nil, hk, hp, Option.bind_some, Option.map_some])
  exact VEnv.IsDefEq.proofIrrel h0 h1 h2

end Rows

/-- Soundness of a row instance, given its premises. -/
theorem rows_sound {n : ℕ} {H : List LJ} {j : LJ} {Γ : List VExpr} :
    (o : Fin leanRows.length) → (i : Instance model leanDecls leanRows[o] j) →
    PremisesSound env U (n := n) (H := H) o i → H = hyps Γ → Sem env U Γ j
  | ⟨0, _⟩, i, ih, hH => var_sound i ih hH
  | ⟨1, _⟩, i, ih, hH => symm_sound i ih hH
  | ⟨2, _⟩, i, ih, hH => trans_sound i ih hH
  | ⟨3, _⟩, i, ih, hH => sortEq_sound i ih hH
  | ⟨4, _⟩, i, ih, hH => app_sound i ih hH
  | ⟨5, _⟩, i, ih, hH => lam_sound i ih hH
  | ⟨6, _⟩, i, ih, hH => pi_sound i ih hH
  | ⟨7, _⟩, i, ih, hH => conv_sound i ih hH
  | ⟨8, _⟩, i, ih, hH => beta_sound i ih hH
  | ⟨9, _⟩, i, ih, hH => eta_sound i ih hH
  | ⟨10, _⟩, i, ih, hH => proofIrrel_sound i ih hH
  | ⟨k + 11, h⟩, _, _, _ => absurd (show k + 11 < 11 from h) (by omega)

theorem getD_lt {l : List VLevel} {i : ℕ} (h : i < l.length) : l.getD i .zero = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Soundness of an environment instance, given its premises. -/
theorem env_sound {n : ℕ} {H : List LJ} {j : LJ} {Γ : List VExpr} (o : EnvOp)
    (i : (envSignature env U).Inst o (Γ := n) j)
    (ih : ∀ s,
      ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inr o, i⟩) s).hyps =
          hyps Γ →
        Sem env U Γ
          ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inr o, i⟩) s).concl)
    (hH : H = hyps Γ) : Sem env U Γ j := by
  cases o with
  | const c k =>
      obtain ⟨⟨ci, ls, ls'⟩, hc, _, uv, l1, l2, rfl⟩ := i
      have lv : ∀ (s : Fin k), (ls.getD s .zero).WF U ∧ (ls'.getD s .zero).WF U ∧
          ls.getD s .zero ≈ ls'.getD s .zero := fun s => ih s hH
      refine VEnv.IsDefEq.constDF hc (fun l hl => ?_) (fun l hl => ?_) (l1.trans uv.symm) ?_
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hl
        have := (lv ⟨idx, l1 ▸ hidx⟩).1
        rwa [getD_lt hidx] at this
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hl
        have := (lv ⟨idx, l2 ▸ hidx⟩).2.1
        rwa [getD_lt hidx] at this
      · refine List.forall₂_iff_get.mpr ⟨l1.trans l2.symm, fun idx h1 h2 => ?_⟩
        have := (lv ⟨idx, l1 ▸ h1⟩).2.2
        rwa [getD_lt h1, getD_lt h2] at this
  | defeq k =>
      obtain ⟨⟨df, ls⟩, hd, _, _, _, uv, l, rfl⟩ := i
      refine VEnv.IsDefEq.extra hd (fun m hm => ?_) (l.trans uv.symm)
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
      have := (show (ls.getD idx .zero).WF U ∧ _ from ih ⟨idx, l ▸ hidx⟩ hH).1
      rwa [getD_lt hidx] at this
  | level =>
      obtain ⟨⟨l, l'⟩, w, w', e, rfl⟩ := i
      exact ⟨w, w', e⟩

/-- **Soundness**: whatever the hypothetical signature derives from the hypotheses of a context
holds in lean4lean in that context. -/
theorem sound : ∀ {p : Sequent (judgments model leanDecls)} (_ : Derives env U p)
    {Γ : List VExpr}, p.hyps = hyps Γ → Sem env U Γ p.concl
  | _, .node (.inl x) _, _, hH => by
      obtain ⟨i, A, e, h⟩ := hyps_var (Var.transport hH rfl x)
      rw [e]
      exact ⟨i, rfl, h⟩
  | _, .node (.inr ⟨.inl o, i⟩) ps, _, hH => rows_sound o i (fun s _ h => sound (ps s) h) hH
  | _, .node (.inr ⟨.inr o, i⟩) ps, _, hH => env_sound o i (fun s h => sound (ps s) h) hH

/-! ## Completeness -/

/-- An assignment of formals by name. -/
def asg : List (String × ℕ × LVal) → Assign model.Val
  | [] => fun _ => none
  | (y, v) :: l => fun z => if z = y then some v else asg l z

theorem forall_slots {r : Inference} {P : Leaf → Prop}
    (h : ∀ s : Fin (slots r).length, P (slots r)[s]) : ∀ l ∈ slots r, P l := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
  exact h ⟨k, hk⟩

theorem seq_ext {p q : Sequent (judgments model leanDecls)} (hv : p.vars = q.vars)
    (hh : p.hyps = q.hyps) (hc : p.concl = q.concl) : p = q := by
  obtain ⟨v, H, c⟩ := p
  obtain ⟨v', H', c'⟩ := q
  dsimp only at hv hh hc
  subst hv hh hc
  rfl

/-- A row's premise sequent, when its parts are known. -/
theorem hyp_eq {n : ℕ} {H : List LJ} {j : LJ} (o : Fin leanRows.length)
    (i : Instance model leanDecls leanRows[o] j) (s : Fin (slots leanRows[o]).length)
    {n' : ℕ} {H' : List LJ} {j' : LJ}
    (hv : contexts.extAll n (((slots leanRows[o])[s].scope.map Prod.snd).reverse) = n')
    (hh : ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).hyps =
      H')
    (hr : readCall model leanDecls (names (slots leanRows[o])[s].scope) i.assign
      (slots leanRows[o])[s].call = some j') :
    (leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s =
      ⟨n', H', j'⟩ :=
  seq_ext hv hh (Option.some.inj ((row_premise (env := env) (U := U) o i s).symm.trans hr))

/-- A derivation of a row's premise, from one of its sequent. -/
def premiseD {n : ℕ} {H : List LJ} {j : LJ} (o : Fin leanRows.length)
    (i : Instance model leanDecls leanRows[o] j) (s : Fin (slots leanRows[o]).length)
    {n' : ℕ} {H' : List LJ} {j' : LJ}
    (hv : contexts.extAll n (((slots leanRows[o])[s].scope.map Prod.snd).reverse) = n')
    (hh : ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).hyps =
      H')
    (hr : readCall model leanDecls (names (slots leanRows[o])[s].scope) i.assign
      (slots leanRows[o])[s].call = some j') (d : Derives env U ⟨n', H', j'⟩) :
    Derives env U ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s) :=
  cast (congrArg (Derives env U) (hyp_eq o i s hv hh hr).symm) d

/-- A row instance with derivations of its premises. -/
def rowNode {n : ℕ} {H : List LJ} {j : LJ} (o : Fin leanRows.length)
    (i : Instance model leanDecls leanRows[o] j)
    (ps : ∀ s : Fin (slots leanRows[o]).length,
      Derives env U
        ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s)) :
    Derives env U ⟨n, H, j⟩ :=
  .node (.inr ⟨.inl o, i⟩) ps

/-! ### The rows' instances -/

/-- `Var` at its judgment. -/
def varInst (x T : VExpr) :
    Instance model leanDecls varRow (eqJ x x T) where
  assign := asg [("x", 0, .expr x), ("T", 0, .expr T)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (fv "x") (fv "x") (fv "T")) = _
    simp only [readCall_eqC, readExpr_fv_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Symm` at its judgment. -/
def symmInst (a b T : VExpr) :
    Instance model leanDecls symmRow (eqJ b a T) where
  assign := asg [("a", 0, .expr a), ("b", 0, .expr b), ("T", 0, .expr T)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (fv "b") (fv "a") (fv "T")) = _
    simp only [readCall_eqC, readExpr_fv_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Trans` at its judgment. -/
def transInst (a b c T : VExpr) :
    Instance model leanDecls transRow (eqJ a c T) where
  assign := asg [("a", 0, .expr a), ("b", 0, .expr b), ("c", 0, .expr c), ("T", 0, .expr T)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (fv "a") (fv "c") (fv "T")) = _
    simp only [readCall_eqC, readExpr_fv_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `SortEq` at its judgment. -/
def sortEqInst (l m : VLevel) :
    Instance model leanDecls sortEqRow (eqJ (.sort l) (.sort m) (.sort (.succ l))) where
  assign := asg [("l", 0, .level l), ("m", 0, .level m)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (sortP (fv "l")) (sortP (fv "m")) (sortP (ap "lean:succ" [fv "l"]))) = _
    simp only [readCall_eqC, readExpr_sort, readLevel_fv, readLevel_succ]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `App` at its judgment. -/
def appInst (f g a c A B : VExpr) :
    Instance model leanDecls appRow (eqJ (.app f a) (.app g c) (B.inst a)) where
  assign := asg [("f", 0, .expr f), ("g", 0, .expr g), ("a", 0, .expr a), ("c", 0, .expr c),
      ("A", 0, .expr A), ("B", 1, .expr B)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (ap "lean:app" [fv "f", fv "a"]) (ap "lean:app" [fv "g", fv "c"])
      (inst "B" (fv "a"))) = _
    simp only [readCall_eqC, readExpr_app, readExpr_inst_nil, readExpr_fv_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Lam` at its judgment. -/
def lamInst (A C b d B : VExpr) (u : VLevel) :
    Instance model leanDecls lamRow (eqJ (.lam A b) (.lam C d) (.forallE A B)) where
  assign := asg [("A", 0, .expr A), ("C", 0, .expr C), ("u", 0, .level u), ("b", 1, .expr b),
      ("d", 1, .expr d), ("B", 1, .expr B)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (lamP (fv "A") "b") (lamP (fv "C") "d") (piP (fv "A") "B")) = _
    simp only [readCall_eqC, readExpr_lam_nil, readExpr_pi_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Pi` at its judgment. -/
def piInst (A C b d : VExpr) (u v : VLevel) :
    Instance model leanDecls piRow (eqJ (.forallE A b) (.forallE C d) (.sort (.imax u v))) where
  assign := asg [("A", 0, .expr A), ("C", 0, .expr C), ("u", 0, .level u), ("v", 0, .level v),
      ("b", 1, .expr b), ("d", 1, .expr d)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (piP (fv "A") "b") (piP (fv "C") "d")
      (sortP (ap "lean:imax" [fv "u", fv "v"]))) = _
    simp only [readCall_eqC, readExpr_pi_nil, readExpr_sort, readLevel_imax, readLevel_fv]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Conv` at its judgment. -/
def convInst (A B e f : VExpr) (u : VLevel) :
    Instance model leanDecls convRow (eqJ e f B) where
  assign := asg [("A", 0, .expr A), ("B", 0, .expr B), ("u", 0, .level u), ("e", 0, .expr e),
      ("f", 0, .expr f)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (fv "e") (fv "f") (fv "B")) = _
    simp only [readCall_eqC, readExpr_fv_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Beta` at its judgment. -/
def betaInst (A e B a : VExpr) :
    Instance model leanDecls betaRow (eqJ (.app (.lam A e) a) (e.inst a) (B.inst a)) where
  assign := asg [("A", 0, .expr A), ("e", 1, .expr e), ("B", 1, .expr B), ("a", 0, .expr a)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (ap "lean:app" [lamP (fv "A") "e", fv "a"]) (inst "e" (fv "a"))
      (inst "B" (fv "a"))) = _
    simp only [readCall_eqC, readExpr_app, readExpr_lam_nil, readExpr_inst_nil, readExpr_fv_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Eta` at its judgment. -/
def etaInst (e A B : VExpr) :
    Instance model leanDecls etaRow (eqJ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B)) where
  assign := asg [("e", 0, .expr e), ("A", 0, .expr A), ("B", 1, .expr B)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (ap "lean:lam" [fv "A", bind "x" (ap "lean:app" [fv "e", fv "x"])]) (fv "e")
      (piP (fv "A") "B")) = _
    simp only [readCall_eqC, readExpr_eta _ "A" "e" (by decide), readExpr_fv_nil, readExpr_pi_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-- `ProofIrrel` at its judgment. -/
def proofIrrelInst (p h k : VExpr) :
    Instance model leanDecls proofIrrelRow (eqJ h k p) where
  assign := asg [("p", 0, .expr p), ("h", 0, .expr h), ("k", 0, .expr k)]
  concl := by
    show readCall model leanDecls [] _
      (eqC (fv "h") (fv "k") (fv "p")) = _
    simp only [readCall_eqC, readExpr_fv_nil]
    rfl
  premises := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨k + 3, h⟩ => absurd (show k + 3 < 3 from h) (by omega)
  facts := forall_slots fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨k + 3, h⟩ => absurd (show k + 3 < 3 from h) (by omega)
  conditions _ hc := absurd hc List.not_mem_nil

/-! ### The rows' derivations -/

section Derivations

variable {n : ℕ} {Γ : List VExpr}

/-- A derivation by `Var`. -/
def varD {i : ℕ} {A : VExpr} (x : Var (hyps Γ) (lookupJ (.bvar i) A)) :
    Derives env U ⟨n, hyps Γ, eqJ (.bvar i) (.bvar i) A⟩ :=
  rowNode (rowOp 0) (varInst (.bvar i) A) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := lookupJ (.bvar i) A) rfl rfl
        (by
          show readCall model leanDecls [] _
            (lookupC (fv "x") (fv "T")) = _
          simp only [readCall_lookupC, readExpr_fv_nil]
          rfl) (TSignature.hyp _ x)
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)

/-- A derivation by `Symm`. -/
def symmD {a b T : VExpr} (d0 : Derives env U ⟨n, hyps Γ, eqJ a b T⟩) :
    Derives env U ⟨n, hyps Γ, eqJ b a T⟩ :=
  rowNode (rowOp 1) (symmInst a b T) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ a b T) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "a") (fv "b") (fv "T")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d0
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)

/-- A derivation by `Trans`. -/
def transD {a b c T : VExpr} (d0 : Derives env U ⟨n, hyps Γ, eqJ a b T⟩)
    (d1 : Derives env U ⟨n, hyps Γ, eqJ b c T⟩) :
    Derives env U ⟨n, hyps Γ, eqJ a c T⟩ :=
  rowNode (rowOp 2) (transInst a b c T) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ a b T) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "a") (fv "b") (fv "T")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d0
    | ⟨1, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ b c T) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "b") (fv "c") (fv "T")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d1
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)

/-- A derivation by `SortEq`. -/
def sortEqD {l m : VLevel} (d0 : Derives env U ⟨n, hyps Γ, levelJ l m⟩) :
    Derives env U ⟨n, hyps Γ, eqJ (.sort l) (.sort m) (.sort (.succ l))⟩ :=
  rowNode (rowOp 3) (sortEqInst l m) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := levelJ l m) rfl rfl
        (by
          show readCall model leanDecls [] _
            (levelC (fv "l") (fv "m")) = _
          simp only [readCall_levelC, readLevel_fv]
          rfl) d0
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)

/-- A derivation by `App`. -/
def appD {f g a c A B : VExpr}
    (d0 : Derives env U ⟨n, hyps Γ, eqJ f g (.forallE A B)⟩)
    (d1 : Derives env U ⟨n, hyps Γ, eqJ a c A⟩) :
    Derives env U ⟨n, hyps Γ, eqJ (.app f a) (.app g c) (B.inst a)⟩ :=
  rowNode (rowOp 4) (appInst f g a c A B) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ f g (.forallE A B)) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "f") (fv "g") (piP (fv "A") "B")) = _
          simp only [readCall_eqC, readExpr_fv_nil, readExpr_pi_nil]
          rfl) d0
    | ⟨1, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ a c A) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "a") (fv "c") (fv "A")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d1
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)

/-- A derivation by `Lam`. -/
def lamD {A C b d B : VExpr} {u : VLevel}
    (d0 : Derives env U ⟨n, hyps Γ, eqJ A C (.sort u)⟩)
    (d1 : Derives env U ⟨n + 1, hyps (A :: Γ), eqJ b d B⟩) :
    Derives env U ⟨n, hyps Γ, eqJ (.lam A b) (.lam C d) (.forallE A B)⟩ :=
  rowNode (rowOp 5) (lamInst A C b d B u) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ A C (.sort u)) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "A") (fv "C") (sortP (fv "u"))) = _
          simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv]
          rfl) d0
    | ⟨1, _⟩ => premiseD _ _ _ (n' := n + 1) (H' := hyps (A :: Γ)) (j' := eqJ b d B) rfl
        (row_hyps_binder _ _ ⟨1, by decide⟩ rfl rfl rfl rfl)
        (by
          show readCall model leanDecls ["x"] _
            (eqC (inst "b" (fv "x")) (inst "d" (fv "x")) (inst "B" (fv "x"))) = _
          simp only [readCall_eqC, readExpr_inst_x]
          rfl) d1
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)

/-- A derivation by `Pi`. -/
def piD {A C b d : VExpr} {u v : VLevel}
    (d0 : Derives env U ⟨n, hyps Γ, eqJ A C (.sort u)⟩)
    (d1 : Derives env U ⟨n + 1, hyps (A :: Γ), eqJ b d (.sort v)⟩) :
    Derives env U ⟨n, hyps Γ, eqJ (.forallE A b) (.forallE C d) (.sort (.imax u v))⟩ :=
  rowNode (rowOp 6) (piInst A C b d u v) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ A C (.sort u)) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "A") (fv "C") (sortP (fv "u"))) = _
          simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv]
          rfl) d0
    | ⟨1, _⟩ => premiseD _ _ _ (n' := n + 1) (H' := hyps (A :: Γ)) (j' := eqJ b d (.sort v)) rfl
        (row_hyps_binder _ _ ⟨1, by decide⟩ rfl rfl rfl rfl)
        (by
          show readCall model leanDecls ["x"] _
            (eqC (inst "b" (fv "x")) (inst "d" (fv "x")) (sortP (fv "v"))) = _
          simp only [readCall_eqC, readExpr_inst_x, readExpr_sort, readLevel_fv]
          rfl) d1
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)

/-- A derivation by `Conv`. -/
def convD {A B e f : VExpr} {u : VLevel}
    (d0 : Derives env U ⟨n, hyps Γ, eqJ A B (.sort u)⟩)
    (d1 : Derives env U ⟨n, hyps Γ, eqJ e f A⟩) :
    Derives env U ⟨n, hyps Γ, eqJ e f B⟩ :=
  rowNode (rowOp 7) (convInst A B e f u) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ A B (.sort u)) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "A") (fv "B") (sortP (fv "u"))) = _
          simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_fv]
          rfl) d0
    | ⟨1, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ e f A) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "e") (fv "f") (fv "A")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d1
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)

/-- A derivation by `Beta`. -/
def betaD {A e B a : VExpr}
    (d0 : Derives env U ⟨n + 1, hyps (A :: Γ), eqJ e e B⟩)
    (d1 : Derives env U ⟨n, hyps Γ, eqJ a a A⟩) :
    Derives env U ⟨n, hyps Γ, eqJ (.app (.lam A e) a) (e.inst a) (B.inst a)⟩ :=
  rowNode (rowOp 8) (betaInst A e B a) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n + 1) (H' := hyps (A :: Γ)) (j' := eqJ e e B) rfl
        (row_hyps_binder _ _ ⟨0, by decide⟩ rfl rfl rfl rfl)
        (by
          show readCall model leanDecls ["x"] _
            (eqC (inst "e" (fv "x")) (inst "e" (fv "x")) (inst "B" (fv "x"))) = _
          simp only [readCall_eqC, readExpr_inst_x]
          rfl) d0
    | ⟨1, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ a a A) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "a") (fv "a") (fv "A")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d1
    | ⟨k + 2, h⟩ => absurd (show k + 2 < 2 from h) (by omega)

/-- A derivation by `Eta`. -/
def etaD {e A B : VExpr} (d0 : Derives env U ⟨n, hyps Γ, eqJ e e (.forallE A B)⟩) :
    Derives env U ⟨n, hyps Γ, eqJ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B)⟩ :=
  rowNode (rowOp 9) (etaInst e A B) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ e e (.forallE A B)) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "e") (fv "e") (piP (fv "A") "B")) = _
          simp only [readCall_eqC, readExpr_fv_nil, readExpr_pi_nil]
          rfl) d0
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)

/-- A derivation by `ProofIrrel`. -/
def proofIrrelD {p h k : VExpr} (d0 : Derives env U ⟨n, hyps Γ, eqJ p p (.sort .zero)⟩)
    (d1 : Derives env U ⟨n, hyps Γ, eqJ h h p⟩) (d2 : Derives env U ⟨n, hyps Γ, eqJ k k p⟩) :
    Derives env U ⟨n, hyps Γ, eqJ h k p⟩ :=
  rowNode (rowOp 10) (proofIrrelInst p h k) fun
    | ⟨0, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ p p (.sort .zero)) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "p") (fv "p") (sortP (ap "lean:zero" []))) = _
          simp only [readCall_eqC, readExpr_fv_nil, readExpr_sort, readLevel_zero]
          rfl) d0
    | ⟨1, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ h h p) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "h") (fv "h") (fv "p")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d1
    | ⟨2, _⟩ => premiseD _ _ _ (n' := n) (H' := hyps Γ) (j' := eqJ k k p) rfl rfl
        (by
          show readCall model leanDecls [] _
            (eqC (fv "k") (fv "k") (fv "p")) = _
          simp only [readCall_eqC, readExpr_fv_nil]
          rfl) d2
    | ⟨k + 3, h⟩ => absurd (show k + 3 < 3 from h) (by omega)

end Derivations

/-! ### The environment's derivations -/

/-- A derivation of `level(l, l')` by the level axioms. -/
def levelD {n : ℕ} {H : List LJ} {l l' : VLevel} (w : l.WF U) (w' : l'.WF U) (e : l ≈ l') :
    Derives env U ⟨n, H, levelJ l l'⟩ :=
  .node (.inr ⟨.inr .level, ⟨(l, l'), w, w', e, rfl⟩⟩) fun s => nomatch s

theorem getD_wf {ls : List VLevel} (w : ∀ l ∈ ls, l.WF U) {i : ℕ} (h : i < ls.length) :
    (ls.getD i .zero).WF U := by
  rw [getD_lt h]
  exact w _ (List.getElem_mem h)

/-- A derivation by a constant of the environment. -/
def constD (closed : LeanCore.EnvClosed env) {n : ℕ} {H : List LJ} {c : Name} {ci : VConstant}
    {ls ls' : List VLevel} (hc : env.constants c = some ci) (w : ∀ l ∈ ls, l.WF U)
    (w' : ∀ l ∈ ls', l.WF U) (hl : ls.length = ci.uvars) (e : List.Forall₂ (· ≈ ·) ls ls') :
    Derives env U ⟨n, H, eqJ (.const c ls) (.const c ls') (ci.type.instL ls)⟩ :=
  have e' := List.forall₂_iff_get.mp e
  .node (.inr ⟨.inr (.const c ci.uvars), ⟨(ci, ls, ls'), hc, closed.constants c ci hc, rfl, hl,
      e'.1.symm.trans hl, rfl⟩⟩) fun (s : Fin ci.uvars) =>
    have h1 : s.1 < ls.length := by rw [hl]; exact s.2
    have h2 : s.1 < ls'.length := e'.1 ▸ h1
    levelD (getD_wf w h1) (getD_wf w' h2) (by rw [getD_lt h1, getD_lt h2]; exact e'.2 _ h1 h2)

/-- A derivation by a definitional equation of the environment. -/
def extraD (closed : LeanCore.EnvClosed env) {n : ℕ} {H : List LJ} {df : VDefEq} {ls : List VLevel}
    (hd : env.defeqs df) (w : ∀ l ∈ ls, l.WF U) (hl : ls.length = df.uvars) :
    Derives env U ⟨n, H, eqJ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)⟩ :=
  .node (.inr ⟨.inr (.defeq df.uvars), ⟨(df, ls), hd, (closed.defeqs df hd).1,
      (closed.defeqs df hd).2.1, (closed.defeqs df hd).2.2, rfl, hl, rfl⟩⟩)
    fun (s : Fin df.uvars) =>
    have h1 : s.1 < ls.length := by rw [hl]; exact s.2
    levelD (getD_wf w h1) (getD_wf w h1) rfl

/-- **Completeness**: whatever lean4lean derives in a context, the hypothetical signature derives
from the hypotheses of that context, in any number of variables. -/
theorem complete (closed : LeanCore.EnvClosed env) {Γ : List VExpr} {e e' A : VExpr}
    (h : env.IsDefEq U Γ e e' A) (n : ℕ) : Nonempty (Derives env U ⟨n, hyps Γ, eqJ e e' A⟩) := by
  induction h generalizing n with
  | bvar h =>
      obtain ⟨x⟩ := lookup_var h
      exact ⟨varD x⟩
  | symm _ ih =>
      obtain ⟨d0⟩ := ih n
      exact ⟨symmD d0⟩
  | trans _ _ ih0 ih1 =>
      obtain ⟨d0⟩ := ih0 n
      obtain ⟨d1⟩ := ih1 n
      exact ⟨transD d0 d1⟩
  | sortDF w w' e => exact ⟨sortEqD (levelD w w' e)⟩
  | constDF hc w w' hl e => exact ⟨constD closed hc w w' hl e⟩
  | appDF _ _ ih0 ih1 =>
      obtain ⟨d0⟩ := ih0 n
      obtain ⟨d1⟩ := ih1 n
      exact ⟨appD d0 d1⟩
  | lamDF _ _ ih0 ih1 =>
      obtain ⟨d0⟩ := ih0 n
      obtain ⟨d1⟩ := ih1 (n + 1)
      exact ⟨lamD d0 d1⟩
  | forallEDF _ _ ih0 ih1 =>
      obtain ⟨d0⟩ := ih0 n
      obtain ⟨d1⟩ := ih1 (n + 1)
      exact ⟨piD d0 d1⟩
  | defeqDF _ _ ih0 ih1 =>
      obtain ⟨d0⟩ := ih0 n
      obtain ⟨d1⟩ := ih1 n
      exact ⟨convD d0 d1⟩
  | beta _ _ ih0 ih1 =>
      obtain ⟨d0⟩ := ih0 (n + 1)
      obtain ⟨d1⟩ := ih1 n
      exact ⟨betaD d0 d1⟩
  | eta _ ih =>
      obtain ⟨d0⟩ := ih n
      exact ⟨etaD d0⟩
  | proofIrrel _ _ _ ih0 ih1 ih2 =>
      obtain ⟨d0⟩ := ih0 n
      obtain ⟨d1⟩ := ih1 n
      obtain ⟨d2⟩ := ih2 n
      exact ⟨proofIrrelD d0 d1 d2⟩
  | extra hd w hl => exact ⟨extraD closed hd w hl⟩

/-! ## Adequacy -/

/-- **Lean's hypothetical form is adequate**: in a context `Γ`, read as hypotheses, the
hypothetical signature derives `eq(e, e', A)` exactly when lean4lean derives `Γ ⊢ e ≡ e' : A`. -/
theorem derives_iff_isDefEq (closed : LeanCore.EnvClosed env) (Γ : List VExpr) (e e' A : VExpr) :
    Nonempty (Derives env U ⟨Γ.length, hyps Γ, eqJ e e' A⟩) ↔ env.IsDefEq U Γ e e' A :=
  ⟨fun ⟨d⟩ => sound d rfl, fun h => complete closed h _⟩

/-- **The hypothetical form and the contexts-as-terms form agree**: the flattening that sends
`|Γ| ; hyps Γ ⊢ eq(e, e', A)` to `LeanPres`'s judgment `(lean.eq G e e' A)`, the context written
as a term in distinct names, preserves and reflects derivability. -/
theorem derives_iff_leanPres [DecidablePred env.defeqs] (closed : LeanCore.EnvClosed env)
    (fr : LogicalFramework.Frame) {ns : List ℕ} {Γ : List VExpr} (nodup : ns.Nodup)
    (len : ns.length = Γ.length) (e e' A : VExpr) :
    Nonempty (Derives env U ⟨Γ.length, hyps Γ, eqJ e e' A⟩) ↔
      ∃ gs : List LogicalFramework.Tm, (∀ g ∈ gs, LogicalFramework.IsGiven g) ∧
        Derivable (LeanCore.leanPres env U fr) gs (LeanCore.encEq ns Γ e e' A) :=
  (derives_iff_isDefEq closed Γ e e' A).trans
    (LeanCore.derivable_iff_isDefEq closed fr nodup len e e' A).symm

/-! ## The flattening is no morphism of telescope signatures -/

theorem hyps_length : ∀ Γ : List VExpr, (hyps Γ).length = Γ.length
  | [] => rfl
  | _ :: Γ => by rw [hyps, List.length_cons, List.length_map, hyps_length Γ, List.length_cons]

/-- A morphism of telescope signatures keeps the hypotheses of every sequent, encoded: a context
of `k` variables stays `k` hypotheses. -/
theorem toMap_hyps_length {Kd : Judgments contexts} {τ : TSignature contexts Kd}
    (φ : TMorphism (leanSignature env U) τ) (Γ : List VExpr) (n : ℕ) (j : LJ) :
    ((φ.toMap weakening.wk).judgment ⟨n, hyps Γ, j⟩).hyps.length = Γ.length :=
  (List.length_map _).trans (hyps_length Γ)

/-- **No adequate morphism of telescope signatures flattens Lean's binders**: into a signature
whose schemas assume no hypotheses (contexts as terms), no morphism from the hypothetical signature
is adequate, since `Lam`'s binder slot assumes `lookup(x, A)` and an adequate morphism reads it from
a target slot assuming as many hypotheses (`TMorphism.length_assumes`). -/
theorem not_adequate_of_assumes_nil {Kd : Judgments contexts} {τ : TSignature contexts Kd}
    (hτ : ∀ {o : τ.Op} {Γ : ℕ} {j : Kd.J Γ} (i : τ.Inst o j) (s : τ.Slot o), τ.assumes i s = [])
    (φ : TMorphism (leanSignature env U) τ) : ¬ φ.toPMorphism.Adequate := by
  intro ad
  let i : (leanSignature env U).Inst (.inl (rowOp 5)) (Γ := (0 : ℕ))
      (eqJ (.lam (.sort .zero) (.bvar 0)) (.lam (.sort .zero) (.bvar 0))
        (.forallE (.sort .zero) (.sort .zero))) :=
    lamInst (.sort .zero) (.sort .zero) (.bvar 0) (.bvar 0) (.sort .zero) .zero
  obtain ⟨t, ht⟩ := (ad.positions (j := ⟨(0 : ℕ), _⟩) ⟨.inl (rowOp 5), i⟩).2 ⟨1, by decide⟩
  have hl := φ.length_assumes (Γ := (0 : ℕ)) (o := .inl (rowOp 5)) i t
  rw [hτ (φ.inst i) t] at hl
  change 0 = ((leanSignature env U).assumes (o := .inl (rowOp 5)) (Γ := (0 : ℕ)) i
    (φ.slot (.inl (rowOp 5)) t)).length at hl
  rw [show φ.slot (.inl (rowOp 5)) t = ⟨1, by decide⟩ from ht] at hl
  exact absurd hl (show (0 : ℕ) ≠ 1 by omega)

/-! ## Controls -/

namespace Controls

/-- `Sort 0` in a context of one variable: `λ (x : Sort 0). x ≡ λ (x : Sort 0). x : Sort 0 → Sort 0`
in the empty context, by `Lam`, whose binder slot derives `eq(x, x, Sort 0)` by `Var` from the
hypothesis `lookup(x, Sort 0)` the slot assumes. -/
def identityDerivation :
    Derives env U ⟨(0 : ℕ), [], eqJ (.lam (.sort .zero) (.bvar 0)) (.lam (.sort .zero) (.bvar 0))
      (.forallE (.sort .zero) (VExpr.sort .zero).lift)⟩ :=
  lamD (Γ := []) (u := .succ .zero) (sortEqD (levelD trivial trivial rfl))
    (varD (Γ := [.sort .zero]) (i := 0) .here)

/-- Positive: the identity on `Sort 0` is derivable. -/
theorem identity_derivable :
    Nonempty (Derives env U ⟨(0 : ℕ), [], eqJ (.lam (.sort .zero) (.bvar 0))
      (.lam (.sort .zero) (.bvar 0)) (.forallE (.sort .zero) (VExpr.sort .zero).lift)⟩) :=
  ⟨identityDerivation⟩

/-- Positive: soundness reads it back as lean4lean's judgment. -/
theorem identity_isDefEq :
    env.IsDefEq U [] (.lam (.sort .zero) (.bvar 0)) (.lam (.sort .zero) (.bvar 0))
      (.forallE (.sort .zero) (VExpr.sort .zero).lift) :=
  sound (identityDerivation (env := env) (U := U)) (Γ := []) rfl

/-- Negative, the hypothesis outside its slot: without hypotheses no `lookup` judgment is
derivable, in any number of variables. -/
theorem lookup_not_derivable (n : ℕ) (x A : VExpr) :
    IsEmpty (Derives env U ⟨n, [], lookupJ x A⟩) :=
  ⟨fun d => by
    obtain ⟨_, _, h⟩ := sem_lookupJ.mp (sound d (Γ := []) rfl)
    nomatch h⟩

/-- Negative, the level axioms: `level(0, 1)` is not derivable. -/
theorem level_not_derivable (n : ℕ) :
    IsEmpty (Derives env U ⟨n, [], levelJ .zero (.succ .zero)⟩) :=
  ⟨fun d => by
    obtain ⟨_, _, e⟩ := sem_levelJ.mp (sound d (Γ := []) rfl)
    exact absurd (congrFun e []) (by decide)⟩

end Controls

end Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
