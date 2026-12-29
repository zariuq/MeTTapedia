module

public import Mettapedia.Machines.Places.LeanHeadService
public import Mettapedia.Machines.Places.SpineCongruence
import all Lean.Level

/-!
# Instantiated-motive recursors, level-instantiated projections, and dependent field transport

This module strengthens `Mettapedia.Machines.Places.LeanHeadService` and
`Mettapedia.Machines.Places.SpineCongruence` for ordinary Lean data evaluation
over arbitrary ambient contexts `Γ : List LocalDecl` (including `.ldecl` local
definitions), with **zero unique-typing assumption**, **zero Pi-injectivity
postulate**, **zero type-constructor injectivity postulate**, and **zero runtime
receipt validation**.

## Architecture & Explicit Boundaries

1. **Section 1 — Instantiated-motive repeated major-premise reduction & `ι`-firing:**
   Explicitly separates two layers:
   * **Regime 1A (Arbitrary dependent motive — `TypedDefEq` at `recRet[preArgs, major]`):**
     Works under `RecRuleCoreAdmitted` with **zero restriction on declared `recRet`**
     (covering real dependent Lean recursors such as `Nat.rec`, `Bool.rec`, and
     `List.rec` whose declared `recRet = .app (.bvar mIdx) (.bvar 0)` fails
     `RecRuleAdmitted.ret_transferable`).
     - `rec_ret_congr_of_major_defeq`, `rec_major_steps_typed_sound`,
       `rec_major_steps_of_comparedLeftSpine`: multi-step major-premise reduction
       `major ↦* major'` yields `TypedDefEq` at `recRet[major :: preArgs.reverse]`
       together with return-type congruence `recRet[major] ≡ recRet[major'] : Sort recRetLvl`
       via `SpineCongruence.LocalDomainFn`.
     - `rec_major_steps_and_fire_typed_sound`, `rec_major_steps_and_fire_of_fastTyped`,
       `place_rec_major_whnf_and_fire_typed_sound`: chains major-premise WHNF
       reduction with saturated constructor `ι`-firing (`rec_dep_fire_typed_sound`),
       transporting the fired RHS back to `recRet[major :: preArgs.reverse]` in
       `TypedDefEq` and delivering bidirectional `Check.Lift` between
       `recRet[major]` and `recRet[major']`.
       Note the honest boundary: `FastTyped` on the fired RHS holds at the
       reduced constructor's dependent type `recRet[major']`, not automatically at
       a fixed external type.
   * **Regime 1B (Separately justified re-entry to `FastTyped` / fixed type `R`):**
     - `LambdaActualMotive`: the narrow structural seam requiring ONLY that
       `core.recRet = .app (.bvar mIdx) (.bvar 0)` and the actual supplied motive
       `preArgs[r.preArity - mIdx]` is syntactically a lambda `.lam dom body`
       (including after following only saved closure slots via `openLayer` or
       `Place.head = some .lam`, with NO `body.hasLooseBVar 0 = false`, NO fixed
       `R`, and NO body reduction!). Because both `.app (.lam dom body) ctor` and
       `.app (.lam dom body) major` are unconditionally `isRigidAtomicType E`
       (`isRigidAtomicType_app_lam`), `rec_lambda_motive_major_steps_and_fire_fastTyped_reentry`,
       `rec_lambda_motive_major_steps_and_fire_of_fastTyped`,
       `place_rec_lambda_motive_whnf_and_fire_fastTyped_reentry`, and
       `place_rec_lambda_motive_head_whnf_and_fire_fastTyped_reentry` re-enter
       `FastTyped` directly at `recRet[preArgs, major]` even for genuinely
       dependent motive bodies `body`, keeping domain, levels, safety, guard
       policy, and context `Γ` exact.
     - `ConstantActualMotive`: checks on the **actual denoted/opened motive** in
       the actual ambient context `Γ` and fully instantiated universe vector
       `r.recLevels` that `preArgs[r.preArity - mIdx] = .lam dom body` with
       `body.hasLooseBVar 0 = false` and `body` well-typed in `.cdecl dom :: Γ`.
       `constantActualMotive_ret_beta` establishes `recRet[m] ≡ R_out : Sort uR`
       independently of `m`; `rec_constant_motive_major_steps_and_fire_typed_sound`
       lands `TypedDefEq` directly at the fixed type `R_out` (for any `R_out`,
       including arrow and structure types) and re-enters `FastTyped` at
       `recRet[major]`; `rec_constant_motive_rigid_fastTyped_reentry` re-enters
       `FastTyped` directly at `R_out` whenever `isRigidAtomicType E R_out`.
     - `RigidInstantiatedResult`: given any separately derived conversion
       `recRet[major] ≡ R : Sort uR` in actual `Γ` with `isRigidAtomicType E R`,
       `rec_rigid_result_major_steps_and_fire_typed_sound` lands `TypedDefEq`
       directly at `R` across arbitrary major-premise steps + `ι`-firing (with
       `FastTyped` re-entry at `R` whenever the instantiated return-type endpoints
       are rigid atomic).

2. **Section 2 — Exact positive projection after level instantiation (`PProd`):**
   * `neverPropB_succ`, `neverPropB_max_of_left`, `neverPropB_max_of_right`,
     `neverPropB_imax_of_right`, `neverPropB_max_zero_zero` for both
     `ProjGuardPolicy.strictNeverZero` and `ProjGuardPolicy.semEqZero`.
   * `fieldTypeTransferable_of_nonDependent` & `fieldTypeTransferable_of_nonDependent_all`:
     parameter references are not earlier fields, so non-dependent polymorphic
     structures (`PProd`, `Prod`, etc.) satisfy `FieldTypeTransferable`
     unconditionally.
   * `projBeta_after_instL_typed_sound`, `place_projBeta_after_instL_typed_sound`,
     and `projBetaFast_refused_of_neverPropB_false`: checking `Check.neverPropB`
     after instantiating `r.lT.inst ls` accepts non-`Prop` instances (such as
     `PProd Type Prop` at `[1, 0]` and `[0, 1]`) and cleanly refuses `Prop`
     instances (such as `PProd Prop Prop` at `[0, 0]`).

3. **Section 3 — Preservation of earlier field types for dependent structures:**
   * `dependent_ctor_earlier_fields_preserved_inst` (unconditional over both
     projection-guard policies for an instantiated telescope `r.ΔC.map (·.instL ls)`),
     `dependent_ctor_earlier_fields_preserved` (polymorphic `r.ΔC` with explicit
     `ext = true → ProjGuardStable pg ls`), `_from_ctorDom`, and zero-materialization
     `Place` corollaries `place_dependent_ctor_earlier_fields_lift_inst` and
     `place_dependent_ctor_earlier_fields_lift`: earlier-field projection agreements
     `s.j ≡ fields[j]` (`j < i`) induce definitional equality between
     `projFieldType r ls params tn s i` and the constructor field domain
     `(r.ΔC[r.nP + i].instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0`,
     yielding both `Check.Lift` directions without unique typing.

4. **Section 4 — Concrete positive & negative controls (`Controls`):**
   * Real polymorphic dependent `Nat.rec.{u}` instantiated at `[1]` with constant
     supplied motive `fun _ => Nat` on `FlatExprTable` (proving static
     `RecRuleAdmitted.ret_transferable` fails on `Nat.rec` while our theorems
     prove `Nat.rec (fun _ => Nat) 10 step ((fun x => x) (Nat.succ Nat.zero)) ≡ Nat.succ 10 : Nat`).
   * Closure-motive positive control at depth `d = 1` in `.ldecl` context `letNatCtx`
     over both an earlier parameter and an outer local (`body.hasLooseBVar 0 = false`
     with `body.hasLooseBVar 1 = true`), firing `Nat.rec.{1}` on `FlatExprTable`
     into `Either Nat L` (with `FastTyped` re-entry).
   * Genuinely dependent saved-slot lambda-motive positive control (`Control 1C`)
     at depth `d = 3` in `.ldecl`-bearing context `depNatCtx` on `FlatExprTable`:
     `motivePlace` follows a 2-hop saved-slot closure chain (with `Fam` captured
     in a saved slot, zero reduction on the motive) to reveal `λ n : Nat => Fam n`
     with `body.hasLooseBVar 0 = true` (provably failing `ConstantActualMotive`,
     no fixed `R`, no body reduction), and re-enters `FastTyped` directly at the
     dependent return type `recRet(old)` via
     `place_rec_lambda_motive_whnf_and_fire_fastTyped_reentry`.
   * Polymorphic `PProd.{u, v}` on `FlatExprTable`: accepted at `[1, 0]` (`max 1 0`)
     for both `.0` and `.1` under both guard policies, and cleanly refused at
     `[0, 0]` (`max 0 0`) on the exact same declaration.
   * Genuinely dependent 2-field `DepBox (A : Type) (x : A)` on `FlatExprTable`:
     proves `FieldTypeTransferable` fails at field 1, while
     `dependent_ctor_earlier_fields_preserved_inst`,
     `dependent_ctor_earlier_fields_preserved`, and
     `place_dependent_ctor_earlier_fields_lift_inst` / `_lift` derive
     `(DepBox.mk Nat 7).0 ≡ Nat : Type` and both `Check.Lift` directions.
   * Captured-variable re-entry negative control on `FlatExprTable` (where a raw
     node handle inside a WHNF closure has `hasLooseBVar 0 = false`, yet the
     captured `.rigid 0` makes the denoted body have `hasLooseBVar 0 = true` and
     fail `ConstantActualMotive`) alongside the non-refutation boundary showing
     Regime 1A still derives `TypedDefEq` on non-constant dependent motives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.InstantiatedMotive

open Lean4Lean
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Languages.Lean.Spec.NatLitArith
open Mettapedia.Machines.Places
open Mettapedia.Machines.Places.LeanExpr
open Mettapedia.Machines.Places.TelescopeFormation
open Mettapedia.Machines.Places.Whnf
open Mettapedia.Machines.Places.LeanHeadService
open Mettapedia.Machines.Places.SpineCongruence

/-! ## Private list & syntax helpers -/

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  suffices ∀ ys : List α, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact hnil
  | cons y ys ih => simpa [List.reverse_cons] using hsnoc ys.reverse y ih

private theorem list_snoc_cases {α : Type} (xs : List α) :
    xs = [] ∨ ∃ ys y, xs = ys ++ [y] := by
  induction xs using list_snoc_ind with
  | hnil => exact Or.inl rfl
  | hsnoc ys y _ => exact Or.inr ⟨ys, y, rfl⟩

/-- When bound variable `k` does not occur loosely in `e`, instantiating `k` by
any two expressions `x` and `y` yields the exact same expression. -/
theorem inst_eq_of_hasLooseBVar_false {e : Expr} {k : Nat}
    (h : e.hasLooseBVar k = false) (x y : Expr) :
    e.inst x k = e.inst y k := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.inst_bvar, Expr.inst_bvar]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i = k
      · subst h2; simp [Expr.hasLooseBVar] at h
      · rw [ite_eq_right h2, ite_eq_right h2]
  | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, ihf h.1, iha h.2]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, ihA h.1, ihb h.2]
  | letE A v b ihA ihv ihb =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, ihA h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ s ihs =>
    simp only [Expr.hasLooseBVar] at h
    simp only [Expr.inst, ihs h]

/-- Lifting after instantiating an unused binder `k` recovers the original term
`e` verbatim (showing `e.hasLooseBVar 0 = false` is equivalent to `e = R_out.lift`
with `R_out = e.inst (.sort .zero) 0`). -/
theorem liftN_inst_of_hasLooseBVar_false {e : Expr} {k : Nat}
    (h : e.hasLooseBVar k = false) (x : Expr) :
    (e.inst x k).liftN 1 k = e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.inst_bvar]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, Expr.liftN_bvar, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · subst h2; simp [Expr.hasLooseBVar] at h
      · rw [ite_eq_right h2, Expr.liftN_bvar, ite_eq_right (by omega : ¬ i - 1 < k)]
        congr 1; omega
  | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, Expr.liftN, ihf h.1, iha h.2]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, Expr.liftN, ihA h.1, ihb h.2]
  | letE A v b ihA ihv ihb =>
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.inst, Expr.liftN, ihA h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ s ihs =>
    simp only [Expr.hasLooseBVar] at h
    simp only [Expr.inst, Expr.liftN, ihs h]

/-- A concrete β-redex `.app (.lam dom body) m` is unconditionally
`isRigidAtomicType E` for every environment `E`, because its spine head is
`.lam dom body` (neither `.forallE`, nor `.bvar`, nor a 1-constructor structure). -/
theorem isRigidAtomicType_app_lam (E : Env) (dom body m : Expr) :
    isRigidAtomicType E (.app (.lam dom body) m) := by
  refine ⟨(fun _ _ h => nomatch h), (fun _ h => ?_), (fun _ _ h => ?_)⟩
  · simp [Check.spine] at h
  · simp [Check.spine] at h

/-- Exposing a `.lam` layer via `openLayer` yields exact denotational equality
with `.lam (denoteAt domPlace) (denoteAt bodyPlace)` at depths `d` and `d + 1`. -/
theorem denoteAt_eq_lam_of_openLayer {B Node : Type} {V : Backing exprSyntax B Node}
    {b : B} {d : Nat} {p domPlace bodyPlace : Place Node ExprHead}
    (hp : p.Valid exprSyntax d)
    (hopen : openLayer V b d p = .op .lam [(0, domPlace), (1, bodyPlace)]) :
    Places.denoteAt V b d p =
      .lam (Places.denoteAt V b d domPlace) (Places.denoteAt V b (d + 1) bodyPlace) := by
  have hs := openLayer_denoteAt V b d hp.1 hp.2
  rw [hopen] at hs
  apply exprSyntax.split_injective
  simpa [NodeForm.mapWithBinders, exprSyntax, exprSplit] using hs.symm

/-- Checking only `p.head V b d = some .lam` (which follows saved closure slots
via `openLayer` with zero reduction) suffices to expose both `.lam` child places
and prove `denoteAt V b d p = .lam (denoteAt domPlace) (denoteAt bodyPlace)`. -/
theorem exists_lam_of_head_eq_lam {B Node : Type} {V : Backing exprSyntax B Node}
    {b : B} {d : Nat} {p : Place Node ExprHead}
    (hp : p.Valid exprSyntax d)
    (hhead : p.head V b d = some .lam) :
    ∃ domPlace bodyPlace,
      openLayer V b d p = .op .lam [(0, domPlace), (1, bodyPlace)] ∧
      Places.denoteAt V b d p =
        .lam (Places.denoteAt V b d domPlace) (Places.denoteAt V b (d + 1) bodyPlace) := by
  unfold Place.head at hhead
  cases hopen : openLayer V b d p with
  | bvar _ => rw [hopen] at hhead; cases hhead
  | op h fs =>
    rw [hopen] at hhead
    cases Option.some.inj hhead
    have hs := openLayer_denoteAt V b d hp.1 hp.2
    rw [hopen] at hs
    have hv := exprSyntax.split_valid (Places.denoteAt V b d p) .lam _ hs.symm
    simp only [List.map_map, Function.comp_def, exprSyntax, exprValidShape] at hv
    rcases fs with _ | ⟨⟨k1, c1⟩, _ | ⟨⟨k2, c2⟩, _ | _⟩⟩
    · simp at hv
    · simp at hv
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨c1, c2, rfl, denoteAt_eq_lam_of_openLayer hp hopen⟩
    · simp at hv

/-- Iterated `FastTyped.app` along a `FastFilling` of a literal `forallTel`. -/
theorem fastTyped_appN_of_fastFilling {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {f body : Expr} {doms args : List Expr}
    (hf : FastTyped ext pg E eqs U safety Γ f (Expr.forallTel doms body))
    (hlen : args.length = doms.length)
    (hfill : FastFilling ext pg E eqs U safety Γ (telescopePrefix doms doms.length) args.reverse) :
    FastTyped ext pg E eqs U safety Γ (f.appN args) (body.substAll args.reverse 0) := by
  induction args using list_snoc_ind generalizing doms body with
  | hnil =>
    cases doms with
    | cons _ _ => cases hlen
    | nil =>
      simpa only [Expr.appN_nil, List.reverse_nil, Expr.substAll_nil, Expr.liftN_zero,
        Expr.forallTel_nil] using hf
  | hsnoc xs a ih =>
    rcases list_snoc_cases doms with rfl | ⟨doms', D, rfl⟩
    · simp at hlen
    · have hlen' : xs.length = doms'.length := by simp at hlen; exact hlen
      have hpre : telescopePrefix (doms' ++ [D]) (doms' ++ [D]).length =
          D :: telescopePrefix doms' doms'.length := by
        simp only [telescopePrefix, List.take_length, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      rw [hpre, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill
      cases hfill with
      | next hfill' ha =>
        have hf' : FastTyped ext pg E eqs U safety Γ f
            (Expr.forallTel doms' (.forallE D body)) := by
          simpa [Expr.forallTel_append] using hf
        have hstep := ih hf' hlen' hfill'
        simp only [Expr.substAll] at hstep
        rw [Expr.appN_append, Expr.appN_cons, Expr.appN_nil,
          List.reverse_append, List.reverse_singleton, List.singleton_append, Expr.substAll_cons]
        exact .app hstep ha

/-- Build `FastTyped` for a saturated recursor application
`((Expr.const r.recName r.recLevels).appN preArgs).app major` from
`RecRuleCoreAdmitted`, a `FastFilling` for `preArgs`, and `FastTyped` for `major`. -/
theorem fastTyped_rec_app_of_fastFilling {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {preArgs : List Expr} {major : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hpre_fill : FastFilling ext pg E eqs U safety Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg E eqs U safety Γ major (core.majorDom.substAll preArgs.reverse 0)) :
    FastTyped ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (core.recRet.substAll (major :: preArgs.reverse) 0) := by
  obtain ⟨ci_rec, hrec_lk, hrec_all, hrec_wf, hrec_ls_wf, hrec_ls_len, hrec_ty⟩ := core.rec_decl
  have hconst : FastTyped ext pg E eqs U safety Γ (.const r.recName r.recLevels)
      (Expr.forallTel core.recPreDoms (.forallE core.majorDom core.recRet)) := by
    have h0 : FastTyped ext pg E eqs U safety Γ (.const r.recName r.recLevels)
        (ci_rec.type.instL r.recLevels) :=
      .const hrec_lk hrec_all hrec_wf hrec_ls_wf hrec_ls_len
    simpa [hrec_ty, Expr.forallTel_append] using h0
  have hfn := fastTyped_appN_of_fastFilling hconst (by rw [hpre_len, core.recPreDoms_len]) hpre_fill
  simp only [Expr.substAll] at hfn
  rw [Expr.substAll_cons]
  exact .app hfn hmajor

/-! ============================================================================
# Section 1 — Instantiated-Motive Repeated Major-Premise Reduction & `ι`-Firing

Every theorem in Section 1 works over an **arbitrary** local context
`Γ : List LocalDecl` (including `.ldecl` local definitions) and a core recursor
certificate `core : RecRuleCoreAdmitted` with **zero restriction on declared
`core.recRet`**.

* **Regime 1A (Arbitrary dependent motive):** derives `TypedDefEq` at
  `core.recRet.substAll (major :: preArgs.reverse) 0`, return-type congruence at
  `Sort core.recRetLvl`, and bidirectional `Check.Lift` between the original and
  reduced dependent return types — without claiming `FastTyped` re-entry at a
  fixed type.
* **Regime 1B (Separately justified re-entry via `ConstantActualMotive` or
  `RigidInstantiatedResult`):** re-enters fixed-type `TypedDefEq` at `R` and
  `FastTyped` at `recRet[major]` (or directly at `R` when `isRigidAtomicType E R`).
============================================================================ -/

section Section1_InstantiatedMotive

/-! ### Regime 1A — Arbitrary Well-Typed Dependent Motive (`TypedDefEq` at `recRet[preArgs, major]`) -/

section Regime1A_ArbitraryDependentMotive

/-- **Regime 1A (Arbitrary dependent motive, pure `TypedDefEq`):**
Given `core : RecRuleCoreAdmitted` (NO restriction on declared `core.recRet`),
a `GeneralFilling` of `core.recPreDoms` by `preArgs.reverse` in an arbitrary
ambient context `Γ : List LocalDecl` (including `.ldecl`s), and any definitional
equality `Γ ⊢ major ≡ major' : majorDom[preArgs]`, derives:
1. One-shot application congruence `rec preArgs major ≡ rec preArgs major'` at
   `core.recRet.substAll (major :: preArgs.reverse) 0`,
2. Return-type congruence `recRet[major] ≡ recRet[major'] : Sort core.recRetLvl`
   via `SpineCongruence.LocalDomainFn` (backed by `core.rec_formed` and
   `core.recRet_formed`, zero unique typing), and
3. Both `Check.Lift` directions between `recRet[major]` and `recRet[major']`. -/
theorem rec_ret_congr_of_major_defeq {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Γ : List LocalDecl}
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {preArgs : List Expr} {major major' : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hpre_fill : GeneralFilling ext pg E eqs U safety Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor_eq : TypedDefEq ext pg E eqs U safety Γ major major'
      (core.majorDom.substAll preArgs.reverse 0)) :
    TypedDefEq ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (((Expr.const r.recName r.recLevels).appN preArgs).app major')
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg E eqs U safety Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (major' :: preArgs.reverse) 0)
      (.sort core.recRetLvl) ∧
    Check.Lift ext pg E eqs U safety Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (major' :: preArgs.reverse) 0) ∧
    Check.Lift ext pg E eqs U safety Γ
      (core.recRet.substAll (major' :: preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) := by
  have hpre_eq_doms : preArgs.length = core.recPreDoms.length := by
    rw [hpre_len, core.recPreDoms_len]
  -- 1. Application congruence in one `appDF` via `SpineCongruence.left_spine_appN_congr`
  obtain ⟨ci_rec, hrec_lk, hrec_all, hrec_wf, hrec_ls_wf, hrec_ls_len, hrec_ty⟩ := core.rec_decl
  have hconst : TypedDefEq ext pg E eqs U safety Γ
      (.const r.recName r.recLevels) (.const r.recName r.recLevels)
      (Expr.forallTel core.recPreDoms (.forallE core.majorDom core.recRet)) := by
    have h0 : TypedDefEq ext pg E eqs U safety Γ
        (.const r.recName r.recLevels) (.const r.recName r.recLevels)
        (ci_rec.type.instL r.recLevels) :=
      .constDF hrec_lk hrec_all hrec_wf hrec_ls_wf hrec_ls_wf hrec_ls_len (forall₂_equiv_refl _)
    simpa [hrec_ty, Expr.forallTel_append] using h0
  have hpre_spine : ComparedLeftSpine ext pg E eqs U safety Γ
      (Expr.forallTel core.recPreDoms (.forallE core.majorDom core.recRet))
      preArgs preArgs
      ((Expr.forallE core.majorDom core.recRet).substAll preArgs.reverse 0) := by
    have h := generalFilling_toComparedLeftSpine
      (B := Expr.forallE core.majorDom core.recRet)
      (by simpa only [hpre_eq_doms] using hpre_fill)
      (Nat.le_of_eq hpre_eq_doms)
    simpa only [hpre_eq_doms, List.drop_length, Expr.forallTel_nil] using h
  have hfn := left_spine_appN_congr hconst hpre_spine
  rw [Expr.substAll] at hfn
  have happ : TypedDefEq ext pg E eqs U safety Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (((Expr.const r.recName r.recLevels).appN preArgs).app major')
      (core.recRet.substAll (major :: preArgs.reverse) 0) := by
    rw [Expr.substAll_cons]
    exact .appDF hfn hmajor_eq
  -- 2. Return-type congruence via `SpineCongruence.LocalDomainFn` (no `instL`, no `ProjGuardStable`!)
  have hret_formed_len : TypedDefEq ext pg E eqs U safety
      (telescopePrefixCtx (core.recPreDoms ++ [core.majorDom])
        (core.recPreDoms ++ [core.majorDom]).length ++ [])
      core.recRet core.recRet (.sort core.recRetLvl) := by
    simpa only [List.length_append, List.length_singleton, core.recPreDoms_len, List.append_nil]
      using core.recRet_formed
  have hformedExt : FormedTelescope ext pg E eqs U safety []
      ((core.recPreDoms ++ [core.majorDom]) ++ [core.recRet])
      (core.recLvls ++ [core.recRetLvl]) :=
    core.rec_formed.snoc hret_formed_len
  have hformedΓ := formedTelescope_weak_nil closed hformedExt Γ
  have hk_ret : (core.recPreDoms ++ [core.majorDom]).length <
      ((core.recPreDoms ++ [core.majorDom]) ++ [core.recRet]).length := by simp
  obtain ⟨f, T, fn⟩ := LocalDomainFn.of_formedTelescope_over hformedΓ hk_ret (.sort .zero)
  have hlvl_eq : (core.recLvls ++ [core.recRetLvl])[(core.recPreDoms ++ [core.majorDom]).length]'(
      hformedΓ.length_eq ▸ hk_ret) = core.recRetLvl := by
    have hlen_l : core.recLvls.length = (core.recPreDoms ++ [core.majorDom]).length :=
      core.rec_formed.length_eq.symm
    simp [hlen_l]
  rw [hlvl_eq] at fn
  have htel_eq : Expr.forallTel ((core.recPreDoms ++ [core.majorDom]) ++ [core.recRet]) (.sort .zero) =
      Expr.forallTel core.recPreDoms (.forallE core.majorDom (.forallE core.recRet (.sort .zero))) := by
    simp [Expr.forallTel_append]
  rw [htel_eq] at fn
  have hpre_sp2 : ComparedLeftSpine ext pg E eqs U safety Γ
      (Expr.forallTel core.recPreDoms (.forallE core.majorDom (.forallE core.recRet (.sort .zero))))
      preArgs preArgs
      (.forallE (core.majorDom.substAll preArgs.reverse 0)
        ((Expr.forallE core.recRet (.sort .zero)).substAll preArgs.reverse 0 1)) := by
    have h := generalFilling_toComparedLeftSpine
      (B := Expr.forallE core.majorDom (Expr.forallE core.recRet (.sort .zero)))
      (by simpa only [hpre_eq_doms] using hpre_fill)
      (Nat.le_of_eq hpre_eq_doms)
    simpa only [hpre_eq_doms, List.drop_length, Expr.forallTel_nil, Expr.substAll] using h
  have hpaired : ComparedLeftSpine ext pg E eqs U safety Γ
      (Expr.forallTel core.recPreDoms (.forallE core.majorDom (.forallE core.recRet (.sort .zero))))
      (preArgs ++ [major]) (preArgs ++ [major'])
      (.forallE (core.recRet.substAll (major :: preArgs.reverse) 0) (.sort .zero)) := by
    have hs := hpre_sp2.snoc hmajor_eq
    rw [Expr.substAll, Expr.inst, ← Expr.substAll_cons] at hs
    exact hs
  have hright : ComparedLeftSpine ext pg E eqs U safety Γ
      (Expr.forallTel core.recPreDoms (.forallE core.majorDom (.forallE core.recRet (.sort .zero))))
      (preArgs ++ [major']) (preArgs ++ [major'])
      (.forallE (core.recRet.substAll (major' :: preArgs.reverse) 0) (.sort .zero)) := by
    have hs := hpre_sp2.snoc (.trans (.symm hmajor_eq) hmajor_eq)
    rw [Expr.substAll, Expr.inst, ← Expr.substAll_cons] at hs
    exact hs
  have hret_eq : TypedDefEq ext pg E eqs U safety Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (major' :: preArgs.reverse) 0)
      (.sort core.recRetLvl) :=
    fn.domains closed hpaired hright (by simp [hpre_eq_doms])
  exact ⟨happ, hret_eq, Check.Lift.of_sort hret_eq, Check.Lift.of_sort (.symm hret_eq)⟩

/-- **Regime 1A (Arbitrary dependent motive, repeated major-premise reductions):**
Under `RecRuleCoreAdmitted` (ZERO restriction on declared `core.recRet`!),
arbitrary multi-step `leanFastStep` reduction `major ↦* major'` inside the major
premise of a saturated recursor yields:
1. `TypedDefEq` `major ≡ major'` at `majorDom[preArgs]`,
2. `FastTyped` on `major'` at `majorDom[preArgs]`,
3. `TypedDefEq` `(rec preArgs) major ≡ (rec preArgs) major'` at
   `core.recRet.substAll (major :: preArgs.reverse) 0` (in one `appDF`!), and
4. `TypedDefEq` `recRet[major] ≡ recRet[major'] : Sort core.recRetLvl`.

Notice this stays honestly in Regime 1A: it does NOT claim `FastTyped` on
`(rec preArgs) major'` at `recRet[major]` without separate Regime 1B evidence. -/
theorem rec_major_steps_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs : List Expr} {major major' : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hpre_fill : GeneralFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y) major major') :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major major' (core.majorDom.substAll preArgs.reverse 0) ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major' (core.majorDom.substAll preArgs.reverse 0) ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (((Expr.const r.recName r.recLevels).appN preArgs).app major')
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (major' :: preArgs.reverse) 0)
      (.sort core.recRetLvl) := by
  obtain ⟨hmajor_eq, hmajor'_fast⟩ := leanFastSteps_typed_sound hadm hmajor hred
  obtain ⟨happ, hret_eq, _, _⟩ :=
    rec_ret_congr_of_major_defeq hadm.closed core hpre_len hpre_fill hmajor_eq
  exact ⟨hmajor_eq, hmajor'_fast, happ, hret_eq⟩

/-- **Regime 1A (`ComparedLeftSpine` front-end for `rec_major_steps_typed_sound`):**
accepts prefix arguments verified via `SpineCongruence.ComparedLeftSpine` along
`Expr.forallTel core.recPreDoms (.forallE core.majorDom core.recRet)`. -/
theorem rec_major_steps_of_comparedLeftSpine {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs preArgsR : List Expr} {major major' midTy : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hpre_spine : ComparedLeftSpine ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (Expr.forallTel core.recPreDoms (.forallE core.majorDom core.recRet))
      preArgs preArgsR midTy)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y) major major') :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major major' (core.majorDom.substAll preArgs.reverse 0) ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major' (core.majorDom.substAll preArgs.reverse 0) ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (((Expr.const r.recName r.recLevels).appN preArgs).app major')
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (major' :: preArgs.reverse) 0)
      (.sort core.recRetLvl) := by
  have hpre_eq : preArgs.length = core.recPreDoms.length := by
    rw [hpre_len, core.recPreDoms_len]
  have hfill : GeneralFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse := by
    simpa only [hpre_eq] using hpre_spine.toGeneralFilling_left (Nat.le_of_eq hpre_eq)
  exact rec_major_steps_typed_sound hadm core hpre_len hfill hmajor hred

/-- **Regime 1A (Arbitrary dependent motive + multi-step major-premise reduction
+ saturated constructor `ι`-firing):**
Chains `rec_major_steps_typed_sound` with `rec_dep_fire_typed_sound` when
`major ↦* (Expr.const r.ctorName r.ctorLevels).appN ctorArgs`, transporting the
fired RHS result type back to `core.recRet.substAll (major :: preArgs.reverse) 0`
in `TypedDefEq` and returning both `Check.Lift` directions.

**Boundary note:** `FastTyped` on the fired RHS holds at the reduced constructor's
dependent type `recRet[ctorArgs]`; re-entering `FastTyped` at `recRet[major]`
(even for genuinely dependent motives via `LambdaActualMotive`) or at a fixed
external type `R` (`ConstantActualMotive` / `RigidInstantiatedResult`) belongs
to Regime 1B. -/
theorem rec_major_steps_and_fire_typed_sound {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {major : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (.sort core.recRetLvl) ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) := by
  obtain ⟨_, hmajor'_fast, happ_step, hret_eq⟩ :=
    rec_major_steps_typed_sound hadm core hpre_len (hpre_fill.toGeneralFilling hadm.closed)
      hmajor hred
  have ht_app' := fastTyped_rec_app_of_fastFilling core hpre_len hpre_fill hmajor'_fast
  obtain ⟨hfire_deq, hfire_fast⟩ :=
    rec_dep_fire_typed_sound hadm.closed core hpre_len hctor_len hparams ht_app'
  have hfire_back := TypedDefEq.defeqDF (.symm hret_eq) hfire_deq
  exact ⟨.trans happ_step hfire_back, hfire_fast, hret_eq,
    Check.Lift.of_sort hret_eq, Check.Lift.of_sort (.symm hret_eq)⟩

/-- **Regime 1A (`FastTyped` front-end for `rec_major_steps_and_fire_typed_sound`):**
Directly inverts a `FastTyped` judgment on the whole recursor application
`((Expr.const r.recName r.recLevels).appN preArgs).app major` at outer type `R`
(via `FastTyped.appN_const_inv`), runs arbitrary major-premise reduction + `ι`-firing,
and lifts `TypedDefEq` cleanly to `R`. -/
theorem rec_major_steps_and_fire_of_fastTyped {ext : Bool} {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {major R : Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (ht : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major) R)
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (.sort core.recRetLvl) := by
  obtain ⟨ci_rec, hrec_lk, _, _, _, _, hrec_ty⟩ := core.rec_decl
  have ht_appN : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      ((Expr.const r.recName r.recLevels).appN (preArgs ++ [major])) R := by
    simpa [Expr.appN_append, Expr.appN_cons, Expr.appN_nil] using ht
  obtain ⟨hfill_rec, hconvR⟩ := ht_appN.appN_const_inv hadm.closed hrec_lk hrec_ty
    (by simp [hpre_len, core.recPreDoms_len])
  have hpre_tel : telescopePrefix (core.recPreDoms ++ [core.majorDom])
      (core.recPreDoms ++ [core.majorDom]).length =
      core.majorDom :: telescopePrefix core.recPreDoms core.recPreDoms.length := by
    simp only [telescopePrefix, List.take_length, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  rw [hpre_tel, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill_rec
  cases hfill_rec with
  | next hpre_fill hmajor =>
    obtain ⟨hdeq, hfast', hret_eq, _, _⟩ :=
      rec_major_steps_and_fire_typed_sound hadm core hpre_len hctor_len hparams
        hpre_fill hmajor hred
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hconvR
    exact ⟨hconvR.toLift _ _ hdeq, hfast', hret_eq⟩

/-- **Regime 1A (Zero-materialization `Place` corollary):**
Runs `runWhnf (leanHeadService V ext) s d fuel majorPlace = some majorWhnfPlace`
over any `Backing exprSyntax B Node` (including `flatTableBacking` on
`FlatExprTable`), and whenever `majorWhnfPlace` denotes a directly saturated
constructor matching `r`, fires `ι` and returns `majorWhnfPlace.Valid` plus all
Regime 1A conclusions without materializing any intermediate `Expr`. -/
theorem place_rec_major_whnf_and_fire_typed_sound {B Node : Type}
    (V : Backing exprSyntax B Node) {ext : Bool} {pg : ProjGuardPolicy}
    {eqs : Equation → Prop} (s : LeanStore V ext)
    (hadm : CfgAdmitted ext pg s.cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg s.cfg.E eqs s.cfg.U s.cfg.safety r)
    {d fuel : Nat} {majorPlace majorWhnfPlace : Place Node ExprHead}
    {preArgs ctorArgs : List Expr}
    (hpre_len : preArgs.length = r.preArity)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajorValid : majorPlace.Valid exprSyntax d)
    (hmajor : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d majorPlace)
      (core.majorDom.substAll preArgs.reverse 0))
    (hrun : runWhnf (leanHeadService V ext) s d fuel majorPlace = some majorWhnfPlace)
    (hmajorWhnf : Places.denoteAt (leanBacking V ext) s d majorWhnfPlace =
      (Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :
    majorWhnfPlace.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app
        (Places.denoteAt (leanBacking V ext) s d majorPlace))
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0)
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (.sort core.recRetLvl) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0)
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) := by
  obtain ⟨hw, hred, _⟩ := whnfPlace_sound (leanHeadService V ext) s d fuel hmajorValid hrun
  rw [hmajorWhnf] at hred
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    rec_major_steps_and_fire_typed_sound hadm core hpre_len hctor_len hparams
      hpre_fill hmajor hred
  exact ⟨hw, h1, h2, h3, h4, h5⟩

end Regime1A_ArbitraryDependentMotive

/-! ### Regime 1B — Separately Justified Re-Entry (`LambdaActualMotive`, `ConstantActualMotive` & `RigidInstantiatedResult`) -/

section Regime1B_Reentry

/-- **Syntactically Lambda Actual Motive (`LambdaActualMotive`):**
Narrow structural seam requiring ONLY that:
1. The recursor's declared return type has motive-applied shape
   `core.recRet = .app (.bvar mIdx) (.bvar 0)` (`1 ≤ mIdx ≤ r.preArity`), and
2. The actual supplied motive `preArgs[r.preArity - mIdx]` is syntactically a
   lambda `.lam dom body` (which may be revealed on a `Place` by `openLayer` or
   `Place.head = some .lam`, following ONLY saved closure slots with zero
   reduction!).

Crucially, there is **no** `body.hasLooseBVar 0 = false` restriction, **no**
fixed target type `R`, and **no** body reduction assumption: `body` may depend
arbitrarily on `#0` (the major premise). Because every instantiated return type
`core.recRet.substAll (m :: preArgs.reverse) 0 = .app (.lam dom body) m` is
unconditionally `isRigidAtomicType E`, return-type congruence across major
reduction immediately re-enters `FastTyped` at `recRet(old)` with exact domain,
levels, safety, guard policy, and context `Γ`. -/
structure LambdaActualMotive
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    (preArgs : List Expr) (mIdx : Nat) (dom body : Expr) : Prop where
  mIdx_pos : 1 ≤ mIdx
  mIdx_le : mIdx ≤ r.preArity
  preArgs_len : preArgs.length = r.preArity
  recRet_eq : core.recRet = .app (.bvar mIdx) (.bvar 0)
  motive_eq : preArgs[r.preArity - mIdx]'(by omega) = .lam dom body

/-- Build `LambdaActualMotive` from a `Place`-represented motive opened via
`openLayer` (which follows ONLY saved closure slots — zero β/δ/ζ/ι reduction),
allowing `bodyPlace` to depend arbitrarily on the bound major variable `#0`. -/
theorem LambdaActualMotive.of_place_openLayer
    {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {d : Nat} {preArgs : List Expr}
    {motivePlace domPlace bodyPlace : Place Node ExprHead}
    (mIdx : Nat) (hmPos : 1 ≤ mIdx) (hmLe : mIdx ≤ r.preArity)
    (hpre_len : preArgs.length = r.preArity)
    (hret : core.recRet = .app (.bvar mIdx) (.bvar 0))
    (hmotiveValid : motivePlace.Valid exprSyntax d)
    (hopen : openLayer V b d motivePlace = .op .lam [(0, domPlace), (1, bodyPlace)])
    (hmotive_at : preArgs[r.preArity - mIdx]'(by omega) = Places.denoteAt V b d motivePlace) :
    LambdaActualMotive core preArgs mIdx
      (Places.denoteAt V b d domPlace) (Places.denoteAt V b (d + 1) bodyPlace) where
  mIdx_pos := hmPos
  mIdx_le := hmLe
  preArgs_len := hpre_len
  recRet_eq := hret
  motive_eq := hmotive_at.trans (denoteAt_eq_lam_of_openLayer hmotiveValid hopen)

/-- Build an existential `LambdaActualMotive` solely from
`motivePlace.head V b d = some .lam` (following only saved closure slots). -/
theorem LambdaActualMotive.exists_of_place_head_lam
    {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {d : Nat} {preArgs : List Expr} {motivePlace : Place Node ExprHead}
    (mIdx : Nat) (hmPos : 1 ≤ mIdx) (hmLe : mIdx ≤ r.preArity)
    (hpre_len : preArgs.length = r.preArity)
    (hret : core.recRet = .app (.bvar mIdx) (.bvar 0))
    (hmotiveValid : motivePlace.Valid exprSyntax d)
    (hhead : motivePlace.head V b d = some .lam)
    (hmotive_at : preArgs[r.preArity - mIdx]'(by omega) = Places.denoteAt V b d motivePlace) :
    ∃ dom body, LambdaActualMotive core preArgs mIdx dom body := by
  obtain ⟨domPlace, bodyPlace, hopen, _⟩ := exists_lam_of_head_eq_lam hmotiveValid hhead
  exact ⟨_, _, LambdaActualMotive.of_place_openLayer core mIdx hmPos hmLe hpre_len hret
    hmotiveValid hopen hmotive_at⟩

/-- Exact evaluation of `core.recRet.substAll (m :: preArgs.reverse) 0` under
`LambdaActualMotive`: reduces syntactically to `.app (.lam dom body) m` for
every `m : Expr`, regardless of whether `body` depends on `#0`. -/
theorem LambdaActualMotive.recRet_subst_eq
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    {core : RecRuleCoreAdmitted ext pg E eqs U safety r}
    {preArgs : List Expr} {mIdx : Nat} {dom body : Expr}
    (lam : LambdaActualMotive core preArgs mIdx dom body) (m : Expr) :
    core.recRet.substAll (m :: preArgs.reverse) 0 = .app (.lam dom body) m := by
  rw [lam.recRet_eq, Expr.substAll, Expr.substAll_bvar, Expr.substAll_bvar]
  have h1 : ¬ (mIdx < 0) := Nat.not_lt_zero _
  have h0 : ¬ (0 < 0) := Nat.not_lt_zero _
  rw [ite_eq_right h1, ite_eq_right h0, Nat.sub_zero, Nat.sub_zero]
  have hpos : mIdx = (mIdx - 1) + 1 := by
    have := lam.mIdx_pos; omega
  have hlt : mIdx - 1 < preArgs.reverse.length := by
    have := lam.mIdx_pos; have := lam.mIdx_le; rw [List.length_reverse, lam.preArgs_len]; omega
  have hget_m : (m :: preArgs.reverse)[mIdx]? = some (preArgs[r.preArity - mIdx]'(by
      have := lam.mIdx_pos; have := lam.mIdx_le; rw [lam.preArgs_len]; omega)) := by
    conv_lhs => rw [hpos]
    rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hlt, List.getElem_reverse]
    congr 1
    simp only [lam.preArgs_len]
    congr 1
    have := lam.mIdx_pos; have := lam.mIdx_le; omega
  rw [hget_m]
  simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, Expr.liftN_zero,
    lam.motive_eq]

/-- Under `LambdaActualMotive`, every instantiated return type
`core.recRet.substAll (m :: preArgs.reverse) 0` is unconditionally
`isRigidAtomicType E`. -/
theorem LambdaActualMotive.isRigidAtomicType_recRet
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    {core : RecRuleCoreAdmitted ext pg E eqs U safety r}
    {preArgs : List Expr} {mIdx : Nat} {dom body : Expr}
    (lam : LambdaActualMotive core preArgs mIdx dom body) (m : Expr) :
    isRigidAtomicType E (core.recRet.substAll (m :: preArgs.reverse) 0) := by
  rw [lam.recRet_subst_eq m]
  exact isRigidAtomicType_app_lam E dom body m

/-- **Regime 1B (Dependent lambda actual motive — direct `FastTyped` re-entry
at `recRet(old)`):**
Given `LambdaActualMotive core preArgs mIdx dom body` (NO `body.hasLooseBVar 0 = false`,
NO fixed `R`, NO body reduction!), repeated major-premise reductions
`major ↦* ctor` followed by saturated constructor `ι`-firing re-enter `FastTyped`
directly at the unreduced dependent return type
`core.recRet.substAll (major :: preArgs.reverse) 0` (`= .app (.lam dom body) major`)
via `StructConvStep.atomic`, keeping domain, levels (`r.recLevels`, `r.ctorLevels`,
`core.recRetLvl`, `cfg.U`), `cfg.safety`, `pg`, `ext`, and ambient context `cfg.Γ`
exact! -/
theorem rec_lambda_motive_major_steps_and_fire_fastTyped_reentry
    {ext : Bool} {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {mIdx : Nat} {major dom body : Expr}
    (lam : LambdaActualMotive core preArgs mIdx dom body)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (.sort core.recRetLvl) ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) := by
  obtain ⟨hdeq_dep, hfast', hret_eq, hL_to, hL_from⟩ :=
    rec_major_steps_and_fire_typed_sound hadm core lam.preArgs_len hctor_len hparams
      hpre_fill hmajor hred
  have hfast_reentered : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) :=
    .conv hfast'
      (.atomic (lam.isRigidAtomicType_recRet _) (lam.isRigidAtomicType_recRet major) (.symm hret_eq))
  exact ⟨hdeq_dep, hfast_reentered, hret_eq, hL_to, hL_from⟩

/-- **Regime 1B (`FastTyped` inversion front-end for `LambdaActualMotive`):**
Inverts a `FastTyped` judgment on `((Expr.const r.recName r.recLevels).appN preArgs).app major`
at any outer type `R`, runs arbitrary major-premise reduction + `ι`-firing, and
re-enters `FastTyped` at BOTH `core.recRet.substAll (major :: preArgs.reverse) 0`
AND `R` (transporting along the `StructConv` chain from `appN_const_inv`), with
no constant-motive or body-reduction assumption! -/
theorem rec_lambda_motive_major_steps_and_fire_of_fastTyped
    {ext : Bool} {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {mIdx : Nat} {major dom body R : Expr}
    (lam : LambdaActualMotive core preArgs mIdx dom body)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (ht : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major) R)
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R ∧
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0)
      (core.recRet.substAll (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (.sort core.recRetLvl) := by
  obtain ⟨ci_rec, hrec_lk, _, _, _, _, hrec_ty⟩ := core.rec_decl
  have ht_appN : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      ((Expr.const r.recName r.recLevels).appN (preArgs ++ [major])) R := by
    simpa [Expr.appN_append, Expr.appN_cons, Expr.appN_nil] using ht
  obtain ⟨hfill_rec, hconvR⟩ := ht_appN.appN_const_inv hadm.closed hrec_lk hrec_ty
    (by simp [lam.preArgs_len, core.recPreDoms_len])
  have hpre_tel : telescopePrefix (core.recPreDoms ++ [core.majorDom])
      (core.recPreDoms ++ [core.majorDom]).length =
      core.majorDom :: telescopePrefix core.recPreDoms core.recPreDoms.length := by
    simp only [telescopePrefix, List.take_length, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
  rw [hpre_tel, List.reverse_append, List.reverse_singleton, List.singleton_append] at hfill_rec
  cases hfill_rec with
  | next hpre_fill hmajor =>
    obtain ⟨hdeq, hfast_old, hret_eq, _, _⟩ :=
      rec_lambda_motive_major_steps_and_fire_fastTyped_reentry hadm core lam
        hctor_len hparams hpre_fill hmajor hred
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hconvR
    exact ⟨hconvR.toLift _ _ hdeq, hfast_old, hfast_old.conv_chain hconvR, hret_eq⟩

/-- **Regime 1B (Zero-materialization `Place` corollary for dependent
`LambdaActualMotive` via `openLayer`):**
Follows ONLY saved closure slots on `motivePlace` via `openLayer` to recognize a
syntactic lambda (NO reduction on the motive, NO `hasLooseBVar 0 = false`, NO
fixed `R`, NO body reduction!), runs `runWhnf` on `majorPlace`, fires `ι`, and
re-enters `FastTyped` directly at `core.recRet.substAll (majorDen :: preArgs.reverse) 0`
(`= .app (.lam domDen bodyDen) majorDen`) with exact domain, levels, safety,
guard policy, and context `s.cfg.Γ`! -/
theorem place_rec_lambda_motive_whnf_and_fire_fastTyped_reentry
    {B Node : Type} (V : Backing exprSyntax B Node) {ext : Bool} {pg : ProjGuardPolicy}
    {eqs : Equation → Prop} (s : LeanStore V ext)
    (hadm : CfgAdmitted ext pg s.cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg s.cfg.E eqs s.cfg.U s.cfg.safety r)
    {d fuel : Nat} {motivePlace domPlace bodyPlace majorPlace majorWhnfPlace : Place Node ExprHead}
    {preArgs ctorArgs : List Expr} (mIdx : Nat)
    (hmPos : 1 ≤ mIdx) (hmLe : mIdx ≤ r.preArity)
    (hpre_len : preArgs.length = r.preArity)
    (hret : core.recRet = .app (.bvar mIdx) (.bvar 0))
    (hmotiveValid : motivePlace.Valid exprSyntax d)
    (hopen : openLayer (leanBacking V ext) s d motivePlace =
      .op .lam [(0, domPlace), (1, bodyPlace)])
    (hmotive_at : preArgs[r.preArity - mIdx]'(by omega) =
      Places.denoteAt (leanBacking V ext) s d motivePlace)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajorValid : majorPlace.Valid exprSyntax d)
    (hmajor : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d majorPlace)
      (core.majorDom.substAll preArgs.reverse 0))
    (hrun : runWhnf (leanHeadService V ext) s d fuel majorPlace = some majorWhnfPlace)
    (hmajorWhnf : Places.denoteAt (leanBacking V ext) s d majorWhnfPlace =
      (Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :
    majorWhnfPlace.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app
        (Places.denoteAt (leanBacking V ext) s d majorPlace))
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0)
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (.sort core.recRetLvl) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0)
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) := by
  have hlam := LambdaActualMotive.of_place_openLayer (V := leanBacking V ext) (b := s)
    core mIdx hmPos hmLe hpre_len hret hmotiveValid hopen hmotive_at
  obtain ⟨hw, hred, _⟩ := whnfPlace_sound (leanHeadService V ext) s d fuel hmajorValid hrun
  rw [hmajorWhnf] at hred
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    rec_lambda_motive_major_steps_and_fire_fastTyped_reentry hadm core hlam
      hctor_len hparams hpre_fill hmajor hred
  exact ⟨hw, h1, h2, h3, h4, h5⟩

/-- **Regime 1B (Zero-materialization `Place.head` corollary for dependent
`LambdaActualMotive`):**
Checks ONLY `motivePlace.head (leanBacking V ext) s d = some .lam` (following
only saved closure slots, without naming child places), runs `runWhnf` on
`majorPlace`, fires `ι`, and re-enters `FastTyped` at `recRet(old)` even for
genuinely dependent motive bodies. -/
theorem place_rec_lambda_motive_head_whnf_and_fire_fastTyped_reentry
    {B Node : Type} (V : Backing exprSyntax B Node) {ext : Bool} {pg : ProjGuardPolicy}
    {eqs : Equation → Prop} (s : LeanStore V ext)
    (hadm : CfgAdmitted ext pg s.cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg s.cfg.E eqs s.cfg.U s.cfg.safety r)
    {d fuel : Nat} {motivePlace majorPlace majorWhnfPlace : Place Node ExprHead}
    {preArgs ctorArgs : List Expr} (mIdx : Nat)
    (hmPos : 1 ≤ mIdx) (hmLe : mIdx ≤ r.preArity)
    (hpre_len : preArgs.length = r.preArity)
    (hret : core.recRet = .app (.bvar mIdx) (.bvar 0))
    (hmotiveValid : motivePlace.Valid exprSyntax d)
    (hhead : motivePlace.head (leanBacking V ext) s d = some .lam)
    (hmotive_at : preArgs[r.preArity - mIdx]'(by omega) =
      Places.denoteAt (leanBacking V ext) s d motivePlace)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajorValid : majorPlace.Valid exprSyntax d)
    (hmajor : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d majorPlace)
      (core.majorDom.substAll preArgs.reverse 0))
    (hrun : runWhnf (leanHeadService V ext) s d fuel majorPlace = some majorWhnfPlace)
    (hmajorWhnf : Places.denoteAt (leanBacking V ext) s d majorWhnfPlace =
      (Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :
    majorWhnfPlace.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app
        (Places.denoteAt (leanBacking V ext) s d majorPlace))
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0)
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (.sort core.recRetLvl) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0)
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) := by
  obtain ⟨_, _, hopen, _⟩ := exists_lam_of_head_eq_lam hmotiveValid hhead
  exact place_rec_lambda_motive_whnf_and_fire_fastTyped_reentry V s hadm core mIdx hmPos hmLe
    hpre_len hret hmotiveValid hopen hmotive_at hctor_len hparams hpre_fill hmajorValid hmajor
    hrun hmajorWhnf

/-- **Checked Constant Actual Motive (`ConstantActualMotive`):**
Certifies in the **actual ambient context `Γ`** (and at the fully instantiated
universe vector `r.recLevels` baked into `core`) that:
1. The recursor's declared return type has standard motive-applied shape
   `core.recRet = .app (.bvar mIdx) (.bvar 0)` (`1 ≤ mIdx ≤ r.preArity`),
2. The actual supplied motive `preArgs[r.preArity - mIdx]` is a concrete lambda
   `.lam dom body` whose domain accepts `core.majorDom.substAll preArgs.reverse 0`
   via `Check.Lift`,
3. The **actual denoted body** `body` does NOT mention the major binder (`#0`),
   i.e., `body.hasLooseBVar 0 = false`, with `body.inst (.sort .zero) 0 = R_out`
   (equivalently `body = R_out.lift`, completely independent of the major premise,
   while freely allowing references to outer locals `#1, #2, ...` in `Γ`!), and
4. `body` is well-sorted at `.sort uR` in `.cdecl dom :: Γ`.

Crucially, `body_no_major` is checked on the actual denoted/opened body in
`.cdecl dom :: Γ`, never on an uninstantiated raw syntax node handle whose
closure environment could re-inject `#0`. -/
structure ConstantActualMotive
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    (Γ : List LocalDecl) (preArgs : List Expr) (mIdx : Nat)
    (dom body R_out : Expr) (uR : VLevel) : Prop where
  mIdx_pos : 1 ≤ mIdx
  mIdx_le : mIdx ≤ r.preArity
  preArgs_len : preArgs.length = r.preArity
  recRet_eq : core.recRet = .app (.bvar mIdx) (.bvar 0)
  motive_eq : preArgs[r.preArity - mIdx]'(by omega) = .lam dom body
  dom_lift : Check.Lift ext pg E eqs U safety Γ (core.majorDom.substAll preArgs.reverse 0) dom
  body_no_major : body.hasLooseBVar 0 = false
  body_inst_eq : body.inst (.sort .zero) 0 = R_out
  body_typed : TypedHasType ext pg E eqs U safety (.cdecl dom :: Γ) body (.sort uR)

/-- Convenience constructor of `ConstantActualMotive` when the supplied motive
body is explicitly `R_out.lift` (`R_out.liftN 1 0`) over exact major domain
`dom = core.majorDom.substAll preArgs.reverse 0`. -/
theorem ConstantActualMotive.of_lifted
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {Γ : List LocalDecl} {preArgs : List Expr} {R_out : Expr} {uR : VLevel}
    (mIdx : Nat) (hmPos : 1 ≤ mIdx) (hmLe : mIdx ≤ r.preArity)
    (hpre_len : preArgs.length = r.preArity)
    (hret : core.recRet = .app (.bvar mIdx) (.bvar 0))
    (hmotive : preArgs[r.preArity - mIdx]'(by omega) =
      .lam (core.majorDom.substAll preArgs.reverse 0) R_out.lift)
    (hbody : TypedHasType ext pg E eqs U safety
      (.cdecl (core.majorDom.substAll preArgs.reverse 0) :: Γ) R_out.lift (.sort uR)) :
    ConstantActualMotive core Γ preArgs mIdx
      (core.majorDom.substAll preArgs.reverse 0) R_out.lift R_out uR where
  mIdx_pos := hmPos
  mIdx_le := hmLe
  preArgs_len := hpre_len
  recRet_eq := hret
  motive_eq := hmotive
  dom_lift := Check.Lift.refl _
  body_no_major := Expr.hasLooseBVar_liftN_gap R_out (Nat.le_refl 0) (Nat.zero_lt_one)
  body_inst_eq := Expr.inst_lift_self R_out (.sort .zero) 0
  body_typed := hbody

/-- Build `ConstantActualMotive` from a `Place`-represented motive (including
closures over earlier parameters and outer locals at arbitrary ambient depth `d`)
opened via `openLayer`, checking `hasLooseBVar 0 = false` on the **actual denoted
body** `denoteAt V b (d + 1) bodyPlace` in `.cdecl (denoteAt V b d domPlace) :: Γ`. -/
theorem ConstantActualMotive.of_place_openLayer
    {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    {Γ : List LocalDecl} {d : Nat} {preArgs : List Expr}
    {motivePlace domPlace bodyPlace : Place Node ExprHead}
    {R_out : Expr} {uR : VLevel}
    (mIdx : Nat) (hmPos : 1 ≤ mIdx) (hmLe : mIdx ≤ r.preArity)
    (hpre_len : preArgs.length = r.preArity)
    (hret : core.recRet = .app (.bvar mIdx) (.bvar 0))
    (hmotiveValid : motivePlace.Valid exprSyntax d)
    (hopen : openLayer V b d motivePlace = .op .lam [(0, domPlace), (1, bodyPlace)])
    (hmotive_at : preArgs[r.preArity - mIdx]'(by omega) = Places.denoteAt V b d motivePlace)
    (hdom_lift : Check.Lift ext pg E eqs U safety Γ
      (core.majorDom.substAll preArgs.reverse 0) (Places.denoteAt V b d domPlace))
    (hno_major : (Places.denoteAt V b (d + 1) bodyPlace).hasLooseBVar 0 = false)
    (hinst_eq : (Places.denoteAt V b (d + 1) bodyPlace).inst (.sort .zero) 0 = R_out)
    (hbody_typed : TypedHasType ext pg E eqs U safety
      (.cdecl (Places.denoteAt V b d domPlace) :: Γ)
      (Places.denoteAt V b (d + 1) bodyPlace) (.sort uR)) :
    ConstantActualMotive core Γ preArgs mIdx
      (Places.denoteAt V b d domPlace) (Places.denoteAt V b (d + 1) bodyPlace) R_out uR where
  mIdx_pos := hmPos
  mIdx_le := hmLe
  preArgs_len := hpre_len
  recRet_eq := hret
  motive_eq := hmotive_at.trans (denoteAt_eq_lam_of_openLayer hmotiveValid hopen)
  dom_lift := hdom_lift
  body_no_major := hno_major
  body_inst_eq := hinst_eq
  body_typed := hbody_typed

/-- Every `ConstantActualMotive` forgets its constancy/typing fields to yield a
`LambdaActualMotive`. -/
theorem ConstantActualMotive.toLambdaActualMotive
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    {core : RecRuleCoreAdmitted ext pg E eqs U safety r}
    {Γ : List LocalDecl} {preArgs : List Expr} {mIdx : Nat} {dom body R_out : Expr} {uR : VLevel}
    (cam : ConstantActualMotive core Γ preArgs mIdx dom body R_out uR) :
    LambdaActualMotive core preArgs mIdx dom body where
  mIdx_pos := cam.mIdx_pos
  mIdx_le := cam.mIdx_le
  preArgs_len := cam.preArgs_len
  recRet_eq := cam.recRet_eq
  motive_eq := cam.motive_eq

/-- Exact evaluation of `core.recRet.substAll (m :: preArgs.reverse) 0` under a
`ConstantActualMotive`: reduces syntactically to `.app (.lam dom body) m`. -/
theorem ConstantActualMotive.recRet_subst_eq
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    {core : RecRuleCoreAdmitted ext pg E eqs U safety r}
    {Γ : List LocalDecl} {preArgs : List Expr} {mIdx : Nat} {dom body R_out : Expr} {uR : VLevel}
    (cam : ConstantActualMotive core Γ preArgs mIdx dom body R_out uR) (m : Expr) :
    core.recRet.substAll (m :: preArgs.reverse) 0 = .app (.lam dom body) m :=
  cam.toLambdaActualMotive.recRet_subst_eq m

/-- Under a `ConstantActualMotive`, `body.inst m 0 = R_out` for EVERY `m : Expr`
(completely independent of the major premise `m`). -/
theorem ConstantActualMotive.body_inst_indep
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    {core : RecRuleCoreAdmitted ext pg E eqs U safety r}
    {Γ : List LocalDecl} {preArgs : List Expr} {mIdx : Nat} {dom body R_out : Expr} {uR : VLevel}
    (cam : ConstantActualMotive core Γ preArgs mIdx dom body R_out uR) (m : Expr) :
    body.inst m 0 = R_out :=
  (inst_eq_of_hasLooseBVar_false cam.body_no_major m (.sort .zero)).trans cam.body_inst_eq

/-- **Beta-reduction of a checked constant actual motive (`constantActualMotive_ret_beta`):**
For EVERY well-typed `m : core.majorDom.substAll preArgs.reverse 0` in actual
context `Γ`, `core.recRet.substAll (m :: preArgs.reverse) 0 ≡_β R_out : Sort uR`,
where `R_out` is completely independent of `m` — yielding both `Check.Lift`
directions! -/
theorem constantActualMotive_ret_beta
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    {core : RecRuleCoreAdmitted ext pg E eqs U safety r}
    {Γ : List LocalDecl} {preArgs : List Expr} {mIdx : Nat} {dom body R_out : Expr} {uR : VLevel}
    (cam : ConstantActualMotive core Γ preArgs mIdx dom body R_out uR)
    {m : Expr}
    (hm : TypedHasType ext pg E eqs U safety Γ m (core.majorDom.substAll preArgs.reverse 0)) :
    TypedDefEq ext pg E eqs U safety Γ
      (core.recRet.substAll (m :: preArgs.reverse) 0) R_out (.sort uR) ∧
    Check.Lift ext pg E eqs U safety Γ
      (core.recRet.substAll (m :: preArgs.reverse) 0) R_out ∧
    Check.Lift ext pg E eqs U safety Γ
      R_out (core.recRet.substAll (m :: preArgs.reverse) 0) := by
  rw [cam.recRet_subst_eq m]
  have hm_dom : TypedHasType ext pg E eqs U safety Γ m dom := cam.dom_lift _ _ hm
  have hbeta : TypedDefEq ext pg E eqs U safety Γ
      (.app (.lam dom body) m) (body.inst m 0) ((Expr.sort uR).inst m 0) :=
    .beta cam.body_typed hm_dom
  simp only [Expr.inst] at hbeta
  rw [cam.body_inst_indep m] at hbeta
  exact ⟨hbeta, Check.Lift.of_sort hbeta, Check.Lift.of_sort (.symm hbeta)⟩

/-- **Regime 1B (Constant actual motive — repeated major steps + `ι`-firing at
fixed `R_out`):**
Works for ANY `R_out` (including arrow types `Nat → L` and 1-constructor
structures!), landing:
1. `TypedDefEq` directly at the fixed, major-independent type `R_out`,
2. `FastTyped` on the fired RHS re-entered at `core.recRet.substAll (major :: preArgs.reverse) 0`
   (using `isRigidAtomicType_app_lam` on both β-redex return types!), and
3. Bidirectional `Check.Lift` between `core.recRet.substAll (major :: preArgs.reverse) 0`
   and `R_out`. -/
theorem rec_constant_motive_major_steps_and_fire_typed_sound
    {ext : Bool} {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {mIdx : Nat} {major dom body R_out : Expr} {uR : VLevel}
    (cam : ConstantActualMotive core cfg.Γ preArgs mIdx dom body R_out uR)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R_out ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll (major :: preArgs.reverse) 0) R_out ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      R_out (core.recRet.substAll (major :: preArgs.reverse) 0) := by
  obtain ⟨hdeq_dep, hfast_reentered, _, _, _⟩ :=
    rec_lambda_motive_major_steps_and_fire_fastTyped_reentry hadm core
      cam.toLambdaActualMotive hctor_len hparams hpre_fill hmajor hred
  obtain ⟨_, hL_to, hL_from⟩ := constantActualMotive_ret_beta cam (hmajor.toTyped hadm.closed)
  exact ⟨hL_to _ _ hdeq_dep, hfast_reentered, hL_to, hL_from⟩

/-- **Regime 1B (Constant actual motive + rigid atomic `R_out` — direct `FastTyped`
re-entry at `R_out`):**
When `isRigidAtomicType cfg.E R_out` holds (e.g., `Nat`, `Bool`, `List A`,
`Either Nat L`, `Sort u`), re-enters `FastTyped` directly at the fixed type `R_out`
for the fired RHS, without needing `uR = core.recRetLvl` and without unique typing. -/
theorem rec_constant_motive_rigid_fastTyped_reentry
    {ext : Bool} {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {mIdx : Nat} {major dom body R_out : Expr} {uR : VLevel}
    (cam : ConstantActualMotive core cfg.Γ preArgs mIdx dom body R_out uR)
    (hR_rigid : isRigidAtomicType cfg.E R_out)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R_out ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R_out := by
  obtain ⟨hdeq_R, hfast_major, _, _⟩ :=
    rec_constant_motive_major_steps_and_fire_typed_sound hadm core cam hctor_len hparams
      hpre_fill hmajor hred
  obtain ⟨hbeta, _, _⟩ := constantActualMotive_ret_beta cam (hmajor.toTyped hadm.closed)
  have hrig_major : isRigidAtomicType cfg.E
      (core.recRet.substAll (major :: preArgs.reverse) 0) := by
    rw [cam.recRet_subst_eq major]; exact isRigidAtomicType_app_lam cfg.E dom body major
  exact ⟨hdeq_R, .conv hfast_major (.atomic hrig_major hR_rigid hbeta)⟩

/-- **Regime 1B (Zero-materialization `Place` corollary for `ConstantActualMotive`):**
Runs `runWhnf (leanHeadService V ext) s d fuel majorPlace = some majorWhnfPlace`
and lands directly at the fixed major-independent type `R_out`. -/
theorem place_rec_constant_motive_whnf_and_fire_typed_sound
    {B Node : Type} (V : Backing exprSyntax B Node) {ext : Bool} {pg : ProjGuardPolicy}
    {eqs : Equation → Prop} (s : LeanStore V ext)
    (hadm : CfgAdmitted ext pg s.cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg s.cfg.E eqs s.cfg.U s.cfg.safety r)
    {d fuel : Nat} {majorPlace majorWhnfPlace : Place Node ExprHead}
    {preArgs ctorArgs : List Expr} {mIdx : Nat} {dom body R_out : Expr} {uR : VLevel}
    (cam : ConstantActualMotive core s.cfg.Γ preArgs mIdx dom body R_out uR)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajorValid : majorPlace.Valid exprSyntax d)
    (hmajor : FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V ext) s d majorPlace)
      (core.majorDom.substAll preArgs.reverse 0))
    (hrun : runWhnf (leanHeadService V ext) s d fuel majorPlace = some majorWhnfPlace)
    (hmajorWhnf : Places.denoteAt (leanBacking V ext) s d majorWhnfPlace =
      (Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :
    majorWhnfPlace.Valid exprSyntax d ∧
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app
        (Places.denoteAt (leanBacking V ext) s d majorPlace))
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R_out ∧
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) R_out ∧
    Check.Lift ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      R_out (core.recRet.substAll
        ((Places.denoteAt (leanBacking V ext) s d majorPlace) :: preArgs.reverse) 0) := by
  obtain ⟨hw, hred, _⟩ := whnfPlace_sound (leanHeadService V ext) s d fuel hmajorValid hrun
  rw [hmajorWhnf] at hred
  obtain ⟨h1, h2, h3, h4⟩ :=
    rec_constant_motive_major_steps_and_fire_typed_sound hadm core cam hctor_len hparams
      hpre_fill hmajor hred
  exact ⟨hw, h1, h2, h3, h4⟩

/-- **Separately Derived Rigid Result (`RigidInstantiatedResult`):**
Packages any separately derived conversion
`Γ ⊢ core.recRet.substAll (major :: preArgs.reverse) 0 ≡ R : Sort uR` in the
actual ambient context `Γ` whose target `R` satisfies `isRigidAtomicType E R`. -/
structure RigidInstantiatedResult
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {r : RecFastRule}
    (core : RecRuleCoreAdmitted ext pg E eqs U safety r)
    (Γ : List LocalDecl) (preArgs : List Expr) (major R : Expr) (uR : VLevel) : Prop where
  preArgs_len : preArgs.length = r.preArity
  ret_to_R : TypedDefEq ext pg E eqs U safety Γ
    (core.recRet.substAll (major :: preArgs.reverse) 0) R (.sort uR)
  R_rigid : isRigidAtomicType E R

/-- **Regime 1B (Separately derived rigid result — repeated major steps + `ι`-firing):**
Lands `TypedDefEq` directly at `R` and delivers bidirectional `Check.Lift`
between both `recRet[major]` / `recRet[ctor]` and `R`, for ANY `RigidInstantiatedResult`
(even when `uR ≠ core.recRetLvl`!). -/
theorem rec_rigid_result_major_steps_and_fire_typed_sound
    {ext : Bool} {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {major R : Expr} {uR : VLevel}
    (rig : RigidInstantiatedResult core cfg.Γ preArgs major R uR)
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0) R ∧
    Check.Lift ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      R (core.recRet.substAll (major :: preArgs.reverse) 0) := by
  obtain ⟨hdeq_dep, _, _, _, hL_back⟩ :=
    rec_major_steps_and_fire_typed_sound hadm core rig.preArgs_len hctor_len hparams
      hpre_fill hmajor hred
  have hL_toR := Check.Lift.of_sort rig.ret_to_R
  have hL_fromR := Check.Lift.of_sort (.symm rig.ret_to_R)
  exact ⟨hL_toR _ _ hdeq_dep, hL_back.trans hL_toR, hL_fromR⟩

/-- **Regime 1B (`FastTyped` re-entry under `RigidInstantiatedResult`):**
Whenever the two instantiated return-type endpoints `recRet[major]` and
`recRet[ctor]` are also rigid atomic (for instance, `.app (.lam _ _) _` or an
applied non-structure family `Vec A _`), re-enters `FastTyped` directly at `R`
via two `StructConvStep.atomic` steps (even if `uR ≠ core.recRetLvl`!). -/
theorem rec_rigid_result_fastTyped_reentry
    {ext : Bool} {pg : ProjGuardPolicy} {cfg : LeanFastCfg ext} {eqs : Equation → Prop}
    (hadm : CfgAdmitted ext pg cfg eqs)
    {r : RecFastRule} (core : RecRuleCoreAdmitted ext pg cfg.E eqs cfg.U cfg.safety r)
    {preArgs ctorArgs : List Expr} {major R : Expr} {uR : VLevel}
    (rig : RigidInstantiatedResult core cfg.Γ preArgs major R uR)
    (hrig_major : isRigidAtomicType cfg.E (core.recRet.substAll (major :: preArgs.reverse) 0))
    (hrig_ctor : isRigidAtomicType cfg.E
      (core.recRet.substAll
        (((Expr.const r.ctorName r.ctorLevels).appN ctorArgs) :: preArgs.reverse) 0))
    (hctor_len : ctorArgs.length = r.ctorParams + r.ctorFields)
    (hparams : ctorArgs.take r.ctorParams = preArgs.take r.ctorParams)
    (hpre_fill : FastFilling ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix core.recPreDoms core.recPreDoms.length) preArgs.reverse)
    (hmajor : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      major (core.majorDom.substAll preArgs.reverse 0))
    (hred : Relation.ReflTransGen (fun x y => leanFastStep cfg x = some y)
      major ((Expr.const r.ctorName r.ctorLevels).appN ctorArgs)) :
    TypedDefEq ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (((Expr.const r.recName r.recLevels).appN preArgs).app major)
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R ∧
    FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R := by
  obtain ⟨hdeq_dep, hfast', hret_eq, _, _⟩ :=
    rec_major_steps_and_fire_typed_sound hadm core rig.preArgs_len hctor_len hparams
      hpre_fill hmajor hred
  have hfast_major : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0)
      (core.recRet.substAll (major :: preArgs.reverse) 0) :=
    .conv hfast' (.atomic hrig_ctor hrig_major (.symm hret_eq))
  have hfast_R : FastTyped ext pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (r.rhsBody.substAll ((ctorArgs.drop r.ctorParams).reverse ++ preArgs.reverse) 0) R :=
    .conv hfast_major (.atomic hrig_major rig.R_rigid rig.ret_to_R)
  exact ⟨.defeqDF rig.ret_to_R hdeq_dep, hfast_R⟩

end Regime1B_Reentry

end Section1_InstantiatedMotive

/-! ============================================================================
# Section 2 — Exact Positive Projection After Level Instantiation (`PProd`)

For universe-polymorphic structures like `PProd.{u, v} : Sort (max u v)`, the
uninstantiated level `max u v` is NOT `neverPropB` under `strictNeverZero` (it
can become `0` at `[0, 0]`), whereas instantiated levels such as `[1, 0]` and
`[0, 1]` satisfy `Check.neverPropB pg (r.lT.inst ls) = true` under both policies,
and `[0, 0]` cleanly yields `false` under both policies.
============================================================================ -/

section Section2_ProjectionAfterLevelInst

/-- `Check.neverPropB pg (.succ l) = true` for every projection-guard policy `pg`
and every universe level `l`. -/
theorem neverPropB_succ (pg : ProjGuardPolicy) (l : VLevel) :
    Check.neverPropB pg (.succ l) = true := by
  cases pg with
  | strictNeverZero => rfl
  | semEqZero =>
    simp only [Check.neverPropB, Bool.not_eq_true', decide_eq_false_iff_not]
    intro heq
    have h0 := VLevel.equiv_def.mp heq []
    simp [VLevel.eval] at h0

/-- If the left operand of `VLevel.max` passes `Check.neverPropB pg`, then so
does `VLevel.max l₁ l₂` (for BOTH `.strictNeverZero` and `.semEqZero`). -/
theorem neverPropB_max_of_left (pg : ProjGuardPolicy) {l₁ l₂ : VLevel}
    (h : Check.neverPropB pg l₁ = true) :
    Check.neverPropB pg (.max l₁ l₂) = true := by
  cases pg with
  | strictNeverZero =>
    simp [Check.neverPropB, levelNeverZero] at h ⊢
    exact Or.inl h
  | semEqZero =>
    simp only [Check.neverPropB, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    intro hmax
    apply h
    rw [VLevel.equiv_def]
    intro ρ
    have hρ := VLevel.equiv_def.mp hmax ρ
    simp only [VLevel.eval, Nat.max_eq_zero_iff] at hρ ⊢
    exact hρ.1

/-- If the right operand of `VLevel.max` passes `Check.neverPropB pg`, then so
does `VLevel.max l₁ l₂` (for BOTH `.strictNeverZero` and `.semEqZero`). -/
theorem neverPropB_max_of_right (pg : ProjGuardPolicy) {l₁ l₂ : VLevel}
    (h : Check.neverPropB pg l₂ = true) :
    Check.neverPropB pg (.max l₁ l₂) = true := by
  cases pg with
  | strictNeverZero =>
    simp [Check.neverPropB, levelNeverZero] at h ⊢
    exact Or.inr h
  | semEqZero =>
    simp only [Check.neverPropB, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    intro hmax
    apply h
    rw [VLevel.equiv_def]
    intro ρ
    have hρ := VLevel.equiv_def.mp hmax ρ
    simp only [VLevel.eval, Nat.max_eq_zero_iff] at hρ ⊢
    exact hρ.2

/-- If the right operand of `VLevel.imax` passes `Check.neverPropB pg`, then so
does `VLevel.imax l₁ l₂` (for BOTH `.strictNeverZero` and `.semEqZero`). -/
theorem neverPropB_imax_of_right (pg : ProjGuardPolicy) {l₁ l₂ : VLevel}
    (h : Check.neverPropB pg l₂ = true) :
    Check.neverPropB pg (.imax l₁ l₂) = true := by
  cases pg with
  | strictNeverZero =>
    simpa [Check.neverPropB, levelNeverZero] using h
  | semEqZero =>
    simp only [Check.neverPropB, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    intro himax
    apply h
    rw [VLevel.equiv_def]
    intro ρ
    have hρ := VLevel.equiv_def.mp himax ρ
    simp only [VLevel.eval, Lean.Nat.imax] at hρ ⊢
    by_cases hz : l₂.eval ρ = 0
    · exact hz
    · rw [ite_eq_right hz] at hρ
      exact (Nat.max_eq_zero_iff.mp hρ).2

/-- `VLevel.max .zero .zero` cleanly fails `Check.neverPropB pg` under EVERY
projection-guard policy `pg` (`.strictNeverZero` and `.semEqZero`). -/
theorem neverPropB_max_zero_zero (pg : ProjGuardPolicy) :
    Check.neverPropB pg (.max .zero .zero) = false := by
  cases pg with
  | strictNeverZero => rfl
  | semEqZero =>
    have heq : VLevel.max .zero .zero ≈ .zero := VLevel.equiv_def.mpr fun _ => rfl
    simp [Check.neverPropB, heq]

/-- Semantic guard corollaries into `projStructNeverProp` via `Check.neverPropB_sound`. -/
theorem projStructNeverProp_succ (pg : ProjGuardPolicy) (l : VLevel) :
    projStructNeverProp pg (.succ l) :=
  Check.neverPropB_sound (neverPropB_succ pg l)

theorem projStructNeverProp_max_of_left (pg : ProjGuardPolicy) {l₁ l₂ : VLevel}
    (h : Check.neverPropB pg l₁ = true) :
    projStructNeverProp pg (.max l₁ l₂) :=
  Check.neverPropB_sound (neverPropB_max_of_left pg h)

theorem projStructNeverProp_max_of_right (pg : ProjGuardPolicy) {l₁ l₂ : VLevel}
    (h : Check.neverPropB pg l₂ = true) :
    projStructNeverProp pg (.max l₁ l₂) :=
  Check.neverPropB_sound (neverPropB_max_of_right pg h)

theorem projStructNeverProp_imax_of_right (pg : ProjGuardPolicy) {l₁ l₂ : VLevel}
    (h : Check.neverPropB pg l₂ = true) :
    projStructNeverProp pg (.imax l₁ l₂) :=
  Check.neverPropB_sound (neverPropB_imax_of_right pg h)

/-- Instantiated `VLevel.max` helpers (`(VLevel.max u v).inst ls = .max (u.inst ls) (v.inst ls)`). -/
theorem neverPropB_max_inst_of_left (pg : ProjGuardPolicy) {u v : VLevel} {ls : List VLevel}
    (h : Check.neverPropB pg (u.inst ls) = true) :
    Check.neverPropB pg ((VLevel.max u v).inst ls) = true :=
  neverPropB_max_of_left pg h

theorem neverPropB_max_inst_of_right (pg : ProjGuardPolicy) {u v : VLevel} {ls : List VLevel}
    (h : Check.neverPropB pg (v.inst ls) = true) :
    Check.neverPropB pg ((VLevel.max u v).inst ls) = true :=
  neverPropB_max_of_right pg h

/-- **Non-dependent polymorphic structures satisfy `FieldTypeTransferable`
unconditionally:**
At field index `j` (`r.nP + j`), bound variables `0 .. j - 1` are the earlier
fields, while `j .. j + r.nP - 1` are the structure parameters. Thus parameter
references are NOT earlier fields, and any non-dependent polymorphic structure
(such as `PProd.{u, v}`, `Prod.{u, v}`, `And`) satisfies `FieldTypeTransferable`
without any rigidity restriction on field types. -/
theorem fieldTypeTransferable_of_nonDependent (E : Env) (r : Check.StructRec) (i : Nat)
    (hnd : ∀ j ≤ i, (hj : r.nP + j < r.ΔC.length) →
      ∀ k < j, (r.ΔC[r.nP + j]'hj).hasLooseBVar k = false) :
    FieldTypeTransferable E r i :=
  fun j hj hlt => Or.inl (hnd j hj hlt)

/-- All-fields variant of `fieldTypeTransferable_of_nonDependent`. -/
theorem fieldTypeTransferable_of_nonDependent_all (E : Env) (r : Check.StructRec)
    (hnd : ∀ j, (hj : r.nP + j < r.ΔC.length) →
      ∀ k < j, (r.ΔC[r.nP + j]'hj).hasLooseBVar k = false) :
    ∀ i, FieldTypeTransferable E r i :=
  fun i => fieldTypeTransferable_of_nonDependent E r i (fun j _ hj => hnd j hj)

/-- **Exact positive projection soundness after level instantiation:**
For a polymorphic structure `r` (such as `PProd.{u, v}` with `r.lT = max u v`),
checking `Check.neverPropB pg (r.lT.inst ls) = true` AFTER instantiating `ls`
is sufficient for BOTH:
1. Fast-path projection firing `projBetaFast cfg r i s = some fields[i]`, AND
2. Full `TypedDefEq` + `FastTyped` soundness at `projFieldType r ls params tn s i`
   (with zero unique typing, over arbitrary ambient `cfg.Γ` including `.ldecl`s). -/
theorem projBeta_after_instL_typed_sound {pg : ProjGuardPolicy}
    {cfg : LeanFastCfg true} {eqs : Equation → Prop}
    (hadm : CfgAdmitted true pg cfg eqs)
    {tn : Name} {r : Check.StructRec} {ls : List VLevel}
    {params fields indices : List Expr} {lvls : List VLevel} {i : Nat}
    (hr : Check.structRec? cfg.E tn = some r)
    (hi : i < r.nF)
    (hparams : params.length = r.nP) (hfields : fields.length = r.nF)
    (hindices : indices.length = r.nI)
    (hls1 : ls.length = r.indU) (hls2 : ls.length = r.ctorU)
    (hlsScope : ∀ l ∈ ls, l.WF cfg.U)
    (hctorScope : r.ctorTy.LevelWF r.ctorU)
    (hnpB : Check.neverPropB pg (r.lT.inst ls) = true)
    (formed : FormedTelescope true pg cfg.E eqs cfg.U cfg.safety [] (r.ΔC.map (·.instL ls)) lvls)
    (htr : FieldTypeTransferable cfg.E r i)
    (hsort : TypedHasType true pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      ((Expr.const tn ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (hs : FastTyped true pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      ((Expr.const r.ctorNm ls).appN (params ++ fields))
      ((Expr.const tn ls).appN (params ++ indices)))
    (hfill : GeneralFilling true pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (telescopePrefix (r.ΔC.map (·.instL ls)) r.nP) params.reverse) :
    projBetaFast cfg r i ((Expr.const r.ctorNm ls).appN (params ++ fields)) =
      some (fields[i]'(hfields.symm ▸ hi)) ∧
    TypedDefEq true pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (.proj tn i ((Expr.const r.ctorNm ls).appN (params ++ fields)))
      (fields[i]'(hfields.symm ▸ hi))
      (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) i) ∧
    FastTyped true pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (fields[i]'(hfields.symm ▸ hi))
      (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) i) := by
  have hfast : projBetaFast cfg r i ((Expr.const r.ctorNm ls).appN (params ++ fields)) =
      some (fields[i]'(hfields.symm ▸ hi)) := by
    unfold projBetaFast
    rw [ite_eq_left rfl, spine_const_appN]
    dsimp only
    have hcond : nameEqB r.ctorNm r.ctorNm = true ∧ i < r.nF ∧
        (params ++ fields).length = r.nP + r.nF ∧
        ls.length = r.indU ∧ ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF cfg.U) ∧
        Check.neverPropB cfg.pg (r.lT.inst ls) = true := by
      refine ⟨nameEqB_iff.mpr rfl, hi, by simp [hparams, hfields], hls1, hls2, hlsScope, ?_⟩
      rwa [hadm.pg_eq]
    rw [ite_eq_left hcond]
    rw [List.getElem?_append_right (by omega : params.length ≤ r.nP + i)]
    have hidx : r.nP + i - params.length = i := by omega
    rw [hidx, List.getElem?_eq_getElem (hfields.symm ▸ hi)]
  have hproj : FastTyped true pg cfg.E eqs cfg.U cfg.safety cfg.Γ
      (.proj tn i ((Expr.const r.ctorNm ls).appN (params ++ fields)))
      (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) i) :=
    .proj rfl hr hi hparams hindices hls1 hls2 hlsScope hctorScope
      (Check.neverPropB_sound hnpB) formed htr hsort hs hfill
  obtain ⟨hdeq, hfast_v⟩ := projBeta_typed_sound hadm hr hfast hproj
  exact ⟨hfast, hdeq, hfast_v⟩

/-- **Zero-materialization `Place` corollary for positive projection after level
instantiation:**
Runs `runWhnf (leanHeadService V true) s d fuel projPlace = some valPlace` over
any `Backing exprSyntax B Node` (including `flatTableBacking`) using the
instantiated `Check.neverPropB pg (r.lT.inst ls) = true` guard, returning
validity, `TypedDefEq`, `FastTyped`, and WHNF termination. -/
theorem place_projBeta_after_instL_typed_sound {B Node : Type}
    (V : Backing exprSyntax B Node) {pg : ProjGuardPolicy}
    {eqs : Equation → Prop} (s : LeanStore V true)
    (hadm : CfgAdmitted true pg s.cfg eqs)
    {d fuel : Nat} {projPlace valPlace : Place Node ExprHead}
    {tn : Name} {r : Check.StructRec} {ls : List VLevel}
    {params indices : List Expr} {target : Expr} {lvls : List VLevel} {i : Nat}
    (hr : Check.structRec? s.cfg.E tn = some r)
    (hi : i < r.nF)
    (hparams : params.length = r.nP) (hindices : indices.length = r.nI)
    (hls1 : ls.length = r.indU) (hls2 : ls.length = r.ctorU)
    (hlsScope : ∀ l ∈ ls, l.WF s.cfg.U)
    (hctorScope : r.ctorTy.LevelWF r.ctorU)
    (hnpB : Check.neverPropB pg (r.lT.inst ls) = true)
    (formed : FormedTelescope true pg s.cfg.E eqs s.cfg.U s.cfg.safety []
      (r.ΔC.map (·.instL ls)) lvls)
    (htr : FieldTypeTransferable s.cfg.E r i)
    (hsort : TypedHasType true pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      ((Expr.const tn ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (htarget : FastTyped true pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      target ((Expr.const tn ls).appN (params ++ indices)))
    (hfill : GeneralFilling true pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (telescopePrefix (r.ΔC.map (·.instL ls)) r.nP) params.reverse)
    (hprojValid : projPlace.Valid exprSyntax d)
    (hprojDen : Places.denoteAt (leanBacking V true) s d projPlace = .proj tn i target)
    (hrun : runWhnf (leanHeadService V true) s d fuel projPlace = some valPlace) :
    valPlace.Valid exprSyntax d ∧
    TypedDefEq true pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (.proj tn i target)
      (Places.denoteAt (leanBacking V true) s d valPlace)
      (projFieldType r ls params tn target i) ∧
    FastTyped true pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V true) s d valPlace)
      (projFieldType r ls params tn target i) ∧
    leanFastStep s.cfg (Places.denoteAt (leanBacking V true) s d valPlace) = none := by
  have hproj : FastTyped true pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (Places.denoteAt (leanBacking V true) s d projPlace)
      (projFieldType r ls params tn target i) := by
    rw [hprojDen]
    exact .proj rfl hr hi hparams hindices hls1 hls2 hlsScope hctorScope
      (Check.neverPropB_sound hnpB) formed htr hsort htarget hfill
  obtain ⟨hv, hdeq, hfast, hwhnf⟩ :=
    leanWhnfPlace_typed_sound V s hadm hprojValid hproj hrun
  rw [hprojDen] at hdeq
  exact ⟨hv, hdeq, hfast, hwhnf⟩

/-- **Exact refusal when `Check.neverPropB` fails after level instantiation:**
Whenever `Check.neverPropB cfg.pg (r.lT.inst ls) = false` (e.g., `PProd` at
`ls = [.zero, .zero]`), `projBetaFast` cleanly returns `none`. -/
theorem projBetaFast_refused_of_neverPropB_false {ext : Bool} (cfg : LeanFastCfg ext)
    {r : Check.StructRec} {ls : List VLevel} {args : List Expr} {i : Nat}
    (href : Check.neverPropB cfg.pg (r.lT.inst ls) = false) :
    projBetaFast cfg r i ((Expr.const r.ctorNm ls).appN args) = none := by
  unfold projBetaFast
  cases ext with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl, spine_const_appN]
    dsimp only
    rw [ite_eq_right]
    intro hcond
    have htrue := hcond.2.2.2.2.2.2
    rw [href] at htrue
    cases htrue

end Section2_ProjectionAfterLevelInst

/-! ============================================================================
# Section 3 — Preservation of Earlier Field Types for Dependent Structures

For a dependent 1-constructor structure `r` (such as `Sigma`, `PSigma`,
`Subtype`, or `DepBox (A : Type) (x : A)`), earlier fields `j < i` may appear
in the type of field `i`. Given explicit `FormedTelescope` on `r.ΔC` (either
already instantiated at `ls` — unconditional over BOTH guard policies — or
polymorphic with `ext = true → ProjGuardStable pg ls`) and earlier-field
projection agreements `s.j ≡ fields[j]` (supplied by `projBeta` /
`LeanHeadService`), `SpineCongruence.LocalDomainFn` proves that
`projFieldType r ls params tn s i` is definitionally equal to the instantiated
constructor field domain, yielding BOTH `Check.Lift` directions over an arbitrary
ambient context `Γ : List LocalDecl` with zero unique typing.
============================================================================ -/

section Section3_DependentEarlierFieldTransport

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U U' : Nat} {safety : DefinitionSafety}

/-- Helper: extract `r.ΔC.length = r.nP + r.nF` from `Check.structRec? E tn = some r`. -/
theorem structRec_deltaC_length {tn : Name} {r : Check.StructRec}
    (hr : Check.structRec? E tn = some r) :
    r.ΔC.length = r.nP + r.nF := by
  obtain ⟨_, _, _, _, _, _, _, _, hΔC⟩ := Check.structRec?_sound hr
  exact hΔC

/-- Helper: build `ComparedLeftSpine` along `r.ctorTy.instL ls` pairing
`params ++ [s.0, ..., s.(i-1)]` against `params ++ fields.take i` given
diagonal parameter typing and earlier-field agreements typed at `projFieldType`. -/
private theorem comparedLeftSpine_proj_vs_fields
    {Γ : List LocalDecl} {tn : Name} {r : Check.StructRec} {ls : List VLevel}
    {params fields : List Expr} {s : Expr} {i : Nat}
    (hr : Check.structRec? E tn = some r)
    (hparams : params.length = r.nP)
    (hfields : fields.length = r.nF)
    (hi : i ≤ r.nF)
    {paramMidTy : Expr}
    (hparamSpine : ComparedLeftSpine ext pg E eqs U' safety Γ
      (r.ctorTy.instL ls) params params paramMidTy)
    (hproj : ∀ (j : Nat) (hj : j < i),
      TypedDefEq ext pg E eqs U' safety Γ
        (.proj tn j s) (fields[j]'(by omega))
        (projFieldType r ls params tn s j)) :
    ∃ resTy, ComparedLeftSpine ext pg E eqs U' safety Γ
      (r.ctorTy.instL ls)
      (params ++ (List.range i).map fun j => Expr.proj tn j s)
      (params ++ fields.take i)
      resTy := by
  have hΔC := structRec_deltaC_length hr
  induction i with
  | zero =>
    exact ⟨paramMidTy, by simpa using hparamSpine⟩
  | succ m ih =>
    have hm_le : m ≤ r.nF := Nat.le_of_succ_le hi
    have hm_lt : m < r.nF := Nat.lt_of_succ_le hi
    obtain ⟨midTy, hprev⟩ := ih hm_le (fun j hj => hproj j (Nat.lt_succ_of_lt hj))
    have hlen_prev : (params ++ (List.range m).map fun j => Expr.proj tn j s).length = r.nP + m := by
      simp [hparams]
    have hlt_Δ : r.nP + m < r.ΔC.length := by omega
    have hres := hprev.resTy_forallTel_instL (by rw [hlen_prev]; exact Nat.le_of_lt hlt_Δ)
    rw [hlen_prev, List.drop_eq_getElem_cons hlt_Δ, Expr.forallTel_cons, Expr.instL,
      Expr.substAll] at hres
    rw [hres] at hprev
    have hdom_eq : (r.ΔC[r.nP + m].instL ls).substAll
        (params ++ (List.range m).map fun j => Expr.proj tn j s).reverse 0 =
        projFieldType r ls params tn s m := by
      unfold projFieldType projEnv
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_Δ, Option.getD_some,
        List.reverse_append]
    have hm_step : TypedDefEq ext pg E eqs U' safety Γ
        (.proj tn m s) (fields[m]'(by omega))
        ((r.ΔC[r.nP + m].instL ls).substAll
          (params ++ (List.range m).map fun j => Expr.proj tn j s).reverse 0) := by
      rw [hdom_eq]
      exact hproj m (Nat.lt_succ_self m)
    have hsnoc := hprev.snoc hm_step
    have hl_eq : params ++ (List.range (m + 1)).map (fun j => Expr.proj tn j s) =
        (params ++ (List.range m).map fun j => Expr.proj tn j s) ++ [.proj tn m s] := by
      simp [List.range_succ, List.append_assoc]
    have hr_eq : params ++ fields.take (m + 1) =
        (params ++ fields.take m) ++ [fields[m]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega : m < fields.length),
        Option.toList_some, List.append_assoc]
    rw [← hl_eq, ← hr_eq] at hsnoc
    exact ⟨_, hsnoc⟩

/-- **Preservation of earlier field types for dependent structures (already
instantiated telescope — unconditional over BOTH `ProjGuardPolicy` values!):**
Given an instantiated `FormedTelescope` on `r.ΔC.map (·.instL ls)` at level `U'`
(requiring ZERO `ProjGuardStable` assumption!), diagonal `ComparedLeftSpine` on
`params ++ fields.take i`, and earlier-field projection agreements
`∀ j < i, Γ ⊢ s.j ≡ fields[j] : projFieldType r ls params tn s j`, proves directly
via `SpineCongruence.LocalDomainFn.domains` that `projFieldType` and the
constructor field domain are definitionally equal at `Sort rLvls[r.nP + i]`,
yielding both `Check.Lift` directions over arbitrary `Γ : List LocalDecl`. -/
theorem dependent_ctor_earlier_fields_preserved_inst
    (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {tn : Name} {r : Check.StructRec} {rLvls : List VLevel}
    {ls : List VLevel} {params fields : List Expr} {i : Nat} {diagResTy : Expr}
    (hr : Check.structRec? E tn = some r)
    (formedInst : FormedTelescope ext pg E eqs U' safety [] (r.ΔC.map (·.instL ls)) rLvls)
    (hparams : params.length = r.nP)
    (hfields : fields.length = r.nF)
    (hi : i < r.nF)
    (hdiag : ComparedLeftSpine ext pg E eqs U' safety Γ (r.ctorTy.instL ls)
      (params ++ fields.take i) (params ++ fields.take i) diagResTy)
    (hproj : ∀ (j : Nat) (hj : j < i),
      TypedDefEq ext pg E eqs U' safety Γ
        (.proj tn j ((Expr.const r.ctorNm ls).appN (params ++ fields)))
        (fields[j]'(by omega))
        (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) j)) :
    let s := (Expr.const r.ctorNm ls).appN (params ++ fields)
    have hlt : r.nP + i < r.ΔC.length := by have := structRec_deltaC_length hr; omega
    TypedDefEq ext pg E eqs U' safety Γ
      (projFieldType r ls params tn s i)
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0)
      (.sort (rLvls[r.nP + i]'(by rw [← formedInst.length_eq, List.length_map]; exact hlt))) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (projFieldType r ls params tn s i)
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0)
      (projFieldType r ls params tn s i) := by
  intro s hlt
  have hlt_map : r.nP + i < (r.ΔC.map (·.instL ls)).length := by simpa using hlt
  obtain ⟨paramMidTy, hparamSpine, _⟩ := hdiag.split_append rfl
  obtain ⟨resTy, hpaired⟩ :=
    comparedLeftSpine_proj_vs_fields hr hparams hfields (Nat.le_of_lt hi) hparamSpine hproj
  -- Build `LocalDomainFn` directly from `formedInst` weakened to `Γ` (no `instL`, no `ProjGuardStable`!)
  have hformedΓ := formedTelescope_weak_nil closed formedInst Γ
  obtain ⟨f, T, fn⟩ := LocalDomainFn.of_formedTelescope_over hformedΓ hlt_map (r.BC.instL ls)
  rw [← Expr.instL_forallTel] at fn
  have hlenP : (params ++ (List.range i).map fun j => Expr.proj tn j s).length = r.nP + i := by
    simp [hparams]
  have hlenD : (params ++ fields.take i).length = r.nP + i := by
    simp [hparams, hfields]; omega
  have hresL := hpaired.resTy_forallTel_instL (by rw [hlenP]; exact Nat.le_of_lt hlt)
  rw [hlenP, List.drop_eq_getElem_cons hlt, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hresL
  rw [hresL] at hpaired
  have hresR := hdiag.resTy_forallTel_instL (by rw [hlenD]; exact Nat.le_of_lt hlt)
  rw [hlenD, List.drop_eq_getElem_cons hlt, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hresR
  rw [hresR] at hdiag
  have hcongr := fn.domains closed hpaired hdiag hlenP
  have hpf_eq : ((r.ΔC[r.nP + i]'hlt).instL ls).substAll
      (params ++ (List.range i).map fun j => Expr.proj tn j s).reverse 0 =
      projFieldType r ls params tn s i := by
    unfold projFieldType projEnv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.reverse_append]
  have hct_eq : ((r.ΔC[r.nP + i]'hlt).instL ls).substAll (params ++ fields.take i).reverse 0 =
      ((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0 := by
    rw [List.reverse_append]
  rw [hpf_eq, hct_eq] at hcongr
  exact ⟨hcongr, Check.Lift.of_sort hcongr, Check.Lift.of_sort (.symm hcongr)⟩

/-- **Preservation of earlier field types for dependent structures (polymorphic
`r.ΔC` with explicit `ext = true → ProjGuardStable pg ls`):**
Over an arbitrary ambient context `Γ : List LocalDecl` (including `.ldecl`s)
and arbitrary `(ext, pg, safety)` with **zero unique typing**:
specializes `formed : FormedTelescope ... [] r.ΔC rLvls` by `ls` via
`FormedTelescope.instL` and delegates to `dependent_ctor_earlier_fields_preserved_inst`,
yielding definitional equality at `Sort (rLvls[r.nP + i].inst ls)` and both
`Check.Lift` directions. -/
theorem dependent_ctor_earlier_fields_preserved
    (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {tn : Name} {r : Check.StructRec} {rLvls : List VLevel}
    {ls : List VLevel} {params fields : List Expr} {i : Nat} {diagResTy : Expr}
    (hr : Check.structRec? E tn = some r)
    (formed : FormedTelescope ext pg E eqs U safety [] r.ΔC rLvls)
    (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    (hparams : params.length = r.nP)
    (hfields : fields.length = r.nF)
    (hi : i < r.nF)
    (hdiag : ComparedLeftSpine ext pg E eqs U' safety Γ (r.ctorTy.instL ls)
      (params ++ fields.take i) (params ++ fields.take i) diagResTy)
    (hproj : ∀ (j : Nat) (hj : j < i),
      TypedDefEq ext pg E eqs U' safety Γ
        (.proj tn j ((Expr.const r.ctorNm ls).appN (params ++ fields)))
        (fields[j]'(by omega))
        (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) j)) :
    let s := (Expr.const r.ctorNm ls).appN (params ++ fields)
    have hlt : r.nP + i < r.ΔC.length := by have := structRec_deltaC_length hr; omega
    TypedDefEq ext pg E eqs U' safety Γ
      (projFieldType r ls params tn s i)
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0)
      (.sort ((rLvls[r.nP + i]'(formed.length_eq ▸ hlt)).inst ls)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (projFieldType r ls params tn s i)
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0)
      (projFieldType r ls params tn s i) := by
  intro s hlt
  have hinst : FormedTelescope ext pg E eqs U' safety []
      (r.ΔC.map (·.instL ls)) (rLvls.map (VLevel.inst ls)) := by
    simpa using formed.instL hls hpg
  simpa only [List.getElem_map] using
    dependent_ctor_earlier_fields_preserved_inst closed hr hinst hparams hfields hi hdiag hproj

/-- **Companion variant (`dependent_ctor_earlier_fields_preserved_from_ctorDom`):**
Same theorem when earlier-field projection agreements `hproj` are typed at the
constructor's own instantiated field domain
`(r.ΔC[r.nP + j].instL ls).substAll ((fields.take j).reverse ++ params.reverse) 0`
instead of `projFieldType` (runs `mixed_domain_congr_of_formedTelescope` with
`params ++ fields.take i` on the left and flips via `TypedDefEq.symm`). -/
theorem dependent_ctor_earlier_fields_preserved_from_ctorDom
    (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {tn : Name} {r : Check.StructRec} {rLvls : List VLevel}
    {ls : List VLevel} {params fields : List Expr} {i : Nat} {diagResTy : Expr}
    (hr : Check.structRec? E tn = some r)
    (formed : FormedTelescope ext pg E eqs U safety [] r.ΔC rLvls)
    (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    (hparams : params.length = r.nP)
    (hfields : fields.length = r.nF)
    (hi : i < r.nF)
    (hdiag : ComparedLeftSpine ext pg E eqs U' safety Γ (r.ctorTy.instL ls)
      (params ++ fields.take i) (params ++ fields.take i) diagResTy)
    (hproj : ∀ (j : Nat) (hj : j < i) (hjΔ : r.nP + j < r.ΔC.length),
      TypedDefEq ext pg E eqs U' safety Γ
        (.proj tn j ((Expr.const r.ctorNm ls).appN (params ++ fields)))
        (fields[j]'(by omega))
        (((r.ΔC[r.nP + j]'hjΔ).instL ls).substAll ((fields.take j).reverse ++ params.reverse) 0)) :
    let s := (Expr.const r.ctorNm ls).appN (params ++ fields)
    have hlt : r.nP + i < r.ΔC.length := by have := structRec_deltaC_length hr; omega
    TypedDefEq ext pg E eqs U' safety Γ
      (projFieldType r ls params tn s i)
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0)
      (.sort ((rLvls[r.nP + i]'(formed.length_eq ▸ hlt)).inst ls)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (projFieldType r ls params tn s i)
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0)
      (projFieldType r ls params tn s i) := by
  intro s hlt
  have hΔC := structRec_deltaC_length hr
  obtain ⟨paramMidTy, hparamSpine, _⟩ := hdiag.split_append rfl
  have hbuild : ∀ (m : Nat), m ≤ i →
      ∃ resTy, ComparedLeftSpine ext pg E eqs U' safety Γ (r.ctorTy.instL ls)
        (params ++ fields.take m)
        (params ++ (List.range m).map fun j => Expr.proj tn j s)
        resTy := by
    intro m hm
    induction m with
    | zero => exact ⟨paramMidTy, by simpa using hparamSpine⟩
    | succ m ih =>
      obtain ⟨midTy, hprev⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < i := Nat.lt_of_succ_le hm
      have hlen_prev : (params ++ fields.take m).length = r.nP + m := by
        simp [hparams, hfields]; omega
      have hmΔ : r.nP + m < r.ΔC.length := by omega
      have hres := hprev.resTy_forallTel_instL (by rw [hlen_prev]; exact Nat.le_of_lt hmΔ)
      rw [hlen_prev, List.drop_eq_getElem_cons hmΔ, Expr.forallTel_cons, Expr.instL,
        Expr.substAll] at hres
      rw [hres] at hprev
      have hstep : TypedDefEq ext pg E eqs U' safety Γ
          (fields[m]'(by omega)) (.proj tn m s)
          (((r.ΔC[r.nP + m]'hmΔ).instL ls).substAll (params ++ fields.take m).reverse 0) := by
        rw [List.reverse_append]
        exact .symm (hproj m hm_lt hmΔ)
      have hsnoc := hprev.snoc hstep
      have hl_eq : params ++ fields.take (m + 1) =
          (params ++ fields.take m) ++ [fields[m]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : m < fields.length),
          Option.toList_some, List.append_assoc]
      have hr_eq : params ++ (List.range (m + 1)).map (fun j => Expr.proj tn j s) =
          (params ++ (List.range m).map fun j => Expr.proj tn j s) ++ [.proj tn m s] := by
        simp [List.range_succ, List.append_assoc]
      rw [← hl_eq, ← hr_eq] at hsnoc
      exact ⟨_, hsnoc⟩
  obtain ⟨resTy, hpaired⟩ := hbuild i (Nat.le_refl i)
  have hcongr_rev :=
    mixed_domain_congr_of_formedTelescope closed formed hls hpg hlt
      (by simp [hparams, hfields]; omega : (params ++ fields.take i).length = r.nP + i)
      hpaired
  have hpf_eq : ((r.ΔC[r.nP + i]'hlt).instL ls).substAll
      (params ++ (List.range i).map fun j => Expr.proj tn j s).reverse 0 =
      projFieldType r ls params tn s i := by
    unfold projFieldType projEnv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.reverse_append]
  have hct_eq : ((r.ΔC[r.nP + i]'hlt).instL ls).substAll (params ++ fields.take i).reverse 0 =
      ((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0 := by
    rw [List.reverse_append]
  rw [hct_eq, hpf_eq] at hcongr_rev
  have hcongr := TypedDefEq.symm hcongr_rev
  exact ⟨hcongr, Check.Lift.of_sort hcongr, Check.Lift.of_sort hcongr_rev⟩

/-- **Zero-materialization `Place` corollary (instantiated telescope — unconditional
over BOTH guard policies):**
Over **any** `Backing exprSyntax Bk Node` (including `exprBacking` and
`flatTableBacking`) and **arbitrary** closure origins `origP origC : Nat`,
delivers sort-typed definitional equality AND both directions of `Check.Lift`
between `.clos domNode projEnvPlaces origP` and `.clos domNode ctorEnvPlaces origC`. -/
theorem place_dependent_ctor_earlier_fields_lift_inst
    {Bk Node : Type} {V : Backing exprSyntax Bk Node} {b : Bk}
    (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {d origP origC : Nat}
    {tn : Name} {r : Check.StructRec} {rLvls : List VLevel}
    {ls : List VLevel} {params fields : List Expr} {i : Nat} {diagResTy : Expr}
    {domNode : Node} {projEnvPlaces ctorEnvPlaces : List (Place Node ExprHead)}
    (hr : Check.structRec? E tn = some r)
    (formedInst : FormedTelescope ext pg E eqs U' safety [] (r.ΔC.map (·.instL ls)) rLvls)
    (hparams : params.length = r.nP)
    (hfields : fields.length = r.nF)
    (hi : i < r.nF)
    (hdomNode : V.denoteNode b domNode =
      (r.ΔC[r.nP + i]'(by have := structRec_deltaC_length hr; omega)).instL ls)
    (hprojEnv : projEnvPlaces.map (Places.denoteAt V b d) =
      projEnv params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) i)
    (hctorEnv : ctorEnvPlaces.map (Places.denoteAt V b d) =
      (fields.take i).reverse ++ params.reverse)
    (hdiag : ComparedLeftSpine ext pg E eqs U' safety Γ (r.ctorTy.instL ls)
      (params ++ fields.take i) (params ++ fields.take i) diagResTy)
    (hproj : ∀ (j : Nat) (hj : j < i),
      TypedDefEq ext pg E eqs U' safety Γ
        (.proj tn j ((Expr.const r.ctorNm ls).appN (params ++ fields)))
        (fields[j]'(by omega))
        (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) j)) :
    have hlt : r.nP + i < r.ΔC.length := by have := structRec_deltaC_length hr; omega
    TypedDefEq ext pg E eqs U' safety Γ
      (Places.denoteAt V b d (.clos domNode projEnvPlaces origP))
      (Places.denoteAt V b d (.clos domNode ctorEnvPlaces origC))
      (.sort (rLvls[r.nP + i]'(by rw [← formedInst.length_eq, List.length_map]; exact hlt))) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (Places.denoteAt V b d (.clos domNode projEnvPlaces origP))
      (Places.denoteAt V b d (.clos domNode ctorEnvPlaces origC)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (Places.denoteAt V b d (.clos domNode ctorEnvPlaces origC))
      (Places.denoteAt V b d (.clos domNode projEnvPlaces origP)) := by
  intro hlt
  let s := (Expr.const r.ctorNm ls).appN (params ++ fields)
  have hlt_map : r.nP + i < (r.ΔC.map (·.instL ls)).length := by simpa using hlt
  have hcl : ((r.ΔC[r.nP + i]'hlt).instL ls).ClosedN (r.nP + i) := by
    simpa [List.getElem_map] using formedInst.domClosedN_nil closed hlt_map
  have hlenP : projEnvPlaces.length = r.nP + i := by
    have h1 := congrArg List.length hprojEnv
    simp [projEnv, hparams] at h1
    omega
  have hlenC : ctorEnvPlaces.length = r.nP + i := by
    have h1 := congrArg List.length hctorEnv
    simp [hparams, hfields] at h1
    omega
  have hdenP : Places.denoteAt V b d (.clos domNode projEnvPlaces origP) =
      projFieldType r ls params tn s i := by
    rw [denoteAt_clos_eq_substAll_zero (V := V) (b := b) (d := d) (orig := origP) hcl hlenP hdomNode,
      hprojEnv]
    unfold projFieldType
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hdenC : Places.denoteAt V b d (.clos domNode ctorEnvPlaces origC) =
      ((r.ΔC[r.nP + i]'hlt).instL ls).substAll ((fields.take i).reverse ++ params.reverse) 0 := by
    rw [denoteAt_clos_eq_substAll_zero (V := V) (b := b) (d := d) (orig := origC) hcl hlenC hdomNode,
      hctorEnv]
  rw [hdenP, hdenC]
  exact dependent_ctor_earlier_fields_preserved_inst closed hr formedInst hparams hfields hi
    hdiag hproj

/-- **Zero-materialization `Place` corollary (`place_dependent_ctor_earlier_fields_lift`):**
Polymorphic `r.ΔC` front-end (with explicit `ext = true → ProjGuardStable pg ls`)
for `place_dependent_ctor_earlier_fields_lift_inst`. -/
theorem place_dependent_ctor_earlier_fields_lift
    {Bk Node : Type} {V : Backing exprSyntax Bk Node} {b : Bk}
    (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {d origP origC : Nat}
    {tn : Name} {r : Check.StructRec} {rLvls : List VLevel}
    {ls : List VLevel} {params fields : List Expr} {i : Nat} {diagResTy : Expr}
    {domNode : Node} {projEnvPlaces ctorEnvPlaces : List (Place Node ExprHead)}
    (hr : Check.structRec? E tn = some r)
    (formed : FormedTelescope ext pg E eqs U safety [] r.ΔC rLvls)
    (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    (hparams : params.length = r.nP)
    (hfields : fields.length = r.nF)
    (hi : i < r.nF)
    (hdomNode : V.denoteNode b domNode =
      (r.ΔC[r.nP + i]'(by have := structRec_deltaC_length hr; omega)).instL ls)
    (hprojEnv : projEnvPlaces.map (Places.denoteAt V b d) =
      projEnv params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) i)
    (hctorEnv : ctorEnvPlaces.map (Places.denoteAt V b d) =
      (fields.take i).reverse ++ params.reverse)
    (hdiag : ComparedLeftSpine ext pg E eqs U' safety Γ (r.ctorTy.instL ls)
      (params ++ fields.take i) (params ++ fields.take i) diagResTy)
    (hproj : ∀ (j : Nat) (hj : j < i),
      TypedDefEq ext pg E eqs U' safety Γ
        (.proj tn j ((Expr.const r.ctorNm ls).appN (params ++ fields)))
        (fields[j]'(by omega))
        (projFieldType r ls params tn ((Expr.const r.ctorNm ls).appN (params ++ fields)) j)) :
    have hlt : r.nP + i < r.ΔC.length := by have := structRec_deltaC_length hr; omega
    TypedDefEq ext pg E eqs U' safety Γ
      (Places.denoteAt V b d (.clos domNode projEnvPlaces origP))
      (Places.denoteAt V b d (.clos domNode ctorEnvPlaces origC))
      (.sort ((rLvls[r.nP + i]'(formed.length_eq ▸ hlt)).inst ls)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (Places.denoteAt V b d (.clos domNode projEnvPlaces origP))
      (Places.denoteAt V b d (.clos domNode ctorEnvPlaces origC)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (Places.denoteAt V b d (.clos domNode ctorEnvPlaces origC))
      (Places.denoteAt V b d (.clos domNode projEnvPlaces origP)) := by
  intro hlt
  have hinst : FormedTelescope ext pg E eqs U' safety []
      (r.ΔC.map (·.instL ls)) (rLvls.map (VLevel.inst ls)) := by
    simpa using formed.instL hls hpg
  simpa only [List.getElem_map] using
    place_dependent_ctor_earlier_fields_lift_inst closed hr hinst hparams hfields hi
      hdomNode hprojEnv hctorEnv hdiag hproj

end Section3_DependentEarlierFieldTransport

/-! ============================================================================
# Section 4 — Concrete Positive & Negative Controls (`Controls`)
============================================================================ -/

namespace Controls

/-! ### FlatExprTable builder helpers -/

def exprValidShapeB : ExprHead → List Nat → Bool
  | .sort _, bs => bs == []
  | .const _ _, bs => bs == []
  | .lit _, bs => bs == []
  | .app, bs => bs == [0, 0]
  | .lam, bs => bs == [0, 1]
  | .forallE, bs => bs == [0, 1]
  | .letE, bs => bs == [0, 0, 1]
  | .proj _ _, bs => bs == [0]

theorem exprValidShapeB_sound {h : ExprHead} {bs : List Nat}
    (hb : exprValidShapeB h bs = true) : exprValidShape h bs := by
  cases h <;> simpa [exprValidShapeB, exprValidShape] using hb

def entryWFB (i : Nat) : NodeForm ExprHead Nat → Bool
  | .bvar _ => true
  | .op head fs =>
    exprValidShapeB head (fs.map Prod.fst) && fs.all (fun p => decide (p.2 < i))

def entriesWFB (arr : Array (NodeForm ExprHead Nat)) : Bool :=
  (List.range arr.size).all fun i =>
    match arr[i]? with
    | some nf => entryWFB i nf
    | none => true

def mkFlatTable (arr : Array (NodeForm ExprHead Nat))
    (h : entriesWFB arr = true) : FlatExprTable where
  entries := arr
  wf := by
    intro i hi head fs hEntry
    unfold entriesWFB at h
    rw [List.all_eq_true] at h
    have hgi := h i (List.mem_range.mpr hi)
    rw [Array.getElem?_eq_getElem hi, hEntry] at hgi
    simp only [entryWFB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hgi
    exact ⟨exprValidShapeB_sound hgi.1, hgi.2⟩

theorem flatDenote_bvar {tbl : FlatExprTable} {i k : Nat} (hi : i < tbl.entries.size)
    (he : tbl.entries[i] = .bvar k) : tbl.denote i = .bvar k := by
  rw [FlatExprTable.denote]
  simp only [hi, ↓reduceDIte]
  split
  · rename_i k' h'; rw [he] at h'; cases h'; rfl
  · rename_i _ _ h'; rw [he] at h'; cases h'

theorem safe_constAllowed {ci : ConstInfo} (h1 : ci.isUnsafe = false)
    (h2 : ci.isPartial = false) : constAllowed .safe ci :=
  ⟨(fun h => by rw [h1] at h; cases h), (fun h => by rw [h2] at h; cases h)⟩

/-! ### Controls 1A, 1B, and Negative 3 — Real Polymorphic Dependent `Nat.rec.{u}` -/

def natZeroInfo : ConstInfo :=
  .ctorInfo natZeroName 0 natE natName 0 0 0 false

def natSuccInfo : ConstInfo :=
  .ctorInfo natSuccName 0 (.forallE natE natE) natName 1 0 1 false

/-- Declared binder domains of real polymorphic dependent `Nat.rec.{u}`:
`(motive : Nat → Sort u) → (zero : motive Nat.zero) →
 (succ : (n : Nat) → motive n → motive (Nat.succ n)) → (t : Nat) → motive t`. -/
def natRecMotiveDom : Expr := .forallE natE (.sort (.param 0))
def natRecZeroDom : Expr := .app (.bvar 0) zeroE
def natRecSuccDom : Expr :=
  .forallE natE (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (succE (.bvar 1))))
def natRecRet : Expr := .app (.bvar 3) (.bvar 0)

def natRecPolyInfo : ConstInfo :=
  .axiomInfo `Nat.rec 1
    (Expr.forallTel [natRecMotiveDom, natRecZeroDom, natRecSuccDom, natE] natRecRet) false

/-- Type family `Fam : Nat → Type` for Negative Control 3 (dependent motive). -/
def famInfo : ConstInfo :=
  .axiomInfo `Fam 0 (.forallE natE (.sort (.succ .zero))) false

/-- Binary rigid type former `Either : Type → Type → Type` and `Either.inl : (A B : Type) → A → Either A B`
for Positive Control 1B (closure-motive over an earlier parameter AND an outer local). -/
def eitherInfo : ConstInfo :=
  .axiomInfo `Either 0
    (.forallE (.sort (.succ .zero)) (.forallE (.sort (.succ .zero)) (.sort (.succ .zero)))) false

def eitherInlInfo : ConstInfo :=
  .axiomInfo `Either.inl 0
    (Expr.forallTel [.sort (.succ .zero), .sort (.succ .zero), .bvar 1]
      (.app (.app (.const `Either []) (.bvar 2)) (.bvar 1))) false

/-- Genuine polymorphic `Spec.Equation` for `Nat.rec.{u}` on `Nat.zero`. -/
def natRecZeroEq : Equation where
  uvars := 1
  lhs := Expr.lamTel [natRecMotiveDom, natRecZeroDom, natRecSuccDom]
    (.app (.app (.app (.app (.const `Nat.rec [.param 0]) (.bvar 2)) (.bvar 1)) (.bvar 0)) zeroE)
  rhs := Expr.lamTel [natRecMotiveDom, natRecZeroDom, natRecSuccDom] (.bvar 1)
  type := Expr.forallTel [natRecMotiveDom, natRecZeroDom, natRecSuccDom]
    (.app (.bvar 2) zeroE)

/-- Genuine polymorphic `Spec.Equation` for `Nat.rec.{u}` on `Nat.succ`. -/
def natRecSuccRhsPoly : Expr :=
  .app (.app (.bvar 1) (.bvar 0))
    (.app (.app (.app (.app (.const `Nat.rec [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))

def natRecSuccEq : Equation where
  uvars := 1
  lhs := Expr.lamTel [natRecMotiveDom, natRecZeroDom, natRecSuccDom, natE]
    (.app (.app (.app (.app (.const `Nat.rec [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (succE (.bvar 0)))
  rhs := Expr.lamTel [natRecMotiveDom, natRecZeroDom, natRecSuccDom, natE] natRecSuccRhsPoly
  type := Expr.forallTel [natRecMotiveDom, natRecZeroDom, natRecSuccDom, natE]
    (.app (.bvar 3) (succE (.bvar 0)))

def natRecLookup (c : Name) : Option ConstInfo :=
  if nameEqB c natName then some natInductInfo
  else if nameEqB c natZeroName then some natZeroInfo
  else if nameEqB c natSuccName then some natSuccInfo
  else if nameEqB c `Nat.rec then some natRecPolyInfo
  else if nameEqB c `Fam then some famInfo
  else if nameEqB c `Either then some eitherInfo
  else if nameEqB c `Either.inl then some eitherInlInfo
  else none

def natRecEnv : Env := ⟨natRecLookup, false⟩

def natRecEqs (df : Equation) : Prop :=
  df = natRecZeroEq ∨ df = natRecSuccEq

/-- Instantiated fast-path `RecFastRule`s for real `Nat.rec.{1}` (`ls = [Sort 1]`). -/
def natRec1ZeroRule : RecFastRule where
  recName := `Nat.rec
  recLevels := [.succ .zero]
  preArity := 3
  ctorName := natZeroName
  ctorLevels := []
  ctorParams := 0
  ctorFields := 0
  rhsBody := .bvar 1

def natRec1SuccRule : RecFastRule where
  recName := `Nat.rec
  recLevels := [.succ .zero]
  preArity := 3
  ctorName := natSuccName
  ctorLevels := []
  ctorParams := 0
  ctorFields := 1
  rhsBody := natRecSuccRhsPoly.instL [.succ .zero]

theorem natRecLookup_cases {c : Name} {ci : ConstInfo}
    (h : natRecEnv.lookup c = some ci) :
    (c = natName ∧ ci = natInductInfo) ∨
    (c = natZeroName ∧ ci = natZeroInfo) ∨
    (c = natSuccName ∧ ci = natSuccInfo) ∨
    (c = `Nat.rec ∧ ci = natRecPolyInfo) ∨
    (c = `Fam ∧ ci = famInfo) ∨
    (c = `Either ∧ ci = eitherInfo) ∨
    (c = `Either.inl ∧ ci = eitherInlInfo) := by
  change natRecLookup c = some ci at h
  unfold natRecLookup at h
  split at h
  · rename_i hc; cases h; exact Or.inl ⟨nameEqB_iff.mp hc, rfl⟩
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))))
  split at h
  · rename_i hc; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nameEqB_iff.mp hc, rfl⟩)))))
  · cases h

theorem natRecEnv_closed : EnvClosed natRecEnv natRecEqs where
  type_closed := by
    intro c ci h
    rcases natRecLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.type, Expr.ClosedN, Expr.forallTel, natInductInfo, natZeroInfo, natSuccInfo,
        natRecPolyInfo, famInfo, eitherInfo, eitherInlInfo, natRecMotiveDom, natRecZeroDom,
        natRecSuccDom, natRecRet, natE, zeroE, succE, succC]
  value_closed := by
    intro c ci val h hdv
    rcases natRecLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.deltaValue?, natInductInfo, natZeroInfo, natSuccInfo,
        natRecPolyInfo, famInfo, eitherInfo, eitherInlInfo] at hdv
  eqn_closed := by
    intro df h
    rcases h with rfl | rfl <;>
      simp [natRecZeroEq, natRecSuccEq, natRecSuccRhsPoly, Expr.lamTel, Expr.forallTel,
        Expr.ClosedN, natRecMotiveDom, natRecZeroDom, natRecSuccDom, natE, zeroE, succE, succC]

/-- **Why static `RecRuleAdmitted.ret_transferable` fails on real `Nat.rec`:**
`natRecRet = .app (.bvar 3) (.bvar 0)` mentions `#0` (`hasLooseBVar 0 = true`)
AND has spine head `.bvar 3` (not `isRigidAtomicType`). -/
theorem natRec_fails_static_ret_transferable :
    ¬ (natRecRet.hasLooseBVar 0 = false ∨ isRigidAtomicType natRecEnv natRecRet) := by
  intro h
  rcases h with hno | hrig
  · simp [natRecRet, Expr.hasLooseBVar] at hno
  · exact hrig.2.1 3 rfl

theorem nr_nat_sort {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ natE (.sort (.succ .zero)) := by
  simpa [natE, natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
    FastTyped.const (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs) (U := 0)
      (safety := .safe) (Γ := Γ) (c := natName) (ci := natInductInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [natInductInfo, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

theorem nr_zero_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ zeroE natE := by
  simpa [zeroE, natZeroInfo, natE, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs) (U := 0)
      (safety := .safe) (Γ := Γ) (c := natZeroName) (ci := natZeroInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [natZeroInfo, ConstInfo.type, natE, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

theorem nr_succ_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ succC (.forallE natE natE) := by
  simpa [succC, natSuccInfo, natE, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs) (U := 0)
      (safety := .safe) (Γ := Γ) (c := natSuccName) (ci := natSuccInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [natSuccInfo, ConstInfo.type, natE, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

theorem nr_natLit_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} (n : Nat) :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ (.lit (.natVal n)) natE := by
  have hc := NatLitArith.lit_ctor (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
    (U := 0) (safety := .safe) (Γ := Γ) rfl rfl
    (nr_zero_fast.toTyped natRecEnv_closed)
    (nr_succ_fast.toTyped natRecEnv_closed) n
  exact .natLit rfl rfl (.trans (.symm hc) hc)

theorem nr_fam_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ (.const `Fam [])
      (.forallE natE (.sort (.succ .zero))) := by
  simpa [famInfo, natE, ConstInfo.type, Expr.instL, VLevel.inst] using
    FastTyped.const (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs) (U := 0)
      (safety := .safe) (Γ := Γ) (c := `Fam) (ci := famInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [famInfo, ConstInfo.type, natE, Expr.LevelWF, VLevel.WF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

theorem nr_either_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ (.const `Either [])
      (.forallE (.sort (.succ .zero)) (.forallE (.sort (.succ .zero)) (.sort (.succ .zero)))) := by
  simpa [eitherInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
    FastTyped.const (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs) (U := 0)
      (safety := .safe) (Γ := Γ) (c := `Either) (ci := eitherInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [eitherInfo, ConstInfo.type, Expr.LevelWF, VLevel.WF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

theorem nr_eitherInl_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ (.const `Either.inl [])
      (Expr.forallTel [.sort (.succ .zero), .sort (.succ .zero), .bvar 1]
        (.app (.app (.const `Either []) (.bvar 2)) (.bvar 1))) := by
  simpa [eitherInlInfo, ConstInfo.type, Expr.forallTel, Expr.instL, VLevel.inst] using
    FastTyped.const (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs) (U := 0)
      (safety := .safe) (Γ := Γ) (c := `Either.inl) (ci := eitherInlInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [eitherInlInfo, ConstInfo.type, Expr.forallTel, Expr.LevelWF, VLevel.WF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

theorem nr_natRec1_fast {pg : ProjGuardPolicy} {Γ : List LocalDecl} :
    FastTyped true pg natRecEnv natRecEqs 0 .safe Γ (.const `Nat.rec [.succ .zero])
      (Expr.forallTel
        [natRecMotiveDom.instL [.succ .zero], natRecZeroDom.instL [.succ .zero],
         natRecSuccDom.instL [.succ .zero], natE]
        natRecRet) := by
  have h0 := FastTyped.const (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
    (U := 0) (safety := .safe) (Γ := Γ) (c := `Nat.rec) (ci := natRecPolyInfo)
    (ls := [.succ .zero]) rfl (safe_constAllowed rfl rfl)
    (by simp [natRecPolyInfo, ConstInfo.type, ConstInfo.uvars, Expr.forallTel,
          natRecMotiveDom, natRecZeroDom, natRecSuccDom, natRecRet, natE, zeroE, succE, succC,
          Expr.LevelWF, VLevel.WF])
    (by intro l hl; simp at hl; subst hl; exact trivial) rfl
  simpa [natRecPolyInfo, ConstInfo.type, Expr.instL, natRecRet, natE] using h0

/-- Instantiated telescope domains of `Nat.rec.{1}`. -/
def natRec1PreDoms : List Expr :=
  [natRecMotiveDom.instL [.succ .zero], natRecZeroDom.instL [.succ .zero],
   natRecSuccDom.instL [.succ .zero]]

def natRec1Lvls : List VLevel :=
  [.imax (.succ .zero) (.succ (.succ .zero)),
   .succ .zero,
   .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)),
   .succ .zero]

theorem natRec1_formed {pg : ProjGuardPolicy} :
    FormedTelescope true pg natRecEnv natRecEqs 0 .safe []
      (natRec1PreDoms ++ [natE]) natRec1Lvls where
  length_eq := rfl
  binder_formed := by
    intro k hk
    rcases k with _ | _ | _ | _ | k
    · -- `motive : Nat → Sort 1`
      exact (FastTyped.forallE nr_nat_sort (FastTyped.sort (l := .succ .zero) trivial)).toTyped
        natRecEnv_closed
    · -- `zero : motive Nat.zero`
      have hm : TypedHasType true pg natRecEnv natRecEqs 0 .safe
          [.cdecl (natRecMotiveDom.instL [.succ .zero])] (.bvar 0)
          (.forallE natE (.sort (.succ .zero))) := by
        simpa [natRecMotiveDom, Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, natE] using
          TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
            (U := 0) (safety := .safe) (Γ := [.cdecl (natRecMotiveDom.instL [.succ .zero])])
            LocalTyLookup.zeroC
      exact .appDF hm (nr_zero_fast.toTyped natRecEnv_closed)
    · -- `succ : (n : Nat) → motive n → motive (Nat.succ n)`
      let Γ2 := telescopePrefixCtx (natRec1PreDoms ++ [natE]) 2
      have hmn : TypedHasType true pg natRecEnv natRecEqs 0 .safe (.cdecl natE :: Γ2)
          (.app (.bvar 2) (.bvar 0)) (.sort (.succ .zero)) := by
        have hm : TypedHasType true pg natRecEnv natRecEqs 0 .safe (.cdecl natE :: Γ2)
            (.bvar 2) (.forallE natE (.sort (.succ .zero))) := by
          simpa [Γ2, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecMotiveDom,
            Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, natE] using
            TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
              (U := 0) (safety := .safe) (Γ := .cdecl natE :: Γ2)
              (.succ (.succ .zeroC))
        exact .appDF hm (.bvar .zeroC)
      have hms : TypedHasType true pg natRecEnv natRecEqs 0 .safe
          (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl natE :: Γ2)
          (.app (.bvar 3) (succE (.bvar 1))) (.sort (.succ .zero)) := by
        have hm : TypedHasType true pg natRecEnv natRecEqs 0 .safe
            (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl natE :: Γ2)
            (.bvar 3) (.forallE natE (.sort (.succ .zero))) := by
          simpa [Γ2, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecMotiveDom,
            Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, natE] using
            TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
              (U := 0) (safety := .safe)
              (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl natE :: Γ2)
              (.succ (.succ (.succ .zeroC)))
        have hn : TypedHasType true pg natRecEnv natRecEqs 0 .safe
            (.cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl natE :: Γ2) (.bvar 1) natE := by
          simpa [Expr.lift, Expr.liftN, natE] using
            TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
              (U := 0) (safety := .safe)
              (Γ := .cdecl (.app (.bvar 2) (.bvar 0)) :: .cdecl natE :: Γ2)
              (.succ .zeroC)
        exact .appDF hm (.appDF (nr_succ_fast.toTyped natRecEnv_closed) hn)
      simpa [Γ2, natRec1PreDoms, natRecSuccDom, natRec1Lvls, Expr.instL, succE, succC, natE] using
        TypedDefEq.forallEDF (nr_nat_sort.toTyped natRecEnv_closed)
          (.forallEDF hmn hms)
    · -- `t : Nat`
      exact nr_nat_sort.toTyped natRecEnv_closed
    · simp [natRec1PreDoms] at hk; omega

theorem natRec1_ret_formed {pg : ProjGuardPolicy} :
    TypedHasType true pg natRecEnv natRecEqs 0 .safe
      (telescopePrefixCtx (natRec1PreDoms ++ [natE]) 4) natRecRet (.sort (.succ .zero)) := by
  have hm : TypedHasType true pg natRecEnv natRecEqs 0 .safe
      (telescopePrefixCtx (natRec1PreDoms ++ [natE]) 4) (.bvar 3)
      (.forallE natE (.sort (.succ .zero))) := by
    simpa [telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecMotiveDom,
      Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, natE] using
      TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
        (U := 0) (safety := .safe)
        (Γ := telescopePrefixCtx (natRec1PreDoms ++ [natE]) 4)
        (.succ (.succ (.succ .zeroC)))
  have ht : TypedHasType true pg natRecEnv natRecEqs 0 .safe
      (telescopePrefixCtx (natRec1PreDoms ++ [natE]) 4) (.bvar 0) natE := by
    simpa [telescopePrefixCtx, telescopePrefix, natRec1PreDoms, Expr.lift, Expr.liftN, natE] using
      TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
        (U := 0) (safety := .safe)
        (Γ := telescopePrefixCtx (natRec1PreDoms ++ [natE]) 4) .zeroC
  exact .appDF hm ht

/-- Genuine `RecRuleCoreAdmitted` for real polymorphic dependent `Nat.rec.{1}` on `Nat.zero`
(ZERO restriction on declared `recRet`!). -/
def natRec1Zero_coreAdmitted {pg : ProjGuardPolicy} :
    RecRuleCoreAdmitted true pg natRecEnv natRecEqs 0 .safe natRec1ZeroRule where
  recPreDoms := natRec1PreDoms
  majorDom := natE
  recRet := natRecRet
  recLvls := natRec1Lvls
  recRetLvl := .succ .zero
  recPreDoms_len := rfl
  rec_decl := ⟨natRecPolyInfo, rfl, safe_constAllowed rfl rfl,
    by simp [natRecPolyInfo, ConstInfo.type, ConstInfo.uvars, Expr.forallTel,
          natRecMotiveDom, natRecZeroDom, natRecSuccDom, natRecRet, natE, zeroE, succE, succC,
          Expr.LevelWF, VLevel.WF],
    by intro l hl; simp [natRec1ZeroRule] at hl; subst hl; exact trivial, rfl,
    by simp [natRecPolyInfo, natRec1ZeroRule, ConstInfo.type, Expr.instL,
          natRec1PreDoms, natRecRet, natE]⟩
  rec_formed := natRec1_formed
  recRet_formed := natRec1_ret_formed
  ctorDoms := []
  ctorRet := natE
  ctorDoms_len := rfl
  ctor_decl := ⟨natZeroInfo, rfl, safe_constAllowed rfl rfl,
    by simp [natZeroInfo, ConstInfo.type, natE, Expr.LevelWF],
    fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  df := natRecZeroEq
  ls_eq := [.succ .zero]
  eq_mem := Or.inl rfl
  eq_allowed := fun h => by cases h
  eq_lhs_wf := by
    simp [natRecZeroEq, Expr.lamTel, natRecMotiveDom, natRecZeroDom, natRecSuccDom,
      natE, zeroE, succE, succC, Expr.LevelWF, VLevel.WF]
  eq_rhs_wf := by
    simp [natRecZeroEq, Expr.lamTel, natRecMotiveDom, natRecZeroDom, natRecSuccDom,
      natE, zeroE, succE, succC, Expr.LevelWF, VLevel.WF]
  eq_ty_wf := by
    simp [natRecZeroEq, Expr.forallTel, natRecMotiveDom, natRecZeroDom, natRecSuccDom,
      natE, zeroE, succE, succC, Expr.LevelWF, VLevel.WF]
  eq_ls_wf := by intro l hl; simp at hl; subst hl; exact trivial
  eq_ls_len := rfl
  eqDoms := natRec1PreDoms
  eqLvls := natRec1Lvls.take 3
  eqLhsBody := .app (.app (.app (.app (.const `Nat.rec [.succ .zero]) (.bvar 2)) (.bvar 1)) (.bvar 0)) zeroE
  eqRet := .app (.bvar 2) zeroE
  eqDoms_len := rfl
  eq_formed :=
    { length_eq := rfl
      binder_formed := fun k hk => by
        have hk4 : k < (natRec1PreDoms ++ [natE]).length := by simp [natRec1PreDoms] at hk ⊢; omega
        have hb := natRec1_formed (pg := pg) |>.binder_formed k hk4
        rcases k with _ | _ | _ | k
        · simpa [natRec1PreDoms, natRec1Lvls] using hb
        · simpa [natRec1PreDoms, natRec1Lvls, telescopePrefixCtx, telescopePrefix] using hb
        · simpa [natRec1PreDoms, natRec1Lvls, telescopePrefixCtx, telescopePrefix] using hb
        · simp [natRec1PreDoms] at hk; omega }
  eq_lhs_eq := by
    simp [natRecZeroEq, Expr.instL, VLevel.inst, natRec1PreDoms, zeroE]
  eq_rhs_eq := by
    simp [natRecZeroEq, natRec1ZeroRule, Expr.instL, natRec1PreDoms]
  eq_ty_eq := by
    simp [natRecZeroEq, Expr.instL, natRec1PreDoms, zeroE]
  eq_lhs_typed := by
    let Γ3 := telescopePrefixCtx natRec1PreDoms 3
    have hrec := nr_natRec1_fast (pg := pg) (Γ := Γ3) |>.toTyped natRecEnv_closed
    have hm : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ3 (.bvar 2)
        (natRecMotiveDom.instL [.succ .zero]) := by
      simpa [Γ3, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecMotiveDom,
        Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, natE] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC))
    have hz : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ3 (.bvar 1)
        (.app (.bvar 2) zeroE) := by
      simpa [Γ3, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecZeroDom,
        Expr.instL, Expr.lift, Expr.liftN, zeroE] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ3) (.succ .zeroC)
    have hs : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ3 (.bvar 0)
        (.forallE natE (.forallE (.app (.bvar 3) (.bvar 0)) (.app (.bvar 4) (succE (.bvar 1))))) := by
      simpa [Γ3, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecSuccDom,
        Expr.instL, Expr.lift, Expr.liftN, natE, succE, succC] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ3) .zeroC
    have h1 := TypedDefEq.appDF hrec hm
    have h2 := TypedDefEq.appDF h1 (by
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, natRecZeroDom, Expr.instL, zeroE] using hz)
    have h3 := TypedDefEq.appDF h2 (by
      simpa [Expr.inst, Expr.instVar, natRecSuccDom, Expr.instL, Expr.liftN, natE, succE, succC] using hs)
    have h3' : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ3
        (.app (.app (.app (.const `Nat.rec [.succ .zero]) (.bvar 2)) (.bvar 1)) (.bvar 0))
        (.forallE natE (.app (.bvar 3) (.bvar 0))) := by
      simpa [natRecRet, Expr.inst, Expr.instVar, Expr.liftN, natE] using h3
    have h4 := TypedDefEq.appDF h3' (nr_zero_fast.toTyped natRecEnv_closed)
    simpa [Γ3, natRec1PreDoms, Expr.inst, Expr.instVar, Expr.liftN, zeroE] using h4
  eq_rhs_fast := by
    simpa [natRec1ZeroRule, telescopePrefixCtx, telescopePrefix, natRec1PreDoms,
      natRecZeroDom, Expr.instL, Expr.lift, Expr.liftN, zeroE] using
      FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
        (U := 0) (safety := .safe) (Γ := telescopePrefixCtx natRec1PreDoms 3) (.succ .zeroC)
  eqDoms_pre := rfl
  ctorParams_le := Nat.zero_le _
  eqDoms_fields_align := fun _ _ _ _ _ _ hj => nomatch hj
  eq_lhs_subst := by
    intro preArgs ctorArgs hpre hctor _
    simp only [natRec1ZeroRule] at hpre hctor ⊢
    rcases preArgs with _ | ⟨m, _ | ⟨z, _ | ⟨s, _ | _⟩⟩⟩
    · simp at hpre
    · simp at hpre
    · simp at hpre
    · rcases ctorArgs with _ | _
      · simp [Expr.substAll, Expr.appN, zeroE]
      · simp at hctor
    · simp at hpre
  eq_ret_subst := by
    intro preArgs ctorArgs hpre hctor _
    simp only [natRec1ZeroRule] at hpre hctor ⊢
    rcases preArgs with _ | ⟨m, _ | ⟨z, _ | ⟨s, _ | _⟩⟩⟩
    · simp at hpre
    · simp at hpre
    · simp at hpre
    · rcases ctorArgs with _ | _
      · simp [Expr.substAll, Expr.appN, natRecRet, zeroE]
      · simp at hctor
    · simp at hpre

/-- Genuine `RecRuleCoreAdmitted` for real polymorphic dependent `Nat.rec.{1}` on `Nat.succ`
(ZERO restriction on declared `recRet`!). -/
def natRec1Succ_coreAdmitted {pg : ProjGuardPolicy} :
    RecRuleCoreAdmitted true pg natRecEnv natRecEqs 0 .safe natRec1SuccRule where
  recPreDoms := natRec1PreDoms
  majorDom := natE
  recRet := natRecRet
  recLvls := natRec1Lvls
  recRetLvl := .succ .zero
  recPreDoms_len := rfl
  rec_decl := ⟨natRecPolyInfo, rfl, safe_constAllowed rfl rfl,
    by simp [natRecPolyInfo, ConstInfo.type, ConstInfo.uvars, Expr.forallTel,
          natRecMotiveDom, natRecZeroDom, natRecSuccDom, natRecRet, natE, zeroE, succE, succC,
          Expr.LevelWF, VLevel.WF],
    by intro l hl; simp [natRec1SuccRule] at hl; subst hl; exact trivial, rfl,
    by simp [natRecPolyInfo, natRec1SuccRule, ConstInfo.type, Expr.instL,
          natRec1PreDoms, natRecRet, natE]⟩
  rec_formed := natRec1_formed
  recRet_formed := natRec1_ret_formed
  ctorDoms := [natE]
  ctorRet := natE
  ctorDoms_len := rfl
  ctor_decl := ⟨natSuccInfo, rfl, safe_constAllowed rfl rfl,
    by simp [natSuccInfo, ConstInfo.type, natE, Expr.LevelWF],
    fun _ h => (List.not_mem_nil h).elim, rfl, rfl⟩
  df := natRecSuccEq
  ls_eq := [.succ .zero]
  eq_mem := Or.inr rfl
  eq_allowed := fun h => by cases h
  eq_lhs_wf := by
    simp [natRecSuccEq, Expr.lamTel, natRecMotiveDom, natRecZeroDom, natRecSuccDom,
      natE, zeroE, succE, succC, Expr.LevelWF, VLevel.WF]
  eq_rhs_wf := by
    simp [natRecSuccEq, natRecSuccRhsPoly, Expr.lamTel, natRecMotiveDom, natRecZeroDom,
      natRecSuccDom, natE, zeroE, succE, succC, Expr.LevelWF, VLevel.WF]
  eq_ty_wf := by
    simp [natRecSuccEq, Expr.forallTel, natRecMotiveDom, natRecZeroDom, natRecSuccDom,
      natE, zeroE, succE, succC, Expr.LevelWF, VLevel.WF]
  eq_ls_wf := by intro l hl; simp at hl; subst hl; exact trivial
  eq_ls_len := rfl
  eqDoms := natRec1PreDoms ++ [natE]
  eqLvls := natRec1Lvls
  eqLhsBody := .app (.app (.app (.app (.const `Nat.rec [.succ .zero]) (.bvar 3)) (.bvar 2)) (.bvar 1))
    (succE (.bvar 0))
  eqRet := .app (.bvar 3) (succE (.bvar 0))
  eqDoms_len := rfl
  eq_formed := natRec1_formed
  eq_lhs_eq := by
    simp [natRecSuccEq, Expr.instL, VLevel.inst, natRec1PreDoms, succE, succC, natE]
  eq_rhs_eq := by
    simp [natRecSuccEq, natRec1SuccRule, Expr.instL, natRec1PreDoms, natE]
  eq_ty_eq := by
    simp [natRecSuccEq, Expr.instL, natRec1PreDoms, succE, succC, natE]
  eq_lhs_typed := by
    let Γ4 := telescopePrefixCtx (natRec1PreDoms ++ [natE]) 4
    have hrec := nr_natRec1_fast (pg := pg) (Γ := Γ4) |>.toTyped natRecEnv_closed
    have hm : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 3)
        (natRecMotiveDom.instL [.succ .zero]) := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecMotiveDom,
        Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, natE] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC)))
    have hz : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 2)
        (.app (.bvar 3) zeroE) := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecZeroDom,
        Expr.instL, Expr.lift, Expr.liftN, zeroE] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC))
    have hs : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 1)
        (.forallE natE (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (succE (.bvar 1))))) := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecSuccDom,
        Expr.instL, Expr.lift, Expr.liftN, natE, succE, succC] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) (.succ .zeroC)
    have hn : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 0) natE := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, Expr.lift, Expr.liftN, natE] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) .zeroC
    have h1 := TypedDefEq.appDF hrec hm
    have h2 := TypedDefEq.appDF h1 (by
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, natRecZeroDom, Expr.instL, zeroE] using hz)
    have h3 := TypedDefEq.appDF h2 (by
      simpa [Expr.inst, Expr.instVar, natRecSuccDom, Expr.instL, Expr.liftN, natE, succE, succC] using hs)
    have h3' : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ4
        (.app (.app (.app (.const `Nat.rec [.succ .zero]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.forallE natE (.app (.bvar 4) (.bvar 0))) := by
      simpa [natRecRet, Expr.inst, Expr.instVar, Expr.liftN, natE] using h3
    have h4 := TypedDefEq.appDF h3' (.appDF (nr_succ_fast.toTyped natRecEnv_closed) hn)
    simpa [Γ4, natRec1PreDoms, Expr.inst, Expr.instVar, Expr.liftN, succE, succC] using h4
  eq_rhs_fast := by
    let Γ4 := telescopePrefixCtx (natRec1PreDoms ++ [natE]) 4
    have hrec := nr_natRec1_fast (pg := pg) (Γ := Γ4)
    have hm : FastTyped true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 3)
        (natRecMotiveDom.instL [.succ .zero]) := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecMotiveDom,
        Expr.instL, VLevel.inst, Expr.lift, Expr.liftN, natE] using
        FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) (.succ (.succ (.succ .zeroC)))
    have hz : FastTyped true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 2)
        (.app (.bvar 3) zeroE) := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecZeroDom,
        Expr.instL, Expr.lift, Expr.liftN, zeroE] using
        FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) (.succ (.succ .zeroC))
    have hs : FastTyped true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 1)
        (.forallE natE (.forallE (.app (.bvar 4) (.bvar 0)) (.app (.bvar 5) (succE (.bvar 1))))) := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, natRecSuccDom,
        Expr.instL, Expr.lift, Expr.liftN, natE, succE, succC] using
        FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) (.succ .zeroC)
    have hn : FastTyped true pg natRecEnv natRecEqs 0 .safe Γ4 (.bvar 0) natE := by
      simpa [Γ4, telescopePrefixCtx, telescopePrefix, natRec1PreDoms, Expr.lift, Expr.liftN, natE] using
        FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ4) .zeroC
    have h1 := FastTyped.app hrec hm
    have h2 := FastTyped.app h1 (by
      simpa [Expr.inst, Expr.instVar, Expr.liftN_zero, natRecZeroDom, Expr.instL, zeroE] using hz)
    have h3 := FastTyped.app h2 (by
      simpa [Expr.inst, Expr.instVar, natRecSuccDom, Expr.instL, Expr.liftN, natE, succE, succC] using hs)
    have h3' : FastTyped true pg natRecEnv natRecEqs 0 .safe Γ4
        (.app (.app (.app (.const `Nat.rec [.succ .zero]) (.bvar 3)) (.bvar 2)) (.bvar 1))
        (.forallE natE (.app (.bvar 4) (.bvar 0))) := by
      simpa [natRecRet, Expr.inst, Expr.instVar, Expr.liftN, natE] using h3
    have hih : FastTyped true pg natRecEnv natRecEqs 0 .safe Γ4
        (.app (.app (.app (.app (.const `Nat.rec [.succ .zero]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))
        (.app (.bvar 3) (.bvar 0)) := by
      simpa [Expr.inst, Expr.instVar, Expr.liftN] using FastTyped.app h3' hn
    have hsn := FastTyped.app hs hn
    have hsn_ih := FastTyped.app hsn
      (by simpa [Expr.inst, Expr.instVar, Expr.liftN] using hih)
    simpa [Γ4, natRec1PreDoms, natRec1SuccRule, natRecSuccRhsPoly, Expr.instL, VLevel.inst,
      Expr.inst, Expr.instVar, Expr.liftN, succE, succC] using hsn_ih
  eqDoms_pre := rfl
  ctorParams_le := Nat.zero_le _
  eqDoms_fields_align := by
    intro preArgs ctorArgs _ _ _ j hj
    have hj0 : j = 0 := by simp [natRec1SuccRule] at hj; omega
    subst hj0
    simp [natRec1SuccRule, natRec1PreDoms, natE, Expr.substAll]
  eq_lhs_subst := by
    intro preArgs ctorArgs hpre hctor _
    simp only [natRec1SuccRule] at hpre hctor ⊢
    rcases preArgs with _ | ⟨m, _ | ⟨z, _ | ⟨s, _ | _⟩⟩⟩
    · simp at hpre
    · simp at hpre
    · simp at hpre
    · rcases ctorArgs with _ | ⟨n, _ | _⟩
      · simp at hctor
      · simp [Expr.substAll, Expr.appN, succE, succC]
      · simp at hctor
    · simp at hpre
  eq_ret_subst := by
    intro preArgs ctorArgs hpre hctor _
    simp only [natRec1SuccRule] at hpre hctor ⊢
    rcases preArgs with _ | ⟨m, _ | ⟨z, _ | ⟨s, _ | _⟩⟩⟩
    · simp at hpre
    · simp at hpre
    · simp at hpre
    · rcases ctorArgs with _ | ⟨n, _ | _⟩
      · simp at hctor
      · simp [Expr.substAll, Expr.appN, natRecRet, succE, succC]
      · simp at hctor
    · simp at hpre

/-- Fast-path configuration over `natRecEnv` (`recRules := []`: `Nat.rec` is NOT
in `cfg.recRules`, yet `cfg` reduces major premises via `β`/`ζ`/`bvarZeta`!). -/
def natRecCfg (pg : ProjGuardPolicy) (Γ : List LocalDecl) : LeanFastCfg true where
  pg := pg
  E := natRecEnv
  U := 0
  safety := .safe
  Γ := Γ
  useDelta := false
  arithL := []
  recRules := []

theorem natRecCfg_admitted (pg : ProjGuardPolicy) {Γ : List LocalDecl}
    (hctx : CtxFastTyped true pg natRecEnv natRecEqs 0 .safe Γ) :
    CfgAdmitted true pg (natRecCfg pg Γ) natRecEqs where
  pg_eq := rfl
  closed := natRecEnv_closed
  ctx_typed := hctx
  delta_admitted := by
    intro c ci val _ hlk _ hdv
    rcases natRecLookup_cases hlk with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.deltaValue?, natInductInfo, natZeroInfo, natSuccInfo,
        natRecPolyInfo, famInfo, eitherInfo, eitherInlInfo] at hdv
  struct_ctor_ret := by
    intro tn r hr
    obtain ⟨_, _, _, _, _, htn, _, _, _⟩ := Check.structRec?_sound hr
    rcases natRecLookup_cases htn with
      ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      simp [natInductInfo, natZeroInfo, natSuccInfo, natRecPolyInfo, famInfo,
        eitherInfo, eitherInlInfo] at heq
  arith_admitted := fun _ h => (List.not_mem_nil h).elim
  rec_admitted := fun _ h => (List.not_mem_nil h).elim

/-- FlatExprTable for Positive Control 1A, Positive Control 1B, and Negative Control 3A:
* `0`: `Nat`
* `1`: `Nat.zero`
* `2`: `Nat.succ`
* `3`: `Nat.succ Nat.zero`
* `4`: `bvar 0`
* `5`: `λ x : Nat => x`
* `6`: `(λ x : Nat => x) (Nat.succ Nat.zero)` (multi-step reducible major premise!)
* `7`: `bvar 1`
* `8`: `bvar 2`
* `9`: `Either`
* `10`: `Either (bvar 1)`
* `11`: `Either (bvar 1) (bvar 2)` (closure body template for Control 1B: `#1` = param, `#2` = outer local!)
* `12`: `λ _ : Nat => Either (bvar 1) (bvar 2)` (closure motive template for Control 1B!)
* `13`: `Fam`
* `14`: `Fam (bvar 1)` (raw syntax body for Negative Control 3A: `hasLooseBVar 0 = false`!)
* `15`: `λ _ : Nat => Fam (bvar 1)`
* `16`: `λ _ : Nat => λ _ : Nat => Fam (bvar 1)`
* `17`: `(λ y z => Fam y) (bvar 0)`
* `18`: `((λ y z => Fam y) (bvar 0)) Nat.zero` (β-reducible body for Negative Control 3A!)
* `19`: `(bvar 1) (bvar 0)` (dependent body template for Control 1C: `#1` = saved `Fam` slot, `#0` = major binder!)
* `20`: `λ _ : Nat => (bvar 1) (bvar 0)` (dependent lambda-motive closure template for Control 1C!) -/
def natRecTableEntries : Array (NodeForm ExprHead Nat) := #[
  .op (.const natName []) [],              -- 0: Nat
  .op (.const natZeroName []) [],          -- 1: Nat.zero
  .op (.const natSuccName []) [],          -- 2: Nat.succ
  .op .app [(0, 2), (0, 1)],               -- 3: Nat.succ Nat.zero
  .bvar 0,                                 -- 4: bvar 0
  .op .lam [(0, 0), (1, 4)],               -- 5: λ x : Nat => x
  .op .app [(0, 5), (0, 3)],               -- 6: (λ x : Nat => x) (Nat.succ Nat.zero)
  .bvar 1,                                 -- 7: bvar 1
  .bvar 2,                                 -- 8: bvar 2
  .op (.const `Either []) [],              -- 9: Either
  .op .app [(0, 9), (0, 7)],               -- 10: Either (bvar 1)
  .op .app [(0, 10), (0, 8)],              -- 11: Either (bvar 1) (bvar 2)
  .op .lam [(0, 0), (1, 11)],              -- 12: λ _ : Nat => Either (bvar 1) (bvar 2)
  .op (.const `Fam []) [],                 -- 13: Fam
  .op .app [(0, 13), (0, 7)],              -- 14: Fam (bvar 1)
  .op .lam [(0, 0), (1, 14)],              -- 15: λ _ : Nat => Fam (bvar 1)
  .op .lam [(0, 0), (1, 15)],              -- 16: λ _ : Nat => λ _ : Nat => Fam (bvar 1)
  .op .app [(0, 16), (0, 4)],              -- 17: (λ y z => Fam y) (bvar 0)
  .op .app [(0, 17), (0, 1)],              -- 18: (λ y z => Fam y) (bvar 0) Nat.zero
  .op .app [(0, 7), (0, 4)],               -- 19: (bvar 1) (bvar 0)
  .op .lam [(0, 0), (1, 19)]               -- 20: λ _ : Nat => (bvar 1) (bvar 0)
]

def natRecFlatTable : FlatExprTable :=
  mkFlatTable natRecTableEntries (by decide)

theorem nrTbl_den_0 : natRecFlatTable.denote 0 = natE := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; rfl
theorem nrTbl_den_1 : natRecFlatTable.denote 1 = zeroE := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; rfl
theorem nrTbl_den_2 : natRecFlatTable.denote 2 = succC := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; rfl
theorem nrTbl_den_3 : natRecFlatTable.denote 3 = succE zeroE := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_1, nrTbl_den_2, exprMkNode, succE]
theorem nrTbl_den_4 : natRecFlatTable.denote 4 = .bvar 0 :=
  flatDenote_bvar (by decide) rfl
theorem nrTbl_den_5 : natRecFlatTable.denote 5 = .lam natE (.bvar 0) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_0, nrTbl_den_4, exprMkNode]
theorem nrTbl_den_6 : natRecFlatTable.denote 6 = .app (.lam natE (.bvar 0)) (succE zeroE) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_5, nrTbl_den_3, exprMkNode]
theorem nrTbl_den_7 : natRecFlatTable.denote 7 = .bvar 1 :=
  flatDenote_bvar (by decide) rfl
theorem nrTbl_den_8 : natRecFlatTable.denote 8 = .bvar 2 :=
  flatDenote_bvar (by decide) rfl
theorem nrTbl_den_9 : natRecFlatTable.denote 9 = .const `Either [] := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; rfl
theorem nrTbl_den_10 : natRecFlatTable.denote 10 = .app (.const `Either []) (.bvar 1) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_9, nrTbl_den_7, exprMkNode]
theorem nrTbl_den_11 :
    natRecFlatTable.denote 11 = .app (.app (.const `Either []) (.bvar 1)) (.bvar 2) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_10, nrTbl_den_8, exprMkNode]
theorem nrTbl_den_12 :
    natRecFlatTable.denote 12 = .lam natE (.app (.app (.const `Either []) (.bvar 1)) (.bvar 2)) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_0, nrTbl_den_11, exprMkNode]
theorem nrTbl_den_13 : natRecFlatTable.denote 13 = .const `Fam [] := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; rfl
theorem nrTbl_den_14 : natRecFlatTable.denote 14 = .app (.const `Fam []) (.bvar 1) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_13, nrTbl_den_7, exprMkNode]
theorem nrTbl_den_19 : natRecFlatTable.denote 19 = .app (.bvar 1) (.bvar 0) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_7, nrTbl_den_4, exprMkNode]
theorem nrTbl_den_20 : natRecFlatTable.denote 20 = .lam natE (.app (.bvar 1) (.bvar 0)) := by
  rw [natRecFlatTable.denote_op (by decide) rfl]; simp [nrTbl_den_0, nrTbl_den_19, exprMkNode]

def natRecFlatStore (pg : ProjGuardPolicy) : LeanStore flatTableBacking true where
  cfg := natRecCfg pg []
  store := natRecFlatTable
  localValNode _ := none
  deltaNode _ _ := none
  recRhsNode _ := none
  localValNode_sound i := by cases i <;> rfl
  deltaNode_sound _ _ := rfl
  recRhsNode_sound _ _ h := by cases h

/-- Ambient `.ldecl` context `let L : Type := Nat` (`d = 1`) for Control 1B. -/
def letNatCtx : List LocalDecl :=
  [.ldecl (.sort (.succ .zero)) natE]

def natRecLocFlatStore (pg : ProjGuardPolicy) : LeanStore flatTableBacking true where
  cfg := natRecCfg pg letNatCtx
  store := natRecFlatTable
  localValNode
    | 0 => some 0
    | _ + 1 => none
  deltaNode _ _ := none
  recRhsNode _ := none
  localValNode_sound i := by
    cases i with
    | zero =>
      simp only [flatTableBacking, Option.map_some, nrTbl_den_0,
        natRecCfg, letNatCtx, Check.localVal?, Expr.lift, Expr.liftN, natE, ↓reduceIte]
    | succ j => cases j <;> rfl
  deltaNode_sound _ _ := rfl
  recRhsNode_sound _ _ h := by cases h

theorem letNatCtx_fastTyped {pg : ProjGuardPolicy} :
    CtxFastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx :=
  ⟨nr_nat_sort, trivial⟩

/-- `runWhnf` on `FlatExprTable` reduces `((fun x : Nat => x) (Nat.succ Nat.zero))`
(node 6) to `.app .app [.clos 2 [] 0, .clos 1 [] 0]` (denoting `Nat.succ Nat.zero`). -/
theorem control1A_major_whnf (pg : ProjGuardPolicy) :
    runWhnf (leanFlatHeadService true) (natRecFlatStore pg) 0 16 (.clos 6 [] 0) =
      some (.app .app [.clos 2 [] 0, .clos 1 [] 0]) := by
  simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
    leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
    leanHeadRoleOf, leanFireHead, leanDemand, openLayer, Place.enterBinders,
    natRecFlatStore, natRecCfg, natRecFlatTable, natRecTableEntries, mkFlatTable,
    FlatExprTable.inspect, isArithHead, findArithOp, recPreArity?]

theorem isRigidAtomicType_nat (E : Env) (h : E.lookup natName = some natInductInfo) :
    isRigidAtomicType E natE := by
  refine ⟨(fun _ _ heq => nomatch heq), (fun _ heq => nomatch heq), (fun c ls heq => ?_)⟩
  simp [natE, Check.spine] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨natInductInfo, h, trivial⟩

theorem isRigidAtomicType_either (A B : Expr) :
    isRigidAtomicType natRecEnv (.app (.app (.const `Either []) A) B) := by
  refine ⟨(fun _ _ heq => nomatch heq), (fun _ heq => ?_), (fun c ls heq => ?_)⟩
  · simp [Check.spine] at heq
  · simp [Check.spine] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨eitherInfo, rfl, trivial⟩

/-- **Positive Control 1A:**
Real polymorphic dependent `Nat.rec.{1}` (whose static `RecRuleAdmitted.ret_transferable`
is provably false by `natRec_fails_static_ret_transferable`!) supplied with constant
motive `fun _ : Nat => Nat`, base `10`, step `fun _ ih => Nat.succ ih`, and
multi-step reducible major premise `((fun x : Nat => x) (Nat.succ Nat.zero))`:
1. Reduces the major premise to `Nat.succ Nat.zero` via `runWhnf` on `FlatExprTable`;
2. Fires `Nat.rec.{1}` on `Nat.succ` and `Nat.zero` via
   `rec_constant_motive_rigid_fastTyped_reentry`;
3. Proves `TypedDefEq ... (Nat.rec.{1} (fun _ => Nat) 10 step ((fun x => x) (Nat.succ Nat.zero))) (Nat.succ 10) Nat`
   AND `FastTyped` re-entry directly at `Nat`! -/
theorem control1A_natRec_constant_motive_full (pg : ProjGuardPolicy) :
    let motive := Expr.lam natE natE
    let base := Expr.lit (.natVal 10)
    let step := Expr.lam natE (.lam natE (succE (.bvar 0)))
    let major := Expr.app (.lam natE (.bvar 0)) (succE zeroE)
    let preArgs := [motive, base, step]
    TypedDefEq true pg natRecEnv natRecEqs 0 .safe []
      (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app major)
      (succE base) natE ∧
    FastTyped true pg natRecEnv natRecEqs 0 .safe []
      (natRec1SuccRule.rhsBody.substAll ([zeroE] ++ preArgs.reverse) 0) natE := by
  intro motive base step major preArgs
  have hcam_succ : ConstantActualMotive (natRec1Succ_coreAdmitted (pg := pg)) [] preArgs 3
      natE natE natE (.succ .zero) := by
    simpa [natRec1Succ_coreAdmitted, Expr.substAll, Expr.lift, Expr.liftN, natE] using
      ConstantActualMotive.of_lifted (natRec1Succ_coreAdmitted (pg := pg)) (preArgs := preArgs)
        (R_out := natE) 3 (by decide) (by decide) rfl rfl rfl
        (nr_nat_sort.toTyped natRecEnv_closed)
  have hcam_zero : ConstantActualMotive (natRec1Zero_coreAdmitted (pg := pg)) [] preArgs 3
      natE natE natE (.succ .zero) := by
    simpa [natRec1Zero_coreAdmitted, Expr.substAll, Expr.lift, Expr.liftN, natE] using
      ConstantActualMotive.of_lifted (natRec1Zero_coreAdmitted (pg := pg)) (preArgs := preArgs)
        (R_out := natE) 3 (by decide) (by decide) rfl rfl rfl
        (nr_nat_sort.toTyped natRecEnv_closed)
  -- Build `FastFilling` for `preArgs = [motive, base, step]`
  have hm_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe [] motive
      (natRecMotiveDom.instL [.succ .zero]) :=
    .lam nr_nat_sort nr_nat_sort
  have hrig_nat : isRigidAtomicType natRecEnv natE := isRigidAtomicType_nat natRecEnv rfl
  have hbeta_m : ∀ (a : Expr), TypedHasType true pg natRecEnv natRecEqs 0 .safe [] a natE →
      StructConvStep true pg natRecEnv natRecEqs 0 .safe [] natE (.app motive a) (.succ .zero) :=
    fun a ha => .atomic hrig_nat (isRigidAtomicType_app_lam natRecEnv natE natE a)
      (.symm (.beta (nr_nat_sort.toTyped natRecEnv_closed) ha))
  have hb_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe [] base (.app motive zeroE) :=
    .conv (nr_natLit_fast 10) (hbeta_m zeroE (nr_zero_fast.toTyped natRecEnv_closed))
  have hpre_fill : FastFilling true pg natRecEnv natRecEqs 0 .safe []
      (telescopePrefix natRec1PreDoms natRec1PreDoms.length) preArgs.reverse := by
    refine .next (.next (.next .empty ?_) ?_) ?_
    · simpa [Expr.substAll, natRecMotiveDom, Expr.instL, VLevel.inst, natE] using hm_fast
    · simpa [Expr.substAll, natRecZeroDom, Expr.instL, zeroE, motive] using hb_fast
    · have hdom_eq : (natRecSuccDom.instL [.succ .zero]).substAll [base, motive] 0 =
          .forallE natE (.forallE (.app motive (.bvar 0)) (.app motive (succE (.bvar 1)))) := by
        simp [natRecSuccDom, Expr.instL, Expr.substAll, Expr.liftN, motive, natE, succE, succC]
      rw [hdom_eq]
      have hbody_ih : FastTyped true pg natRecEnv natRecEqs 0 .safe
          [.cdecl natE, .cdecl natE] (succE (.bvar 0)) natE :=
        .app nr_succ_fast (.bvar .zeroC)
      have hraw : FastTyped true pg natRecEnv natRecEqs 0 .safe [] step
          (.forallE natE (.forallE natE natE)) :=
        .lam nr_nat_sort (.lam nr_nat_sort hbody_ih)
      have hbn : TypedDefEq true pg natRecEnv natRecEqs 0 .safe [.cdecl natE]
          natE (.app motive (.bvar 0)) (.sort (.succ .zero)) :=
        .symm (.beta (nr_nat_sort.toTyped natRecEnv_closed) (.bvar .zeroC))
      have hbs : TypedDefEq true pg natRecEnv natRecEqs 0 .safe [.cdecl natE, .cdecl natE]
          natE (.app motive (succE (.bvar 1))) (.sort (.succ .zero)) := by
        have hn1 : TypedHasType true pg natRecEnv natRecEqs 0 .safe [.cdecl natE, .cdecl natE]
            (.bvar 1) natE := by
          simpa [Expr.lift, Expr.liftN, natE] using
            TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
              (U := 0) (safety := .safe) (Γ := [.cdecl natE, .cdecl natE]) (.succ .zeroC)
        exact .symm (.beta (nr_nat_sort.toTyped natRecEnv_closed)
          (.appDF (nr_succ_fast.toTyped natRecEnv_closed) hn1))
      exact .conv hraw
        (.forallE (.refl (nr_nat_sort.toTyped natRecEnv_closed))
          (.forallE (.atomic hrig_nat (isRigidAtomicType_app_lam natRecEnv natE natE (.bvar 0)) hbn)
            (.atomic hrig_nat (isRigidAtomicType_app_lam natRecEnv natE natE (succE (.bvar 1))) hbs)))
  have hmajor_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe [] major natE :=
    .app (.lam nr_nat_sort (.bvar .zeroC)) (.app nr_succ_fast nr_zero_fast)
  have hmajorValid : (Place.clos 6 [] 0 : Place Nat ExprHead).Valid exprSyntax 0 :=
    ⟨by simp, by simp⟩
  have hmajorDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 0
      (.clos 6 [] 0) = major := by
    rw [denoteAt_clos_eq_substAll]; simp [leanBacking, flatTableBacking, natRecFlatStore, nrTbl_den_6,
      Expr.substAll_nil, Expr.liftN_zero, major]
  have hwhnfDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 0
      (.app .app [.clos 2 [] 0, .clos 1 [] 0]) = (Expr.const natSuccName []).appN [zeroE] := by
    rw [denoteAt_app, List.map_cons, List.map_cons, List.map_nil,
      denoteAt_clos_eq_substAll, denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecFlatStore, nrTbl_den_2, nrTbl_den_1,
      Expr.substAll_nil, Expr.liftN_zero, exprSyntax, exprMkNode, Expr.appN, succC, zeroE]
  have hadm := natRecCfg_admitted pg (Γ := []) trivial
  -- Step 1: Fire `Nat.rec.{1}` on `((λ x => x) (Nat.succ Nat.zero))` via `runWhnf` + Regime 1B
  obtain ⟨_, hred_maj, _⟩ :=
    whnfPlace_sound (leanFlatHeadService true) (natRecFlatStore pg) 0 16 hmajorValid
      (control1A_major_whnf pg)
  rw [hmajorDen, hwhnfDen] at hred_maj
  obtain ⟨hfire_succ_deq, hfire_succ_fast⟩ :=
    rec_constant_motive_rigid_fastTyped_reentry hadm (natRec1Succ_coreAdmitted (pg := pg))
      hcam_succ hrig_nat (ctorArgs := [zeroE]) rfl rfl hpre_fill hmajor_fast hred_maj
  -- Step 2: Fire the inner `Nat.rec.{1} ... Nat.zero ↦ base` via Regime 1B
  obtain ⟨hfire_zero_deq, _⟩ :=
    rec_constant_motive_rigid_fastTyped_reentry hadm (natRec1Zero_coreAdmitted (pg := pg))
      hcam_zero hrig_nat (ctorArgs := []) rfl rfl hpre_fill nr_zero_fast .refl
  simp [natRecCfg, natRec1ZeroRule, preArgs, Expr.substAll] at hfire_zero_deq
  -- Step 3: Reduce `step Nat.zero (Nat.rec ... Nat.zero) ≡ step Nat.zero 10 ≡ Nat.succ 10 : Nat`
  have hstep_ty : TypedHasType true pg natRecEnv natRecEqs 0 .safe [] step
      (.forallE natE (.forallE natE natE)) :=
    .lamDF (nr_nat_sort.toTyped natRecEnv_closed)
      (.lamDF (nr_nat_sort.toTyped natRecEnv_closed)
        (.appDF (nr_succ_fast.toTyped natRecEnv_closed) (.bvar .zeroC)))
  have hstep_app : TypedDefEq true pg natRecEnv natRecEqs 0 .safe []
      (.app (.app step zeroE) (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app zeroE))
      (.app (.app step zeroE) base) natE :=
    .appDF (.appDF hstep_ty (nr_zero_fast.toTyped natRecEnv_closed)) hfire_zero_deq
  have hbeta1 : TypedDefEq true pg natRecEnv natRecEqs 0 .safe []
      (.app step zeroE) (.lam natE (succE (.bvar 0))) (.forallE natE natE) :=
    .beta (.lamDF (nr_nat_sort.toTyped natRecEnv_closed)
      (.appDF (nr_succ_fast.toTyped natRecEnv_closed) (.bvar .zeroC)))
      (nr_zero_fast.toTyped natRecEnv_closed)
  have hbeta2 : TypedDefEq true pg natRecEnv natRecEqs 0 .safe []
      (.app (.lam natE (succE (.bvar 0))) base) (succE base) natE :=
    .beta (.appDF (nr_succ_fast.toTyped natRecEnv_closed) (.bvar .zeroC))
      ((nr_natLit_fast 10).toTyped natRecEnv_closed)
  have hstep_eval : TypedDefEq true pg natRecEnv natRecEqs 0 .safe []
      (.app (.app step zeroE) base) (succE base) natE :=
    .trans (.appDF hbeta1 ((nr_natLit_fast 10).toTyped natRecEnv_closed)) hbeta2
  have hrhs_eq : natRec1SuccRule.rhsBody.substAll ([zeroE] ++ preArgs.reverse) 0 =
      .app (.app step zeroE) (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app zeroE) := by
    simp [natRec1SuccRule, natRecSuccRhsPoly, preArgs, Expr.instL, VLevel.inst, Expr.substAll,
      Expr.appN, step, zeroE, motive, base, succE, succC]
  change TypedDefEq true pg natRecEnv natRecEqs 0 .safe []
      (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app major)
      (natRec1SuccRule.rhsBody.substAll ([zeroE] ++ preArgs.reverse) 0) natE at hfire_succ_deq
  change FastTyped true pg natRecEnv natRecEqs 0 .safe []
      (natRec1SuccRule.rhsBody.substAll ([zeroE] ++ preArgs.reverse) 0) natE at hfire_succ_fast
  rw [hrhs_eq] at hfire_succ_deq
  exact ⟨.trans hfire_succ_deq (.trans hstep_app hstep_eval), hfire_succ_fast⟩

/-- **Positive Control 1B (Closure-motive over earlier parameter + outer local
at depth `d = 1` in `.ldecl` context `letNatCtx` on `FlatExprTable`):**
`motivePlace = Place.clos 12 [.clos 0 [] 1] 1` closes over earlier parameter
`paramPlace = .clos 0 [] 1` (`Nat`) AND references the outer local `L : Type := Nat`
at `#0` in `letNatCtx` (`d = 1`):
* Denoted motive body `bodyExpr = Either Nat (.bvar 1)` satisfies
  `bodyExpr.hasLooseBVar 0 = false` AND `bodyExpr.hasLooseBVar 1 = true`!
* Dropping unused major `#0` lowers `#1 ↦ #0`, yielding `R_out = Either Nat L`
  (`.app (.app (.const `Either []) natE) (.bvar 0)`) in the actual context `letNatCtx`!
* Runs `runWhnf` on `FlatExprTable` at depth `1` (`majorPlace = .clos 6 [] 0 ↦ .clos 3 [] 0`),
  builds `ConstantActualMotive` via `ConstantActualMotive.of_place_openLayer`,
  fires `Nat.rec.{1}` via `whnfPlace_sound` + `rec_constant_motive_rigid_fastTyped_reentry`,
  and re-enters `FastTyped` at `Either Nat L`! -/
theorem control1B_closure_motive_outer_local (pg : ProjGuardPolicy) :
    let motivePlace : Place Nat ExprHead := .clos 12 [.clos 0 [] 1] 1
    let bodyExpr : Expr := .app (.app (.const `Either []) natE) (.bvar 1)
    let R_out : Expr := .app (.app (.const `Either []) natE) (.bvar 0)
    let base : Expr := .app (.app (.app (.const `Either.inl []) natE) (.bvar 0)) (.lit (.natVal 10))
    let step : Expr := .lam natE (.lam bodyExpr (.bvar 0))
    let preArgs : List Expr := [.lam natE bodyExpr, base, step]
    let majorPlace : Place Nat ExprHead := .clos 6 [] 0
    motivePlace.Valid exprSyntax 1 ∧
    Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1 motivePlace =
      .lam natE bodyExpr ∧
    bodyExpr.hasLooseBVar 0 = false ∧
    bodyExpr.hasLooseBVar 1 = true ∧
    (∀ m : Expr, bodyExpr.inst m 0 = R_out) ∧
    TypedDefEq true pg natRecEnv natRecEqs 0 .safe letNatCtx
      (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app
        (Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1 majorPlace))
      (natRec1SuccRule.rhsBody.substAll ([zeroE] ++ preArgs.reverse) 0) R_out ∧
    FastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx
      (natRec1SuccRule.rhsBody.substAll ([zeroE] ++ preArgs.reverse) 0) R_out := by
  intro motivePlace bodyExpr R_out base step preArgs majorPlace
  have hmValid : motivePlace.Valid exprSyntax 1 :=
    ⟨by simp [motivePlace], by simp [motivePlace]⟩
  have hparamDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1
      (.clos 0 [] 1) = natE := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecLocFlatStore, nrTbl_den_0, Expr.substAll_nil,
      Expr.liftN_zero]
  have hmDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1
      motivePlace = .lam natE bodyExpr := by
    rw [denoteAt_clos_eq_substAll]
    simp only [List.map_cons, List.map_nil, hparamDen]
    simp [leanBacking, flatTableBacking, natRecLocFlatStore, nrTbl_den_12,
      Expr.substAll, Expr.liftN, natE, bodyExpr]
  have hno0 : bodyExpr.hasLooseBVar 0 = false := rfl
  have hyes1 : bodyExpr.hasLooseBVar 1 = true := rfl
  have hindep : ∀ m : Expr, bodyExpr.inst m 0 = R_out := fun m => by
    simp [bodyExpr, R_out, Expr.inst, Expr.instVar, natE]
  -- Check `bodyExpr : Sort 1` in `.cdecl natE :: letNatCtx` (where `#1` is `L : Type := Nat`)
  have hL_sort_1 : FastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx
      (.bvar 0) (.sort (.succ .zero)) := by
    simpa [letNatCtx, Expr.lift, Expr.liftN] using
      FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
        (U := 0) (safety := .safe) (Γ := letNatCtx) .zeroL
  have hL_sort_2 : FastTyped true pg natRecEnv natRecEqs 0 .safe (.cdecl natE :: letNatCtx)
      (.bvar 1) (.sort (.succ .zero)) := by
    simpa [letNatCtx, Expr.lift, Expr.liftN] using
      FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
        (U := 0) (safety := .safe) (Γ := .cdecl natE :: letNatCtx) (.succ .zeroL)
  have hbody_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe (.cdecl natE :: letNatCtx)
      bodyExpr (.sort (.succ .zero)) :=
    .app (.app nr_either_fast nr_nat_sort) hL_sort_2
  -- Open `motivePlace` via `openLayer` and construct `ConstantActualMotive`!
  have hopen : openLayer (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1 motivePlace =
      .op .lam [(0, .clos 0 [.clos 0 [] 1] 1),
                (1, Place.enterBinders 1 1 11 [.clos 0 [] 1] 1)] := by
    simp [openLayer, leanBacking, flatTableBacking, natRecLocFlatStore, natRecFlatTable,
      natRecTableEntries, mkFlatTable, FlatExprTable.inspect, motivePlace, Place.enterBinders,
      freshRigids]
  have hdomDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1
      (.clos 0 [.clos 0 [] 1] 1) = natE := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecLocFlatStore, nrTbl_den_0, Expr.substAll, natE]
  have hbodyDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 2
      (Place.enterBinders 1 1 11 [.clos 0 [] 1] 1) = bodyExpr := by
    have hlam := denoteAt_eq_lam_of_openLayer hmValid hopen
    rw [hmDen] at hlam
    exact (Expr.lam.inj hlam).2.symm
  have hcam_succ : ConstantActualMotive (natRec1Succ_coreAdmitted (pg := pg)) letNatCtx preArgs 3
      natE bodyExpr R_out (.succ .zero) := by
    have h := ConstantActualMotive.of_place_openLayer (V := leanBacking flatTableBacking true)
      (b := natRecLocFlatStore pg) (natRec1Succ_coreAdmitted (pg := pg))
      (Γ := letNatCtx) (d := 1) (preArgs := preArgs) (R_out := R_out) (uR := .succ .zero)
      3 (by decide) (by decide) rfl rfl hmValid hopen
      (by simpa [preArgs, natRec1SuccRule] using hmDen.symm)
      (by rw [hdomDen]; exact Check.Lift.refl _)
      (by rw [hbodyDen]; rfl)
      (by rw [hbodyDen]; exact hindep (.sort .zero))
      (by rw [hdomDen, hbodyDen]; exact hbody_fast.toTyped natRecEnv_closed)
    rwa [hdomDen, hbodyDen] at h
  -- Build `FastFilling` for `preArgs = [.lam natE bodyExpr, base, step]` in `letNatCtx`
  have hm_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx
      (.lam natE bodyExpr) (natRecMotiveDom.instL [.succ .zero]) :=
    .lam nr_nat_sort hbody_fast
  have hbase_raw : FastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx base R_out := by
    have h1 := FastTyped.app (nr_eitherInl_fast (pg := pg) (Γ := letNatCtx))
      (nr_nat_sort (pg := pg) (Γ := letNatCtx))
    have h2 := FastTyped.app h1 hL_sort_1
    have h3 := FastTyped.app h2 (by
      simpa [Expr.inst, Expr.instVar, Expr.liftN, natE] using
        nr_natLit_fast (pg := pg) (Γ := letNatCtx) 10)
    simpa [Expr.inst, Expr.instVar, Expr.liftN, base, R_out, natE] using h3
  have hrig_R : isRigidAtomicType natRecEnv R_out := isRigidAtomicType_either natE (.bvar 0)
  have hrig_body : isRigidAtomicType natRecEnv bodyExpr := isRigidAtomicType_either natE (.bvar 1)
  have hbeta0 : TypedDefEq true pg natRecEnv natRecEqs 0 .safe letNatCtx
      (.app (.lam natE bodyExpr) zeroE) R_out (.sort (.succ .zero)) := by
    have hb := TypedDefEq.beta (hbody_fast.toTyped natRecEnv_closed)
      (nr_zero_fast.toTyped natRecEnv_closed)
    simpa [hindep zeroE, Expr.inst] using hb
  have hbase_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx
      base (.app (.lam natE bodyExpr) zeroE) :=
    .conv hbase_raw (.atomic hrig_R (isRigidAtomicType_app_lam natRecEnv natE bodyExpr zeroE)
      (.symm hbeta0))
  have hpre_fill : FastFilling true pg natRecEnv natRecEqs 0 .safe letNatCtx
      (telescopePrefix natRec1PreDoms natRec1PreDoms.length) preArgs.reverse := by
    refine .next (.next (.next .empty ?_) ?_) ?_
    · simpa [Expr.substAll, natRecMotiveDom, Expr.instL, VLevel.inst, natE] using hm_fast
    · simpa [Expr.substAll, natRecZeroDom, Expr.instL, zeroE] using hbase_fast
    · have hdom_eq : (natRecSuccDom.instL [.succ .zero]).substAll [base, .lam natE bodyExpr] 0 =
          .forallE natE (.forallE (.app (.lam natE (.app (.app (.const `Either []) natE) (.bvar 2))) (.bvar 0))
            (.app (.lam natE (.app (.app (.const `Either []) natE) (.bvar 3))) (succE (.bvar 1)))) := by
        simp [natRecSuccDom, Expr.instL, Expr.substAll, Expr.liftN, bodyExpr, natE, succE, succC]
      rw [hdom_eq]
      have hraw : FastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx step
          (.forallE natE (.forallE bodyExpr bodyExpr.lift)) :=
        .lam nr_nat_sort (.lam hbody_fast (.bvar .zeroC))
      -- Inside `Γ₁ = .cdecl natE :: letNatCtx`, `bodyExpr = Either Nat #1`,
      -- and `(.lam natE (Either Nat #2)).app #0 ≡ Either Nat #1 = bodyExpr`!
      have hL_sort_3 : TypedHasType true pg natRecEnv natRecEqs 0 .safe
          (.cdecl natE :: .cdecl natE :: letNatCtx) (.bvar 2) (.sort (.succ .zero)) := by
        simpa [letNatCtx, Expr.lift, Expr.liftN] using
          TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
            (U := 0) (safety := .safe) (Γ := .cdecl natE :: .cdecl natE :: letNatCtx)
            (.succ (.succ .zeroL))
      have hb1 : TypedDefEq true pg natRecEnv natRecEqs 0 .safe (.cdecl natE :: letNatCtx)
          bodyExpr (.app (.lam natE (.app (.app (.const `Either []) natE) (.bvar 2))) (.bvar 0))
          (.sort (.succ .zero)) := by
        have hbt : TypedHasType true pg natRecEnv natRecEqs 0 .safe
            (.cdecl natE :: .cdecl natE :: letNatCtx)
            (.app (.app (.const `Either []) natE) (.bvar 2)) (.sort (.succ .zero)) :=
          .appDF (.appDF (nr_either_fast.toTyped natRecEnv_closed)
            (nr_nat_sort.toTyped natRecEnv_closed)) hL_sort_3
        simpa [bodyExpr, Expr.inst, Expr.instVar, natE] using
          TypedDefEq.symm (.beta hbt (.bvar .zeroC))
      have hL_sort_4 : TypedHasType true pg natRecEnv natRecEqs 0 .safe
          (.cdecl natE :: .cdecl bodyExpr :: .cdecl natE :: letNatCtx)
          (.bvar 3) (.sort (.succ .zero)) := by
        simpa [letNatCtx, Expr.lift, Expr.liftN] using
          TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
            (U := 0) (safety := .safe)
            (Γ := .cdecl natE :: .cdecl bodyExpr :: .cdecl natE :: letNatCtx)
            (.succ (.succ (.succ .zeroL)))
      have hb2 : TypedDefEq true pg natRecEnv natRecEqs 0 .safe
          (.cdecl bodyExpr :: .cdecl natE :: letNatCtx)
          bodyExpr.lift
          (.app (.lam natE (.app (.app (.const `Either []) natE) (.bvar 3))) (succE (.bvar 1)))
          (.sort (.succ .zero)) := by
        have hbt : TypedHasType true pg natRecEnv natRecEqs 0 .safe
            (.cdecl natE :: .cdecl bodyExpr :: .cdecl natE :: letNatCtx)
            (.app (.app (.const `Either []) natE) (.bvar 3)) (.sort (.succ .zero)) :=
          .appDF (.appDF (nr_either_fast.toTyped natRecEnv_closed)
            (nr_nat_sort.toTyped natRecEnv_closed)) hL_sort_4
        have hn1 : TypedHasType true pg natRecEnv natRecEqs 0 .safe
            (.cdecl bodyExpr :: .cdecl natE :: letNatCtx) (.bvar 1) natE := by
          simpa [Expr.lift, Expr.liftN, natE] using
            TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
              (U := 0) (safety := .safe)
              (Γ := .cdecl bodyExpr :: .cdecl natE :: letNatCtx) (.succ .zeroC)
        simpa [bodyExpr, Expr.lift, Expr.liftN, Expr.inst, Expr.instVar, natE, succE] using
          TypedDefEq.symm (.beta hbt (.appDF (nr_succ_fast.toTyped natRecEnv_closed) hn1))
      have hrig_body_lift : isRigidAtomicType natRecEnv bodyExpr.lift :=
        isRigidAtomicType_either natE (.bvar 2)
      exact .conv hraw
        (.forallE (.refl (nr_nat_sort.toTyped natRecEnv_closed))
          (.forallE (.atomic hrig_body (isRigidAtomicType_app_lam natRecEnv _ _ _) hb1)
            (.atomic hrig_body_lift (isRigidAtomicType_app_lam natRecEnv _ _ _) hb2)))
  -- Run `runWhnf` at depth `1` on `majorPlace = .clos 6 [] 0`!
  have hrun_loc : runWhnf (leanFlatHeadService true) (natRecLocFlatStore pg) 1 16 majorPlace =
      some (.app .app [.clos 2 [] 0, .clos 1 [] 0]) := by
    simp [majorPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, openLayer, Place.enterBinders,
      natRecLocFlatStore, natRecCfg, natRecFlatTable, natRecTableEntries, mkFlatTable,
      FlatExprTable.inspect, isArithHead, findArithOp, recPreArity?]
  have hmajorValid : majorPlace.Valid exprSyntax 1 :=
    ⟨by simp [majorPlace], by simp [majorPlace]⟩
  have hmajorDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1
      majorPlace = .app (.lam natE (.bvar 0)) (succE zeroE) := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecLocFlatStore, nrTbl_den_6, Expr.substAll_nil,
      Expr.liftN, natE, succE, succC, zeroE]
  have hwhnfDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1
      (.app .app [.clos 2 [] 0, .clos 1 [] 0]) = (Expr.const natSuccName []).appN [zeroE] := by
    rw [denoteAt_app, List.map_cons, List.map_cons, List.map_nil,
      denoteAt_clos_eq_substAll, denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecLocFlatStore, nrTbl_den_2, nrTbl_den_1,
      Expr.substAll_nil, Expr.liftN, exprSyntax, exprMkNode, Expr.appN, succC, zeroE]
  have hmajor_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe letNatCtx
      (Places.denoteAt (leanBacking flatTableBacking true) (natRecLocFlatStore pg) 1 majorPlace)
      natE := by
    rw [hmajorDen]
    exact .app (.lam nr_nat_sort (.bvar .zeroC)) (.app nr_succ_fast nr_zero_fast)
  have hadm := natRecCfg_admitted pg (letNatCtx_fastTyped (pg := pg))
  obtain ⟨_, hred_maj, _⟩ :=
    whnfPlace_sound (leanFlatHeadService true) (natRecLocFlatStore pg) 1 16 hmajorValid hrun_loc
  rw [hwhnfDen] at hred_maj
  obtain ⟨hdeq_R, hfast_R⟩ :=
    rec_constant_motive_rigid_fastTyped_reentry hadm (natRec1Succ_coreAdmitted (pg := pg))
      hcam_succ hrig_R (ctorArgs := [zeroE]) rfl rfl hpre_fill hmajor_fast hred_maj
  exact ⟨hmValid, hmDen, hno0, hyes1, hindep, hdeq_R, hfast_R⟩

/-- Genuinely dependent motive `λ (n : Nat) => Fam n` (opaque `Fam`, no body
reduction, no fixed `R`). -/
def depFamMotive : Expr :=
  .lam natE (.app (.const `Fam []) (.bvar 0))

/-- Ambient depth-3 context mixing `.cdecl`s (`step`, `base`) and an `.ldecl`
(`let L : Type := Nat`) for Control 1C. -/
def depNatCtx : List LocalDecl :=
  [.cdecl (.forallE natE (.forallE (.app depFamMotive (.bvar 0)) (.app depFamMotive (succE (.bvar 1))))),
   .cdecl (.app depFamMotive zeroE),
   .ldecl (.sort (.succ .zero)) natE]

def natRecDepFlatStore (pg : ProjGuardPolicy) : LeanStore flatTableBacking true where
  cfg := natRecCfg pg depNatCtx
  store := natRecFlatTable
  localValNode
    | 2 => some 0
    | _ => none
  deltaNode _ _ := none
  recRhsNode _ := none
  localValNode_sound i := by
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero =>
          simp only [flatTableBacking, Option.map_some, nrTbl_den_0,
            natRecCfg, depNatCtx, Check.localVal?, Expr.lift, Expr.liftN, natE, ↓reduceIte]
        | succ j => rfl
  deltaNode_sound _ _ := rfl
  recRhsNode_sound _ _ h := by cases h

theorem depNatCtx_fastTyped {pg : ProjGuardPolicy} :
    CtxFastTyped true pg natRecEnv natRecEqs 0 .safe depNatCtx :=
  ⟨nr_nat_sort, trivial⟩

/-- **Positive Control 1C (Genuinely dependent return via saved-slot
`LambdaActualMotive` — `FastTyped` re-entry at `recRet(old)` with NO fixed `R`
and NO body reduction!):**
At ambient depth `d = 3` in the `.ldecl`-bearing context `depNatCtx`:
* `lamClos = .clos 20 [.clos 13 [] 3] 3` binds `#1` to opaque `Fam` via a saved
  closure slot while `#0` stays the genuinely dependent major binder;
* `motivePlace = .clos 7 [.clos 1 [] 3, .clos 4 [lamClos] 3] 3` is a 2-hop
  saved-slot closure chain (`#1 ↦ env[1]`, `#0 ↦ lamClos`) that reveals `.lam`
  solely through `openLayer` / `Place.head` (following ONLY saved closure slots,
  zero reduction on the motive!);
* The denoted body `Fam (.bvar 0)` satisfies `hasLooseBVar 0 = true` and
  provably fails `ConstantActualMotive` (`Fam` is opaque with no reduction rule
  and no fixed `R`);
* `runWhnf` reduces `majorPlace = .clos 6 [] 0` (`(λ x => x) (Nat.succ Nat.zero)`)
  to `Nat.succ Nat.zero` on `FlatExprTable` at depth `3`;
* `place_rec_lambda_motive_whnf_and_fire_fastTyped_reentry` fires `Nat.rec.{1}`
  and re-enters **`FastTyped` directly at the unreduced dependent return type
  `recRet(old) = (.lam Nat (Fam #0)) ((λ x => x) (Nat.succ Nat.zero))`**,
  keeping domain, levels (`[.succ .zero]`), safety (`.safe`), guard policy (`pg`),
  and context (`depNatCtx`) exact! -/
theorem control1C_dependent_lambda_motive_fastTyped_reentry (pg : ProjGuardPolicy) :
    let lamClos : Place Nat ExprHead := .clos 20 [.clos 13 [] 3] 3
    let motivePlace : Place Nat ExprHead := .clos 7 [.clos 1 [] 3, .clos 4 [lamClos] 3] 3
    let domPlace : Place Nat ExprHead := .clos 0 [.clos 13 [] 3] 3
    let bodyPlace : Place Nat ExprHead := Place.enterBinders 3 1 19 [.clos 13 [] 3] 3
    let preArgs : List Expr := [depFamMotive, .bvar 1, .bvar 0]
    let majorPlace : Place Nat ExprHead := .clos 6 [] 0
    let majorDen : Expr :=
      Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3 majorPlace
    let rhsInst : Expr := natRec1SuccRule.rhsBody.substAll ([zeroE] ++ preArgs.reverse) 0
    motivePlace.Valid exprSyntax 3 ∧
    motivePlace.head (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3 = some .lam ∧
    openLayer (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3 motivePlace =
      .op .lam [(0, domPlace), (1, bodyPlace)] ∧
    Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3 motivePlace =
      depFamMotive ∧
    (Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 4 bodyPlace).hasLooseBVar 0 = true ∧
    (∀ (mIdx : Nat) (dom body R_out : Expr) (uR : VLevel),
      ¬ ConstantActualMotive (natRec1Succ_coreAdmitted (pg := pg)) depNatCtx preArgs mIdx dom body R_out uR) ∧
    runWhnf (leanFlatHeadService true) (natRecDepFlatStore pg) 3 16 majorPlace =
      some (.app .app [.clos 2 [] 0, .clos 1 [] 0]) ∧
    TypedDefEq true pg natRecEnv natRecEqs 0 .safe depNatCtx
      (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app majorDen)
      rhsInst (.app depFamMotive majorDen) ∧
    FastTyped true pg natRecEnv natRecEqs 0 .safe depNatCtx
      rhsInst (.app depFamMotive majorDen) ∧
    TypedDefEq true pg natRecEnv natRecEqs 0 .safe depNatCtx
      (.app depFamMotive majorDen) (.app depFamMotive (succE zeroE)) (.sort (.succ .zero)) := by
  intro lamClos motivePlace domPlace bodyPlace preArgs majorPlace majorDen rhsInst
  have hmValid : motivePlace.Valid exprSyntax 3 :=
    ⟨by simp [motivePlace, lamClos], by simp [motivePlace, lamClos]⟩
  have hopen : openLayer (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3 motivePlace =
      .op .lam [(0, domPlace), (1, bodyPlace)] := by
    simp [openLayer, leanBacking, flatTableBacking, natRecDepFlatStore, natRecFlatTable,
      natRecTableEntries, mkFlatTable, FlatExprTable.inspect, motivePlace, lamClos,
      domPlace, bodyPlace, Place.enterBinders, freshRigids]
  have hhead : motivePlace.head (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3 =
      some .lam := by
    simp [Place.head, hopen]
  have hfamDen4 : Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 4
      (.clos 13 [] 3) = .const `Fam [] := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecDepFlatStore, nrTbl_den_13, Expr.substAll_nil,
      Expr.liftN]
  have hdomDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3
      domPlace = natE := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecDepFlatStore, nrTbl_den_0, Expr.substAll, natE]
  have hbodyDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 4
      bodyPlace = .app (.const `Fam []) (.bvar 0) := by
    dsimp only [bodyPlace, Place.enterBinders, freshRigids]
    rw [denoteAt_clos_eq_substAll]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      denoteAt_rigid, hfamDen4]
    simp [leanBacking, flatTableBacking, natRecDepFlatStore, nrTbl_den_19, Expr.substAll,
      exprSyntax]
  have hmDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3
      motivePlace = depFamMotive := by
    have hlam := denoteAt_eq_lam_of_openLayer hmValid hopen
    rw [hdomDen, hbodyDen] at hlam
    exact hlam
  have hdep_body :
      (Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 4 bodyPlace).hasLooseBVar 0 = true := by
    rw [hbodyDen]; rfl
  have hnot_const : ∀ (mIdx : Nat) (dom body R_out : Expr) (uR : VLevel),
      ¬ ConstantActualMotive (natRec1Succ_coreAdmitted (pg := pg)) depNatCtx preArgs mIdx dom body R_out uR := by
    intro mIdx dom body R_out uR hcam
    have hidx : mIdx = 3 := by
      have hr := hcam.recRet_eq
      simp [natRec1Succ_coreAdmitted, natRecRet] at hr
      exact hr.symm
    subst hidx
    have hm := hcam.motive_eq
    simp only [natRec1SuccRule, Nat.sub_self, preArgs, List.getElem_cons_zero, depFamMotive,
      Expr.lam.injEq] at hm
    obtain ⟨_, rfl⟩ := hm
    have hno := hcam.body_no_major
    simp [Expr.hasLooseBVar] at hno
  -- `FastFilling` for `preArgs = [depFamMotive, .bvar 1, .bvar 0]` in `depNatCtx`
  have hm_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe depNatCtx
      depFamMotive (natRecMotiveDom.instL [.succ .zero]) :=
    .lam nr_nat_sort (.app nr_fam_fast (.bvar .zeroC))
  have hz_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe depNatCtx
      (.bvar 1) (.app depFamMotive zeroE) := by
    simpa [depNatCtx, Expr.lift, Expr.liftN, depFamMotive, natE, zeroE] using
      FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
        (U := 0) (safety := .safe) (Γ := depNatCtx) (.succ .zeroC)
  have hs_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe depNatCtx
      (.bvar 0) (.forallE natE (.forallE (.app depFamMotive (.bvar 0)) (.app depFamMotive (succE (.bvar 1))))) := by
    simpa [depNatCtx, Expr.lift, Expr.liftN, depFamMotive, natE, succE, succC] using
      FastTyped.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
        (U := 0) (safety := .safe) (Γ := depNatCtx) .zeroC
  have hpre_fill : FastFilling true pg natRecEnv natRecEqs 0 .safe depNatCtx
      (telescopePrefix natRec1PreDoms natRec1PreDoms.length) preArgs.reverse := by
    refine .next (.next (.next .empty ?_) ?_) ?_
    · simpa [Expr.substAll, natRecMotiveDom, Expr.instL, VLevel.inst, natE] using hm_fast
    · simpa [Expr.substAll, natRecZeroDom, Expr.instL, zeroE, depFamMotive] using hz_fast
    · simpa [Expr.substAll, natRecSuccDom, Expr.instL, Expr.liftN, natE, succE, succC,
        depFamMotive] using hs_fast
  -- Run `runWhnf` at depth `3` on `majorPlace = .clos 6 [] 0`
  have hrun : runWhnf (leanFlatHeadService true) (natRecDepFlatStore pg) 3 16 majorPlace =
      some (.app .app [.clos 2 [] 0, .clos 1 [] 0]) := by
    simp [majorPlace, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, openLayer, Place.enterBinders,
      natRecDepFlatStore, natRecCfg, natRecFlatTable, natRecTableEntries, mkFlatTable,
      FlatExprTable.inspect, isArithHead, findArithOp, recPreArity?]
  have hmajorValid : majorPlace.Valid exprSyntax 3 :=
    ⟨by simp [majorPlace], by simp [majorPlace]⟩
  have hmajorDen : majorDen = .app (.lam natE (.bvar 0)) (succE zeroE) := by
    dsimp only [majorDen]
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecDepFlatStore, nrTbl_den_6,
      Expr.substAll_nil, Expr.liftN, natE, succE, succC, zeroE]
  have hwhnfDen : Places.denoteAt (leanBacking flatTableBacking true) (natRecDepFlatStore pg) 3
      (.app .app [.clos 2 [] 0, .clos 1 [] 0]) = (Expr.const natSuccName []).appN [zeroE] := by
    rw [denoteAt_app, List.map_cons, List.map_cons, List.map_nil,
      denoteAt_clos_eq_substAll, denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecDepFlatStore, nrTbl_den_2, nrTbl_den_1,
      Expr.substAll_nil, Expr.liftN, exprSyntax, exprMkNode, Expr.appN, succC, zeroE]
  have hmajor_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe depNatCtx majorDen natE := by
    rw [hmajorDen]
    exact .app (.lam nr_nat_sort (.bvar .zeroC)) (.app nr_succ_fast nr_zero_fast)
  have hadm := natRecCfg_admitted pg (depNatCtx_fastTyped (pg := pg))
  obtain ⟨_, hdeq, hfast_old, hret_eq, _, _⟩ :=
    place_rec_lambda_motive_whnf_and_fire_fastTyped_reentry flatTableBacking
      (natRecDepFlatStore pg) hadm (natRec1Succ_coreAdmitted (pg := pg))
      (d := 3) (fuel := 16) (preArgs := preArgs) (ctorArgs := [zeroE])
      3 (by decide) (by decide) rfl rfl hmValid hopen
      (by simpa [preArgs, natRec1SuccRule] using hmDen.symm)
      rfl rfl hpre_fill hmajorValid hmajor_fast hrun hwhnfDen
  have hret_simp : ∀ m : Expr,
      (natRec1Succ_coreAdmitted (pg := pg)).recRet.substAll (m :: preArgs.reverse) 0 =
        .app depFamMotive m := fun m => by
    simp [natRec1Succ_coreAdmitted, natRecRet, preArgs, Expr.substAll]
  rw [hret_simp] at hdeq hfast_old
  rw [hret_simp, hret_simp] at hret_eq
  have hctor_eq :
      (Expr.const natRec1SuccRule.ctorName natRec1SuccRule.ctorLevels).appN [zeroE] =
        succE zeroE := rfl
  rw [hctor_eq] at hret_eq
  exact ⟨hmValid, hhead, hopen, hmDen, hdep_body, hnot_const, hrun, hdeq, hfast_old, hret_eq⟩

/-! ### Control 2 (Positive & Negative) — Polymorphic `PProd.{u, v}` After Level Instantiation -/

def truePropInfo : ConstInfo :=
  .inductInfo `TrueProp 0 (.sort .zero) 0 0 0 [`TrueProp] [`TrueProp.intro] false false false

def truePropIntroInfo : ConstInfo :=
  .ctorInfo `TrueProp.intro 0 (.const `TrueProp []) `TrueProp 0 0 0 false

/-- Universe-polymorphic `PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max u v)`. -/
def pprodInductInfo : ConstInfo :=
  .inductInfo `PProd 2
    (Expr.forallTel [.sort (.param 0), .sort (.param 1)] (.sort (.max (.param 0) (.param 1))))
    2 0 0 [`PProd] [`PProd.mk] false false false

/-- `PProd.mk.{u, v} (α : Sort u) (β : Sort v) (fst : α) (snd : β) : PProd.{u, v} α β`. -/
def pprodCtorDoms : List Expr :=
  [.sort (.param 0), .sort (.param 1), .bvar 1, .bvar 1]

def pprodCtorRet : Expr :=
  .app (.app (.const `PProd [.param 0, .param 1]) (.bvar 3)) (.bvar 2)

def pprodMkInfo : ConstInfo :=
  .ctorInfo `PProd.mk 2 (Expr.forallTel pprodCtorDoms pprodCtorRet) `PProd 0 2 2 false

def pprodStructRec : Check.StructRec where
  indU := 2
  nP := 2
  nI := 0
  isRec := false
  ctorNm := `PProd.mk
  ctorU := 2
  nF := 2
  ΓT := [.sort (.param 0), .sort (.param 1)]
  lT := .max (.param 0) (.param 1)
  ΔC := pprodCtorDoms
  BC := pprodCtorRet

def pprodLookup (c : Name) : Option ConstInfo :=
  if nameEqB c natName then some natInductInfo
  else if nameEqB c natZeroName then some natZeroInfo
  else if nameEqB c natSuccName then some natSuccInfo
  else if nameEqB c `TrueProp then some truePropInfo
  else if nameEqB c `TrueProp.intro then some truePropIntroInfo
  else if nameEqB c `PProd then some pprodInductInfo
  else if nameEqB c `PProd.mk then some pprodMkInfo
  else none

def pprodEnv : Env := ⟨pprodLookup, false⟩

theorem pprod_structRec : Check.structRec? pprodEnv `PProd = some pprodStructRec := rfl

/-- Before level instantiation, `PProd`'s declared level `max u v` is NOT
`neverPropB .strictNeverZero`. -/
theorem pprod_uninstantiated_neverPropB_false :
    Check.neverPropB .strictNeverZero pprodStructRec.lT = false := rfl

/-- After instantiating `ls = [1, 0]` (`PProd Type Prop`), `Check.neverPropB` is
`true` under BOTH `.strictNeverZero` and `.semEqZero`! -/
theorem pprod_inst_1_0_neverPropB (pg : ProjGuardPolicy) :
    Check.neverPropB pg (pprodStructRec.lT.inst [.succ .zero, .zero]) = true :=
  neverPropB_max_of_left pg (neverPropB_succ pg .zero)

/-- After instantiating `ls = [0, 1]` (`PProd Prop Type`), `Check.neverPropB` is
`true` under BOTH `.strictNeverZero` and `.semEqZero`! -/
theorem pprod_inst_0_1_neverPropB (pg : ProjGuardPolicy) :
    Check.neverPropB pg (pprodStructRec.lT.inst [.zero, .succ .zero]) = true :=
  neverPropB_max_of_right pg (neverPropB_succ pg .zero)

/-- After instantiating `ls = [0, 0]` (`PProd Prop Prop`), `Check.neverPropB` is
`false` under BOTH `.strictNeverZero` and `.semEqZero`! -/
theorem pprod_inst_0_0_neverPropB (pg : ProjGuardPolicy) :
    Check.neverPropB pg (pprodStructRec.lT.inst [.zero, .zero]) = false :=
  neverPropB_max_zero_zero pg

/-- `PProd` satisfies `FieldTypeTransferable` unconditionally for every field
(parameters `α`, `β` are NOT earlier fields!). -/
theorem pprod_fieldTypeTransferable : ∀ i, FieldTypeTransferable pprodEnv pprodStructRec i :=
  fieldTypeTransferable_of_nonDependent_all pprodEnv pprodStructRec fun j hj k hk => by
    rcases j with _ | _ | j
    · omega
    · have hk0 : k = 0 := by omega
      subst hk0; rfl
    · simp [pprodStructRec, pprodCtorDoms] at hj; omega

theorem pprodLookup_cases {c : Name} {ci : ConstInfo}
    (h : pprodEnv.lookup c = some ci) :
    (c = natName ∧ ci = natInductInfo) ∨
    (c = natZeroName ∧ ci = natZeroInfo) ∨
    (c = natSuccName ∧ ci = natSuccInfo) ∨
    (c = `TrueProp ∧ ci = truePropInfo) ∨
    (c = `TrueProp.intro ∧ ci = truePropIntroInfo) ∨
    (c = `PProd ∧ ci = pprodInductInfo) ∨
    (c = `PProd.mk ∧ ci = pprodMkInfo) := by
  change pprodLookup c = some ci at h
  unfold pprodLookup at h
  split at h
  · rename_i hc; cases h; exact Or.inl ⟨nameEqB_iff.mp hc, rfl⟩
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nameEqB_iff.mp hc, rfl⟩)))))
  · cases h

theorem pprodEnv_closed : EnvClosed pprodEnv (fun _ => False) where
  type_closed := by
    intro c ci h
    rcases pprodLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.type, Expr.ClosedN, Expr.forallTel, natInductInfo, natZeroInfo, natSuccInfo,
        truePropInfo, truePropIntroInfo, pprodInductInfo, pprodMkInfo, pprodCtorDoms, pprodCtorRet, natE]
  value_closed := by
    intro c ci val h hdv
    rcases pprodLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.deltaValue?, natInductInfo, natZeroInfo, natSuccInfo,
        truePropInfo, truePropIntroInfo, pprodInductInfo, pprodMkInfo] at hdv
  eqn_closed := fun h => h.elim

def pprodCfg (pg : ProjGuardPolicy) : LeanFastCfg true where
  pg := pg
  E := pprodEnv
  U := 0
  safety := .safe
  Γ := []
  useDelta := false
  arithL := []
  recRules := []

theorem pprodCfg_admitted (pg : ProjGuardPolicy) :
    CfgAdmitted true pg (pprodCfg pg) (fun _ => False) where
  pg_eq := rfl
  closed := pprodEnv_closed
  ctx_typed := trivial
  delta_admitted := by
    intro c ci val _ hlk _ hdv
    rcases pprodLookup_cases hlk with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.deltaValue?, natInductInfo, natZeroInfo, natSuccInfo,
        truePropInfo, truePropIntroInfo, pprodInductInfo, pprodMkInfo] at hdv
  struct_ctor_ret := by
    intro tn r hr
    obtain ⟨_, _, _, _, _, htn, _, _, _⟩ := Check.structRec?_sound hr
    rcases pprodLookup_cases htn with
      ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · simp [natInductInfo] at heq
    · simp [natZeroInfo] at heq
    · simp [natSuccInfo] at heq
    · have hsr : Check.structRec? pprodEnv `TrueProp = some
          ⟨0, 0, 0, false, `TrueProp.intro, 0, 0, [], .zero, [], .const `TrueProp []⟩ := rfl
      change Check.structRec? pprodEnv `TrueProp = some r at hr
      rw [hsr] at hr; cases Option.some.inj hr
      intro ls args hls hargs
      cases ls <;> simp at hls
      cases args <;> simp at hargs
      exact ⟨[], rfl, rfl⟩
    · simp [truePropIntroInfo] at heq
    · change Check.structRec? pprodEnv `PProd = some r at hr
      rw [pprod_structRec] at hr; cases Option.some.inj hr
      intro ls args hls hargs
      rcases ls with _ | ⟨l₀, _ | ⟨l₁, _ | _⟩⟩ <;> simp [pprodStructRec] at hls
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩ <;> simp [pprodStructRec] at hargs
      exact ⟨[], rfl, by simp [pprodStructRec, pprodCtorRet, Expr.instL, VLevel.inst,
        Expr.substAll, Expr.appN]⟩
    · simp [pprodMkInfo] at heq
  arith_admitted := fun _ h => (List.not_mem_nil h).elim
  rec_admitted := fun _ h => (List.not_mem_nil h).elim

def pprodTableEntries : Array (NodeForm ExprHead Nat) := #[
  .op (.const natName []) [],                              -- 0: Nat
  .op (.const `TrueProp []) [],                            -- 1: TrueProp
  .op (.lit (.natVal 7)) [],                               -- 2: 7
  .op (.const `TrueProp.intro []) [],                      -- 3: TrueProp.intro
  .op (.const `PProd.mk [.succ .zero, .zero]) [],          -- 4: PProd.mk.{1, 0}
  .op .app [(0, 4), (0, 0)],                               -- 5
  .op .app [(0, 5), (0, 1)],                               -- 6
  .op .app [(0, 6), (0, 2)],                               -- 7
  .op .app [(0, 7), (0, 3)],                               -- 8: PProd.mk.{1, 0} Nat TrueProp 7 intro
  .op (.proj `PProd 0) [(0, 8)],                           -- 9: .0 (accepted!)
  .op (.proj `PProd 1) [(0, 8)],                           -- 10: .1 (accepted!)
  .op (.const `PProd.mk [.zero, .zero]) [],                -- 11: PProd.mk.{0, 0}
  .op .app [(0, 11), (0, 1)],                              -- 12
  .op .app [(0, 12), (0, 1)],                              -- 13
  .op .app [(0, 13), (0, 3)],                              -- 14
  .op .app [(0, 14), (0, 3)],                              -- 15: PProd.mk.{0, 0} TP TP intro intro
  .op (.proj `PProd 0) [(0, 15)]                           -- 16: .0 (refused!)
]

def pprodFlatTable : FlatExprTable :=
  mkFlatTable pprodTableEntries (by decide)

theorem ppTbl_den_0 : pprodFlatTable.denote 0 = natE := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; rfl
theorem ppTbl_den_1 : pprodFlatTable.denote 1 = .const `TrueProp [] := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; rfl
theorem ppTbl_den_2 : pprodFlatTable.denote 2 = .lit (.natVal 7) := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; rfl
theorem ppTbl_den_3 : pprodFlatTable.denote 3 = .const `TrueProp.intro [] := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; rfl
theorem ppTbl_den_4 : pprodFlatTable.denote 4 = .const `PProd.mk [.succ .zero, .zero] := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; rfl
theorem ppTbl_den_5 :
    pprodFlatTable.denote 5 = .app (.const `PProd.mk [.succ .zero, .zero]) natE := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; simp [ppTbl_den_4, ppTbl_den_0, exprMkNode]
theorem ppTbl_den_6 : pprodFlatTable.denote 6 =
    .app (.app (.const `PProd.mk [.succ .zero, .zero]) natE) (.const `TrueProp []) := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; simp [ppTbl_den_5, ppTbl_den_1, exprMkNode]
theorem ppTbl_den_7 : pprodFlatTable.denote 7 =
    .app (.app (.app (.const `PProd.mk [.succ .zero, .zero]) natE) (.const `TrueProp []))
      (.lit (.natVal 7)) := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; simp [ppTbl_den_6, ppTbl_den_2, exprMkNode]
theorem ppTbl_den_8 : pprodFlatTable.denote 8 =
    (Expr.const `PProd.mk [.succ .zero, .zero]).appN
      [natE, .const `TrueProp [], .lit (.natVal 7), .const `TrueProp.intro []] := by
  rw [pprodFlatTable.denote_op (by decide) rfl]
  simp [ppTbl_den_7, ppTbl_den_3, exprMkNode, Expr.appN]
theorem ppTbl_den_9 : pprodFlatTable.denote 9 =
    .proj `PProd 0 ((Expr.const `PProd.mk [.succ .zero, .zero]).appN
      [natE, .const `TrueProp [], .lit (.natVal 7), .const `TrueProp.intro []]) := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; simp [ppTbl_den_8, exprMkNode]
theorem ppTbl_den_10 : pprodFlatTable.denote 10 =
    .proj `PProd 1 ((Expr.const `PProd.mk [.succ .zero, .zero]).appN
      [natE, .const `TrueProp [], .lit (.natVal 7), .const `TrueProp.intro []]) := by
  rw [pprodFlatTable.denote_op (by decide) rfl]; simp [ppTbl_den_8, exprMkNode]

def pprodFlatStore (pg : ProjGuardPolicy) : LeanStore flatTableBacking true where
  cfg := pprodCfg pg
  store := pprodFlatTable
  localValNode _ := none
  deltaNode _ _ := none
  recRhsNode _ := none
  localValNode_sound i := by cases i <;> rfl
  deltaNode_sound _ _ := rfl
  recRhsNode_sound _ _ h := by cases h

private theorem pp_nat_sort {pg : ProjGuardPolicy} :
    FastTyped true pg pprodEnv (fun _ => False) 0 .safe [] natE (.sort (.succ .zero)) := by
  simpa [natE, natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
    FastTyped.const (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False) (U := 0)
      (safety := .safe) (Γ := []) (c := natName) (ci := natInductInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [natInductInfo, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem pp_zero_fast {pg : ProjGuardPolicy} :
    FastTyped true pg pprodEnv (fun _ => False) 0 .safe [] zeroE natE := by
  simpa [zeroE, natZeroInfo, natE, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False) (U := 0)
      (safety := .safe) (Γ := []) (c := natZeroName) (ci := natZeroInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [natZeroInfo, ConstInfo.type, natE, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem pp_succ_fast {pg : ProjGuardPolicy} :
    FastTyped true pg pprodEnv (fun _ => False) 0 .safe [] succC (.forallE natE natE) := by
  simpa [succC, natSuccInfo, natE, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False) (U := 0)
      (safety := .safe) (Γ := []) (c := natSuccName) (ci := natSuccInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [natSuccInfo, ConstInfo.type, natE, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem pp_natLit_fast {pg : ProjGuardPolicy} (n : Nat) :
    FastTyped true pg pprodEnv (fun _ => False) 0 .safe [] (.lit (.natVal n)) natE := by
  have hc := NatLitArith.lit_ctor (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False)
    (U := 0) (safety := .safe) (Γ := []) rfl rfl
    (pp_zero_fast.toTyped pprodEnv_closed) (pp_succ_fast.toTyped pprodEnv_closed) n
  exact .natLit rfl rfl (.trans (.symm hc) hc)

private theorem pp_trueProp_sort {pg : ProjGuardPolicy} :
    FastTyped true pg pprodEnv (fun _ => False) 0 .safe [] (.const `TrueProp []) (.sort .zero) := by
  simpa [truePropInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
    FastTyped.const (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False) (U := 0)
      (safety := .safe) (Γ := []) (c := `TrueProp) (ci := truePropInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [truePropInfo, ConstInfo.type, Expr.LevelWF, VLevel.WF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem pp_truePropIntro_fast {pg : ProjGuardPolicy} :
    FastTyped true pg pprodEnv (fun _ => False) 0 .safe []
      (.const `TrueProp.intro []) (.const `TrueProp []) := by
  simpa [truePropIntroInfo, ConstInfo.type, Expr.instL] using
    FastTyped.const (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False) (U := 0)
      (safety := .safe) (Γ := []) (c := `TrueProp.intro) (ci := truePropIntroInfo) (ls := [])
      rfl (safe_constAllowed rfl rfl)
      (by simp [truePropIntroInfo, ConstInfo.type, Expr.LevelWF])
      (fun _ h => (List.not_mem_nil h).elim) rfl

private theorem pprod_1_0_formed {pg : ProjGuardPolicy} :
    FormedTelescope true pg pprodEnv (fun _ => False) 0 .safe []
      (pprodStructRec.ΔC.map (·.instL [.succ .zero, .zero]))
      [.succ (.succ .zero), .succ .zero, .succ .zero, .zero] where
  length_eq := rfl
  binder_formed := by
    intro k hk
    rcases k with _ | _ | _ | _ | k
    · exact .sortDF trivial trivial rfl
    · exact .sortDF trivial trivial rfl
    · simpa [telescopePrefixCtx, telescopePrefix, pprodStructRec, pprodCtorDoms,
        Expr.instL, VLevel.inst, Expr.lift, Expr.liftN] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False)
          (U := 0) (safety := .safe)
          (Γ := [.cdecl (.sort .zero), .cdecl (.sort (.succ .zero))]) (.succ .zeroC)
    · simpa [telescopePrefixCtx, telescopePrefix, pprodStructRec, pprodCtorDoms,
        Expr.instL, VLevel.inst, Expr.lift, Expr.liftN] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := pprodEnv) (eqs := fun _ => False)
          (U := 0) (safety := .safe)
          (Γ := [.cdecl (.bvar 1), .cdecl (.sort .zero), .cdecl (.sort (.succ .zero))])
          (.succ .zeroC)
    · simp [pprodStructRec, pprodCtorDoms] at hk; omega

/-- **Positive Control 2 (`PProd.{1, 0}` on `FlatExprTable`):**
Instantiated at `ls = [1, 0]` (`max 1 0`), `runWhnf` extracts BOTH `.0` (`7`)
and `.1` (`TrueProp.intro`) with zero materialization, and
`place_projBeta_after_instL_typed_sound` proves `TypedDefEq` + `FastTyped`
soundness under BOTH `.strictNeverZero` and `.semEqZero`! -/
theorem control2_pprod_1_0_positive (pg : ProjGuardPolicy) :
    let ls : List VLevel := [.succ .zero, .zero]
    let obj := (Expr.const `PProd.mk ls).appN [natE, .const `TrueProp [], .lit (.natVal 7), .const `TrueProp.intro []]
    runWhnf (leanFlatHeadService true) (pprodFlatStore pg) 0 16 (.clos 9 [] 0) = some (.clos 2 [] 0) ∧
    runWhnf (leanFlatHeadService true) (pprodFlatStore pg) 0 16 (.clos 10 [] 0) = some (.clos 3 [] 0) ∧
    TypedDefEq true pg pprodEnv (fun _ => False) 0 .safe [] (.proj `PProd 0 obj) (.lit (.natVal 7)) natE ∧
    TypedDefEq true pg pprodEnv (fun _ => False) 0 .safe [] (.proj `PProd 1 obj) (.const `TrueProp.intro []) (.const `TrueProp []) := by
  intro ls obj
  have hrun0 : runWhnf (leanFlatHeadService true) (pprodFlatStore pg) 0 16 (.clos 9 [] 0) =
      some (.clos 2 [] 0) := by
    simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, leanFireStrict,
      peelExactArgsPlace, openLayer, Place.enterBinders, freshRigids,
      pprodFlatStore, pprodCfg, pprodFlatTable, pprodTableEntries, mkFlatTable,
      FlatExprTable.inspect, pprod_structRec, pprodStructRec, isArithHead,
      findArithOp, recPreArity?, nameEqB, VLevel.WF, VLevel.inst,
      neverPropB_max_of_left, neverPropB_succ]
  have hrun1 : runWhnf (leanFlatHeadService true) (pprodFlatStore pg) 0 16 (.clos 10 [] 0) =
      some (.clos 3 [] 0) := by
    simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, leanFireStrict,
      peelExactArgsPlace, openLayer, Place.enterBinders, freshRigids,
      pprodFlatStore, pprodCfg, pprodFlatTable, pprodTableEntries, mkFlatTable,
      FlatExprTable.inspect, pprod_structRec, pprodStructRec, isArithHead,
      findArithOp, recPreArity?, nameEqB, VLevel.WF, VLevel.inst,
      neverPropB_max_of_left, neverPropB_succ]
  have hsort : TypedHasType true pg pprodEnv (fun _ => False) 0 .safe []
      ((Expr.const `PProd ls).appN ([natE, .const `TrueProp []] ++ []))
      (.sort (pprodStructRec.lT.inst ls)) := by
    have hc : TypedHasType true pg pprodEnv (fun _ => False) 0 .safe []
        (.const `PProd ls) (pprodInductInfo.type.instL ls) :=
      .constDF (c := `PProd) (ci := pprodInductInfo) rfl (safe_constAllowed rfl rfl)
        (by simp [pprodInductInfo, ConstInfo.type, ConstInfo.uvars, Expr.forallTel,
              Expr.LevelWF, VLevel.WF])
        (by intro l hl; simp [ls] at hl; rcases hl with rfl | rfl <;> exact trivial)
        (by intro l hl; simp [ls] at hl; rcases hl with rfl | rfl <;> exact trivial)
        rfl (forall₂_equiv_refl _)
    have h1 := TypedDefEq.appDF hc (pp_nat_sort.toTyped pprodEnv_closed)
    have h2 := TypedDefEq.appDF h1 (pp_trueProp_sort.toTyped pprodEnv_closed)
    simpa [pprodInductInfo, ConstInfo.type, Expr.forallTel, Expr.instL, VLevel.inst,
      Expr.inst, pprodStructRec, ls] using h2
  have hobj_fast : FastTyped true pg pprodEnv (fun _ => False) 0 .safe [] obj
      ((Expr.const `PProd ls).appN ([natE, .const `TrueProp []] ++ [])) := by
    have hc : FastTyped true pg pprodEnv (fun _ => False) 0 .safe []
        (.const `PProd.mk ls) (pprodMkInfo.type.instL ls) :=
      .const (c := `PProd.mk) (ci := pprodMkInfo) rfl (safe_constAllowed rfl rfl)
        (by simp [pprodMkInfo, ConstInfo.type, ConstInfo.uvars, Expr.forallTel,
              pprodCtorDoms, pprodCtorRet, Expr.LevelWF, VLevel.WF])
        (by intro l hl; simp [ls] at hl; rcases hl with rfl | rfl <;> exact trivial) rfl
    have h1 := FastTyped.app hc pp_nat_sort
    have h2 := FastTyped.app h1 pp_trueProp_sort
    have h3 := FastTyped.app h2 (by simpa [pprodMkInfo, ConstInfo.type, Expr.forallTel,
      pprodCtorDoms, Expr.instL, Expr.inst, Expr.instVar, Expr.liftN, natE] using pp_natLit_fast 7)
    have h4 := FastTyped.app h3 (by simpa [pprodMkInfo, ConstInfo.type, Expr.forallTel,
      pprodCtorDoms, Expr.instL, Expr.inst, Expr.instVar, Expr.liftN] using pp_truePropIntro_fast)
    simpa [pprodMkInfo, ConstInfo.type, Expr.forallTel, pprodCtorDoms, pprodCtorRet,
      Expr.instL, VLevel.inst, Expr.inst, Expr.instVar, Expr.liftN, Expr.appN, natE, obj, ls] using h4
  have hfill : GeneralFilling true pg pprodEnv (fun _ => False) 0 .safe []
      (telescopePrefix (pprodStructRec.ΔC.map (·.instL ls)) pprodStructRec.nP)
      [natE, .const `TrueProp []].reverse := by
    refine .next (.next .empty ?_) ?_
    · simpa [Expr.substAll, Expr.instL, VLevel.inst, ls] using pp_nat_sort.toTyped pprodEnv_closed
    · simpa [Expr.substAll, Expr.instL, VLevel.inst, ls] using pp_trueProp_sort.toTyped pprodEnv_closed
  have hctorScope : pprodStructRec.ctorTy.LevelWF pprodStructRec.ctorU := by
    simp [Check.StructRec.ctorTy, pprodStructRec, pprodCtorDoms, pprodCtorRet,
      Expr.forallTel, Expr.LevelWF, VLevel.WF]
  have hlsScope : ∀ l ∈ ls, l.WF 0 := by
    intro l hl; simp [ls] at hl; rcases hl with rfl | rfl <;> exact trivial
  have h0Valid : (Place.clos 9 [] 0 : Place Nat ExprHead).Valid exprSyntax 0 :=
    ⟨by simp, by simp⟩
  have h1Valid : (Place.clos 10 [] 0 : Place Nat ExprHead).Valid exprSyntax 0 :=
    ⟨by simp, by simp⟩
  have hden9 : Places.denoteAt (leanBacking flatTableBacking true) (pprodFlatStore pg) 0
      (.clos 9 [] 0) = .proj `PProd 0 obj := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, pprodFlatStore, ppTbl_den_9, Expr.substAll_nil,
      Expr.liftN_zero, obj, ls]
  have hden10 : Places.denoteAt (leanBacking flatTableBacking true) (pprodFlatStore pg) 0
      (.clos 10 [] 0) = .proj `PProd 1 obj := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, pprodFlatStore, ppTbl_den_10, Expr.substAll_nil,
      Expr.liftN_zero, obj, ls]
  have hden2 : Places.denoteAt (leanBacking flatTableBacking true) (pprodFlatStore pg) 0
      (.clos 2 [] 0) = .lit (.natVal 7) := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, pprodFlatStore, ppTbl_den_2, Expr.substAll_nil,
      Expr.liftN_zero]
  have hden3 : Places.denoteAt (leanBacking flatTableBacking true) (pprodFlatStore pg) 0
      (.clos 3 [] 0) = .const `TrueProp.intro [] := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, pprodFlatStore, ppTbl_den_3, Expr.substAll_nil,
      Expr.liftN_zero]
  obtain ⟨_, hdeq0, _, _⟩ := place_projBeta_after_instL_typed_sound flatTableBacking
    (pprodFlatStore pg) (pprodCfg_admitted pg) (r := pprodStructRec) (ls := ls)
    (params := [natE, .const `TrueProp []]) (indices := []) (target := obj) (i := 0)
    pprod_structRec (by decide) rfl rfl rfl rfl hlsScope hctorScope
    (pprod_inst_1_0_neverPropB pg) pprod_1_0_formed (pprod_fieldTypeTransferable 0)
    hsort hobj_fast hfill h0Valid hden9 hrun0
  obtain ⟨_, hdeq1, _, _⟩ := place_projBeta_after_instL_typed_sound flatTableBacking
    (pprodFlatStore pg) (pprodCfg_admitted pg) (r := pprodStructRec) (ls := ls)
    (params := [natE, .const `TrueProp []]) (indices := []) (target := obj) (i := 1)
    pprod_structRec (by decide) rfl rfl rfl rfl hlsScope hctorScope
    (pprod_inst_1_0_neverPropB pg) pprod_1_0_formed (pprod_fieldTypeTransferable 1)
    hsort hobj_fast hfill h1Valid hden10 hrun1
  have hpf0 : projFieldType pprodStructRec ls [natE, .const `TrueProp []] `PProd obj 0 = natE := by
    simp [projFieldType, projEnv, pprodStructRec, pprodCtorDoms, Expr.instL, Expr.substAll]
  have hpf1 : projFieldType pprodStructRec ls [natE, .const `TrueProp []] `PProd obj 1 =
      .const `TrueProp [] := by
    simp [projFieldType, projEnv, pprodStructRec, pprodCtorDoms, Expr.instL, Expr.substAll]
  rw [hden2, hpf0] at hdeq0
  rw [hden3, hpf1] at hdeq1
  exact ⟨hrun0, hrun1, hdeq0, hdeq1⟩

/-- **Negative Control 2 (`PProd.{0, 0}` on the exact same declaration):**
At `ls = [0, 0]` (`PProd Prop Prop`, `max 0 0`), `Check.neverPropB` returns
`false` under BOTH `.strictNeverZero` and `.semEqZero`, `projBetaFast` returns
`none`, and `runWhnf` on `FlatExprTable` leaves `.proj `PProd 0 _` neutral! -/
theorem control2_pprod_0_0_refused (pg : ProjGuardPolicy) :
    let ls : List VLevel := [.zero, .zero]
    let obj := (Expr.const `PProd.mk ls).appN
      [.const `TrueProp [], .const `TrueProp [], .const `TrueProp.intro [], .const `TrueProp.intro []]
    Check.neverPropB pg (pprodStructRec.lT.inst ls) = false ∧
    projBetaFast (pprodCfg pg) pprodStructRec 0 obj = none ∧
    runWhnf (leanFlatHeadService true) (pprodFlatStore pg) 0 16 (.clos 16 [] 0) =
      some (.app (.proj `PProd 0)
        [.app .app [.app .app [.app .app [.app .app [.clos 11 [] 0, .clos 1 [] 0], .clos 1 [] 0],
          .clos 3 [] 0], .clos 3 [] 0]]) := by
  refine ⟨pprod_inst_0_0_neverPropB pg,
    projBetaFast_refused_of_neverPropB_false (pprodCfg pg) (pprod_inst_0_0_neverPropB pg), ?_⟩
  simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
    leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
    leanHeadRoleOf, leanFireHead, leanDemand, leanFireStrict,
    peelExactArgsPlace, openLayer, Place.enterBinders, freshRigids,
    pprodFlatStore, pprodCfg, pprodFlatTable, pprodTableEntries, mkFlatTable,
    FlatExprTable.inspect, pprod_structRec, pprodStructRec, isArithHead,
    findArithOp, recPreArity?, nameEqB, VLevel.WF, VLevel.inst,
    neverPropB_max_zero_zero, rebuildStrictPlace, leanIsCurried]

/-! ### Positive Control 3 — Genuinely Dependent Earlier-Field-Type Preservation (`DepBox`) -/

/-- 2-field dependent structure `DepBox : Type 1` with `DepBox.mk (A : Type) (x : A) : DepBox`.
Field 1's declared domain is `.bvar 0`, genuinely depending on earlier field 0 (`A`)! -/
def depBoxInductInfo : ConstInfo :=
  .inductInfo `DepBox 0 (.sort (.succ (.succ .zero))) 0 0 0 [`DepBox] [`DepBox.mk] false false false

def depBoxCtorDoms : List Expr :=
  [.sort (.succ .zero), .bvar 0]

def depBoxMkInfo : ConstInfo :=
  .ctorInfo `DepBox.mk 0 (Expr.forallTel depBoxCtorDoms (.const `DepBox [])) `DepBox 0 0 2 false

def depBoxStructRec : Check.StructRec where
  indU := 0
  nP := 0
  nI := 0
  isRec := false
  ctorNm := `DepBox.mk
  ctorU := 0
  nF := 2
  ΓT := []
  lT := .succ (.succ .zero)
  ΔC := depBoxCtorDoms
  BC := .const `DepBox []

def depBoxLookup (c : Name) : Option ConstInfo :=
  if nameEqB c natName then some natInductInfo
  else if nameEqB c natZeroName then some natZeroInfo
  else if nameEqB c natSuccName then some natSuccInfo
  else if nameEqB c `DepBox then some depBoxInductInfo
  else if nameEqB c `DepBox.mk then some depBoxMkInfo
  else none

def depBoxEnv : Env := ⟨depBoxLookup, false⟩

theorem depBox_structRec : Check.structRec? depBoxEnv `DepBox = some depBoxStructRec := rfl

theorem depBoxLookup_cases {c : Name} {ci : ConstInfo}
    (h : depBoxEnv.lookup c = some ci) :
    (c = natName ∧ ci = natInductInfo) ∨
    (c = natZeroName ∧ ci = natZeroInfo) ∨
    (c = natSuccName ∧ ci = natSuccInfo) ∨
    (c = `DepBox ∧ ci = depBoxInductInfo) ∨
    (c = `DepBox.mk ∧ ci = depBoxMkInfo) := by
  change depBoxLookup c = some ci at h
  unfold depBoxLookup at h
  split at h
  · rename_i hc; cases h; exact Or.inl ⟨nameEqB_iff.mp hc, rfl⟩
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨nameEqB_iff.mp hc, rfl⟩)))
  split at h
  · rename_i hc; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨nameEqB_iff.mp hc, rfl⟩)))
  · cases h

theorem depBoxEnv_closed : EnvClosed depBoxEnv (fun _ => False) where
  type_closed := by
    intro c ci h
    rcases depBoxLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.type, Expr.ClosedN, Expr.forallTel, natInductInfo, natZeroInfo, natSuccInfo,
        depBoxInductInfo, depBoxMkInfo, depBoxCtorDoms, natE]
  value_closed := by
    intro c ci val h hdv
    rcases depBoxLookup_cases h with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.deltaValue?, natInductInfo, natZeroInfo, natSuccInfo,
        depBoxInductInfo, depBoxMkInfo] at hdv
  eqn_closed := fun h => h.elim

/-- Field 0 of `DepBox` satisfies `FieldTypeTransferable`, while field 1's type
`.bvar 0` genuinely depends on earlier field 0 and provably FAILS `FieldTypeTransferable`! -/
theorem depBox_field0_transferable : FieldTypeTransferable depBoxEnv depBoxStructRec 0 :=
  fieldTypeTransferable_of_nonDependent depBoxEnv depBoxStructRec 0 fun j hj _ k hk => by omega

theorem depBox_field1_not_transferable : ¬ FieldTypeTransferable depBoxEnv depBoxStructRec 1 := by
  intro h
  rcases h 1 (Nat.le_refl 1) (by decide) with hno | hrig
  · have := hno 0 (Nat.zero_lt_one)
    simp [depBoxStructRec, depBoxCtorDoms, Expr.hasLooseBVar] at this
  · exact hrig.2.1 0 rfl

def depBoxCfg (pg : ProjGuardPolicy) : LeanFastCfg true where
  pg := pg
  E := depBoxEnv
  U := 0
  safety := .safe
  Γ := []
  useDelta := false
  arithL := []
  recRules := []

theorem depBoxCfg_admitted (pg : ProjGuardPolicy) :
    CfgAdmitted true pg (depBoxCfg pg) (fun _ => False) where
  pg_eq := rfl
  closed := depBoxEnv_closed
  ctx_typed := trivial
  delta_admitted := by
    intro c ci val _ hlk _ hdv
    rcases depBoxLookup_cases hlk with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [ConstInfo.deltaValue?, natInductInfo, natZeroInfo, natSuccInfo,
        depBoxInductInfo, depBoxMkInfo] at hdv
  struct_ctor_ret := by
    intro tn r hr
    obtain ⟨_, _, _, _, _, htn, _, _, _⟩ := Check.structRec?_sound hr
    rcases depBoxLookup_cases htn with
      ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · simp [natInductInfo] at heq
    · simp [natZeroInfo] at heq
    · simp [natSuccInfo] at heq
    · change Check.structRec? depBoxEnv `DepBox = some r at hr
      rw [depBox_structRec] at hr; cases Option.some.inj hr
      intro ls args hls hargs
      cases ls <;> simp [depBoxStructRec] at hls
      exact ⟨[], rfl, by simp [depBoxStructRec, Expr.instL, Expr.substAll]⟩
    · simp [depBoxMkInfo] at heq
  arith_admitted := fun _ h => (List.not_mem_nil h).elim
  rec_admitted := fun _ h => (List.not_mem_nil h).elim

theorem depBox_formed {pg : ProjGuardPolicy} :
    FormedTelescope true pg depBoxEnv (fun _ => False) 0 .safe []
      depBoxStructRec.ΔC [.succ (.succ .zero), .succ .zero] where
  length_eq := rfl
  binder_formed := by
    intro k hk
    rcases k with _ | _ | k
    · exact .sortDF trivial trivial rfl
    · simpa [telescopePrefixCtx, telescopePrefix, depBoxStructRec, depBoxCtorDoms,
        Expr.lift, Expr.liftN] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := depBoxEnv) (eqs := fun _ => False)
          (U := 0) (safety := .safe) (Γ := [.cdecl (.sort (.succ .zero))]) .zeroC
    · simp [depBoxStructRec, depBoxCtorDoms] at hk; omega

def depBoxTableEntries : Array (NodeForm ExprHead Nat) := #[
  .bvar 0,                             -- 0: bvar 0 (field 1's dependent domain!)
  .op (.const natName []) [],          -- 1: Nat
  .op (.lit (.natVal 7)) [],           -- 2: 7
  .op (.const `DepBox.mk []) [],       -- 3: DepBox.mk
  .op .app [(0, 3), (0, 1)],           -- 4: DepBox.mk Nat
  .op .app [(0, 4), (0, 2)],           -- 5: DepBox.mk Nat 7
  .op (.proj `DepBox 0) [(0, 5)]       -- 6: (DepBox.mk Nat 7).0
]

def depBoxFlatTable : FlatExprTable :=
  mkFlatTable depBoxTableEntries (by decide)

theorem dbTbl_den_0 : depBoxFlatTable.denote 0 = .bvar 0 :=
  flatDenote_bvar (by decide) rfl
theorem dbTbl_den_1 : depBoxFlatTable.denote 1 = natE := by
  rw [depBoxFlatTable.denote_op (by decide) rfl]; rfl
theorem dbTbl_den_2 : depBoxFlatTable.denote 2 = .lit (.natVal 7) := by
  rw [depBoxFlatTable.denote_op (by decide) rfl]; rfl
theorem dbTbl_den_3 : depBoxFlatTable.denote 3 = .const `DepBox.mk [] := by
  rw [depBoxFlatTable.denote_op (by decide) rfl]; rfl
theorem dbTbl_den_4 : depBoxFlatTable.denote 4 = .app (.const `DepBox.mk []) natE := by
  rw [depBoxFlatTable.denote_op (by decide) rfl]; simp [dbTbl_den_3, dbTbl_den_1, exprMkNode]
theorem dbTbl_den_5 :
    depBoxFlatTable.denote 5 = (Expr.const `DepBox.mk []).appN [natE, .lit (.natVal 7)] := by
  rw [depBoxFlatTable.denote_op (by decide) rfl]
  simp [dbTbl_den_4, dbTbl_den_2, exprMkNode, Expr.appN]
theorem dbTbl_den_6 :
    depBoxFlatTable.denote 6 = .proj `DepBox 0 ((Expr.const `DepBox.mk []).appN [natE, .lit (.natVal 7)]) := by
  rw [depBoxFlatTable.denote_op (by decide) rfl]; simp [dbTbl_den_5, exprMkNode]

/-- **Positive Control 3 (Dependent earlier-field-type preservation on `FlatExprTable`):**
For `s = DepBox.mk Nat 7` (where field 1's type `.bvar 0` genuinely mentions
earlier field 0 and provably fails `FieldTypeTransferable`), holds for **BOTH**
`.strictNeverZero` and `.semEqZero`:
1. `projBeta_after_instL_typed_sound` discharges field 0 (`s.0 ≡ Nat : Type`);
2. `dependent_ctor_earlier_fields_preserved_inst` +
   `place_dependent_ctor_earlier_fields_lift_inst` (at distinct closure origins
   `origP = 0, origC = 1` on `depBoxFlatTable`!) prove `projFieldType ... s 1 (= s.0) ≡ Nat : Type`
   AND BOTH `Check.Lift` directions (`s.0 ⟶ Nat` and `Nat ⟶ s.0`)! -/
theorem control3_depBox_earlier_field_preserved (pg : ProjGuardPolicy) :
    let s := (Expr.const `DepBox.mk []).appN [natE, .lit (.natVal 7)]
    TypedDefEq true pg depBoxEnv (fun _ => False) 0 .safe []
      (projFieldType depBoxStructRec [] [] `DepBox s 1) natE (.sort (.succ .zero)) ∧
    Check.Lift true pg depBoxEnv (fun _ => False) 0 .safe []
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 6 [] 0] 0))
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 1 [] 1] 1)) ∧
    Check.Lift true pg depBoxEnv (fun _ => False) 0 .safe []
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 1 [] 1] 1))
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 6 [] 0] 0)) := by
  intro s
  have hnat_sort : FastTyped true pg depBoxEnv (fun _ => False) 0 .safe [] natE (.sort (.succ .zero)) := by
    simpa [natE, natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
      FastTyped.const (ext := true) (pg := pg) (E := depBoxEnv) (eqs := fun _ => False) (U := 0)
        (safety := .safe) (Γ := []) (c := natName) (ci := natInductInfo) (ls := [])
        rfl (safe_constAllowed rfl rfl)
        (by simp [natInductInfo, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have hzero : FastTyped true pg depBoxEnv (fun _ => False) 0 .safe [] zeroE natE := by
    simpa [zeroE, natZeroInfo, natE, ConstInfo.type, Expr.instL] using
      FastTyped.const (ext := true) (pg := pg) (E := depBoxEnv) (eqs := fun _ => False) (U := 0)
        (safety := .safe) (Γ := []) (c := natZeroName) (ci := natZeroInfo) (ls := [])
        rfl (safe_constAllowed rfl rfl)
        (by simp [natZeroInfo, ConstInfo.type, natE, Expr.LevelWF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have hsucc : FastTyped true pg depBoxEnv (fun _ => False) 0 .safe [] succC (.forallE natE natE) := by
    simpa [succC, natSuccInfo, natE, ConstInfo.type, Expr.instL] using
      FastTyped.const (ext := true) (pg := pg) (E := depBoxEnv) (eqs := fun _ => False) (U := 0)
        (safety := .safe) (Γ := []) (c := natSuccName) (ci := natSuccInfo) (ls := [])
        rfl (safe_constAllowed rfl rfl)
        (by simp [natSuccInfo, ConstInfo.type, natE, Expr.LevelWF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have h7 : FastTyped true pg depBoxEnv (fun _ => False) 0 .safe [] (.lit (.natVal 7)) natE := by
    have hc := NatLitArith.lit_ctor (ext := true) (pg := pg) (E := depBoxEnv) (eqs := fun _ => False)
      (U := 0) (safety := .safe) (Γ := []) rfl rfl
      (hzero.toTyped depBoxEnv_closed) (hsucc.toTyped depBoxEnv_closed) 7
    exact .natLit rfl rfl (.trans (.symm hc) hc)
  have hdep_sort : TypedHasType true pg depBoxEnv (fun _ => False) 0 .safe []
      (.const `DepBox []) (.sort (.succ (.succ .zero))) := by
    simpa [depBoxInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
      TypedDefEq.constDF (ext := true) (pg := pg) (E := depBoxEnv) (eqs := fun _ => False) (U := 0)
        (safety := .safe) (Γ := []) (c := `DepBox) (ci := depBoxInductInfo) (ls := [])
        rfl (safe_constAllowed rfl rfl)
        (by simp [depBoxInductInfo, ConstInfo.type, Expr.LevelWF, VLevel.WF])
        (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
        rfl (forall₂_equiv_refl _)
  have hs_fast : FastTyped true pg depBoxEnv (fun _ => False) 0 .safe [] s (.const `DepBox []) := by
    have hmk : FastTyped true pg depBoxEnv (fun _ => False) 0 .safe []
        (.const `DepBox.mk []) (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.const `DepBox []))) := by
      simpa [depBoxMkInfo, ConstInfo.type, Expr.forallTel, depBoxCtorDoms, Expr.instL, VLevel.inst] using
        FastTyped.const (ext := true) (pg := pg) (E := depBoxEnv) (eqs := fun _ => False) (U := 0)
          (safety := .safe) (Γ := []) (c := `DepBox.mk) (ci := depBoxMkInfo) (ls := [])
          rfl (safe_constAllowed rfl rfl)
          (by simp [depBoxMkInfo, ConstInfo.type, Expr.forallTel, depBoxCtorDoms, Expr.LevelWF, VLevel.WF])
          (fun _ h => (List.not_mem_nil h).elim) rfl
    have h1 := FastTyped.app hmk hnat_sort
    have h2 := FastTyped.app h1 (by simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using h7)
    simpa [Expr.inst, Expr.appN, s] using h2
  have hformed_map : FormedTelescope true pg depBoxEnv (fun _ => False) 0 .safe []
      (depBoxStructRec.ΔC.map (·.instL [])) [.succ (.succ .zero), .succ .zero] := by
    have hEq : depBoxStructRec.ΔC.map (·.instL []) = depBoxStructRec.ΔC := by
      simp [depBoxStructRec, depBoxCtorDoms, Expr.instL, VLevel.inst]
    rw [hEq]; exact depBox_formed
  -- Step 1: Discharge field 0 (`s.0 ≡ Nat : Type`) via `projBeta_after_instL_typed_sound`!
  obtain ⟨_, hproj0, _⟩ := projBeta_after_instL_typed_sound (depBoxCfg_admitted pg)
    (tn := `DepBox) (r := depBoxStructRec) (ls := []) (params := [])
    (fields := [natE, .lit (.natVal 7)]) (indices := []) (i := 0)
    depBox_structRec (by decide) rfl rfl rfl rfl rfl (fun _ h => (List.not_mem_nil h).elim)
    (by simp [Check.StructRec.ctorTy, depBoxStructRec, depBoxCtorDoms, Expr.forallTel,
          Expr.LevelWF, VLevel.WF])
    (neverPropB_succ pg (.succ .zero)) hformed_map depBox_field0_transferable
    (by simpa [depBoxCfg, depBoxStructRec, VLevel.inst] using hdep_sort)
    (by simpa [depBoxCfg, depBoxStructRec, s] using hs_fast) .empty
  -- Step 2: Apply `dependent_ctor_earlier_fields_preserved_inst` & `place_dependent_ctor_earlier_fields_lift_inst`!
  have hdiag : ComparedLeftSpine true pg depBoxEnv (fun _ => False) 0 .safe []
      (depBoxStructRec.ctorTy.instL []) ([] ++ [natE]) ([] ++ [natE])
      (.forallE natE (.const `DepBox [])) :=
    .enter (hnat_sort.toTyped depBoxEnv_closed) .stop
  have hproj_all : ∀ (j : Nat) (hj : j < 1),
      TypedDefEq true pg depBoxEnv (fun _ => False) 0 .safe []
        (.proj `DepBox j s) (([natE, .lit (.natVal 7)])[j]'(by simp; omega))
        (projFieldType depBoxStructRec [] [] `DepBox s j) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact hproj0
  obtain ⟨hdeq_expr, _, _⟩ := dependent_ctor_earlier_fields_preserved_inst depBoxEnv_closed
    depBox_structRec hformed_map (params := []) (fields := [natE, .lit (.natVal 7)]) (i := 1)
    rfl rfl (by decide) hdiag hproj_all
  have hprojEnvDen : ([Place.clos 6 [] 0] : List (Place Nat ExprHead)).map
      (Places.denoteAt flatTableBacking depBoxFlatTable 1) =
      projEnv [] `DepBox s 1 := by
    simp only [List.map_cons, List.map_nil, denoteAt_clos_eq_substAll, flatTableBacking,
      dbTbl_den_6, Expr.substAll_nil, projEnv, List.range_one, List.map_cons, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.append_nil]
    simp [s, Expr.liftN, natE]
  have hctorEnvDen : ([Place.clos 1 [] 1] : List (Place Nat ExprHead)).map
      (Places.denoteAt flatTableBacking depBoxFlatTable 1) =
      (([natE, .lit (.natVal 7)]).take 1).reverse ++ [].reverse := by
    simp only [List.map_cons, List.map_nil, denoteAt_clos_eq_substAll, flatTableBacking,
      dbTbl_den_1, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil]
  obtain ⟨_, hL_pc, hL_cp⟩ := place_dependent_ctor_earlier_fields_lift_inst
    (V := flatTableBacking) (b := depBoxFlatTable) (d := 1) (origP := 0) (origC := 1)
    depBoxEnv_closed depBox_structRec hformed_map (params := []) (fields := [natE, .lit (.natVal 7)])
    (i := 1) (domNode := 0) rfl rfl (by decide)
    (by simp [flatTableBacking, dbTbl_den_0, depBoxStructRec, depBoxCtorDoms, Expr.instL])
    hprojEnvDen hctorEnvDen hdiag hproj_all
  exact ⟨by simpa [depBoxStructRec, depBoxCtorDoms, s, Expr.appN, Expr.instL, Expr.substAll] using
    hdeq_expr, hL_pc, hL_cp⟩

/-- Companion polymorphic-telescope control exercising `dependent_ctor_earlier_fields_preserved`
and `place_dependent_ctor_earlier_fields_lift` directly on `DepBox.mk Nat 7` under
`pg = .strictNeverZero` (discharging `ProjGuardStable` via `projGuardStable_strict`). -/
theorem control3_depBox_earlier_field_preserved_strict :
    let s := (Expr.const `DepBox.mk []).appN [natE, .lit (.natVal 7)]
    TypedDefEq true .strictNeverZero depBoxEnv (fun _ => False) 0 .safe []
      (projFieldType depBoxStructRec [] [] `DepBox s 1) natE (.sort (.succ .zero)) ∧
    Check.Lift true .strictNeverZero depBoxEnv (fun _ => False) 0 .safe []
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 6 [] 0] 0))
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 1 [] 1] 1)) ∧
    Check.Lift true .strictNeverZero depBoxEnv (fun _ => False) 0 .safe []
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 1 [] 1] 1))
      (Places.denoteAt flatTableBacking depBoxFlatTable 1 (.clos 0 [.clos 6 [] 0] 0)) := by
  intro s
  have hnat_sort : FastTyped true .strictNeverZero depBoxEnv (fun _ => False) 0 .safe []
      natE (.sort (.succ .zero)) := by
    simpa [natE, natInductInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
      FastTyped.const (ext := true) (pg := .strictNeverZero) (E := depBoxEnv) (eqs := fun _ => False)
        (U := 0) (safety := .safe) (Γ := []) (c := natName) (ci := natInductInfo) (ls := [])
        rfl (safe_constAllowed rfl rfl)
        (by simp [natInductInfo, ConstInfo.type, ConstInfo.uvars, Expr.LevelWF, VLevel.WF])
        (fun _ h => (List.not_mem_nil h).elim) rfl
  have hproj0 : TypedDefEq true .strictNeverZero depBoxEnv (fun _ => False) 0 .safe []
      (.proj `DepBox 0 s) natE (projFieldType depBoxStructRec [] [] `DepBox s 0) := by
    obtain ⟨hdeq, _, _⟩ := control3_depBox_earlier_field_preserved .strictNeverZero
    simpa [projFieldType, projEnv, depBoxStructRec, depBoxCtorDoms, Expr.instL, VLevel.inst,
      Expr.substAll, s, Expr.appN] using hdeq
  have hdiag : ComparedLeftSpine true .strictNeverZero depBoxEnv (fun _ => False) 0 .safe []
      (depBoxStructRec.ctorTy.instL []) ([] ++ [natE]) ([] ++ [natE])
      (.forallE natE (.const `DepBox [])) :=
    .enter (hnat_sort.toTyped depBoxEnv_closed) .stop
  have hproj_all : ∀ (j : Nat) (hj : j < 1),
      TypedDefEq true .strictNeverZero depBoxEnv (fun _ => False) 0 .safe []
        (.proj `DepBox j s) (([natE, .lit (.natVal 7)])[j]'(by simp; omega))
        (projFieldType depBoxStructRec [] [] `DepBox s j) := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact hproj0
  obtain ⟨hdeq_expr, _, _⟩ := dependent_ctor_earlier_fields_preserved depBoxEnv_closed
    depBox_structRec depBox_formed (ls := []) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ => projGuardStable_strict []) (params := []) (fields := [natE, .lit (.natVal 7)]) (i := 1)
    rfl rfl (by decide) hdiag hproj_all
  have hprojEnvDen : ([Place.clos 6 [] 0] : List (Place Nat ExprHead)).map
      (Places.denoteAt flatTableBacking depBoxFlatTable 1) = projEnv [] `DepBox s 1 := by
    simp only [List.map_cons, List.map_nil, denoteAt_clos_eq_substAll, flatTableBacking,
      dbTbl_den_6, Expr.substAll_nil, projEnv, List.range_one, List.map_cons, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.append_nil]
    simp [s, Expr.liftN, natE]
  have hctorEnvDen : ([Place.clos 1 [] 1] : List (Place Nat ExprHead)).map
      (Places.denoteAt flatTableBacking depBoxFlatTable 1) =
      (([natE, .lit (.natVal 7)]).take 1).reverse ++ [].reverse := by
    simp only [List.map_cons, List.map_nil, denoteAt_clos_eq_substAll, flatTableBacking,
      dbTbl_den_1, Expr.substAll_nil, Nat.sub_self, Expr.liftN_zero, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil]
  obtain ⟨_, hL_pc, hL_cp⟩ := place_dependent_ctor_earlier_fields_lift
    (V := flatTableBacking) (b := depBoxFlatTable) (d := 1) (origP := 0) (origC := 1)
    depBoxEnv_closed depBox_structRec depBox_formed (ls := []) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ => projGuardStable_strict []) (params := []) (fields := [natE, .lit (.natVal 7)])
    (i := 1) (domNode := 0) rfl rfl (by decide)
    (by simp [flatTableBacking, dbTbl_den_0, depBoxStructRec, depBoxCtorDoms, Expr.instL])
    hprojEnvDen hctorEnvDen hdiag hproj_all
  exact ⟨by simpa [depBoxStructRec, depBoxCtorDoms, s, Expr.appN, Expr.instL, Expr.substAll,
    VLevel.inst] using hdeq_expr, hL_pc, hL_cp⟩

/-! ### Negative Control 3 — Captured-Variable Re-Entry & Non-Refutation Boundary -/

/-- **Negative Control 3A (Captured-variable re-entry through closure environment
on `FlatExprTable`):**
Inside the body of `λ (n : Nat) => (fun y z => Fam y) n Nat.zero` (entered at
depth `1`, where `n` is `Place.rigid 0`):
1. `runWhnf` reduces `bodyInit = ((fun y z => Fam y) (rigid 0)) Nat.zero` at
   depth `1` to `bodyWhnf = .app .app [.clos 13 [.clos 1 [] 1, .rigid 0] 1, .clos 7 [.clos 1 [] 1, .rigid 0] 1]`
   passing through the intermediate closure `midClos = .clos 14 [.clos 1 [] 1, .rigid 0] 1`;
2. Both raw syntax node `14` (`Fam (.bvar 1)`) and raw syntax node `7` (`.bvar 1`)
   have `hasLooseBVar 0 = false` (a naive syntactic check on raw node handles is FOOLED!);
3. Yet the **actual denoted body** `denoteAt ... 1 bodyWhnf = Fam (.bvar 0)` (and
   equally `denoteAt ... 1 midClos = Fam (.bvar 0)`) has `hasLooseBVar 0 = true`
   (the major variable `n` re-entered through the captured `.rigid 0` in `env[1]`!);
4. Therefore `ConstantActualMotive` is provably FALSE on the denoted motive
   `λ (n : Nat) => denoteAt ... 1 bodyWhnf`! -/
theorem control3A_captured_var_reentry_rejected (pg : ProjGuardPolicy) :
    let bodyInit : Place Nat ExprHead :=
      .app .app [.app .app [.clos 16 [] 1, .rigid 0], .clos 1 [] 1]
    let midClos : Place Nat ExprHead := .clos 14 [.clos 1 [] 1, .rigid 0] 1
    let bodyWhnf : Place Nat ExprHead :=
      .app .app [.clos 13 [.clos 1 [] 1, .rigid 0] 1, .clos 7 [.clos 1 [] 1, .rigid 0] 1]
    runWhnf (leanFlatHeadService true) (natRecFlatStore pg) 1 16 bodyInit = some bodyWhnf ∧
    midClos.Valid exprSyntax 1 ∧
    bodyWhnf.Valid exprSyntax 1 ∧
    (natRecFlatTable.denote 14).hasLooseBVar 0 = false ∧
    (natRecFlatTable.denote 7).hasLooseBVar 0 = false ∧
    Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1 midClos =
      .app (.const `Fam []) (.bvar 0) ∧
    Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1 bodyWhnf =
      .app (.const `Fam []) (.bvar 0) ∧
    (Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1 bodyWhnf).hasLooseBVar 0 = true ∧
    ∀ (mIdx : Nat) (z s R_out : Expr) (uR : VLevel),
      ¬ ConstantActualMotive (natRec1Succ_coreAdmitted (pg := pg)) []
          [.lam natE (Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1 bodyWhnf), z, s]
          mIdx natE
          (Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1 bodyWhnf)
          R_out uR := by
  intro bodyInit midClos bodyWhnf
  have hrun : runWhnf (leanFlatHeadService true) (natRecFlatStore pg) 1 16 bodyInit = some bodyWhnf := by
    simp [bodyInit, bodyWhnf, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      leanFlatHeadService, leanHeadService, leanBacking, flatTableBacking,
      leanHeadRoleOf, leanFireHead, leanDemand, openLayer, Place.enterBinders,
      natRecFlatStore, natRecCfg, natRecFlatTable, natRecTableEntries, mkFlatTable,
      FlatExprTable.inspect, isArithHead, findArithOp, recPreArity?]
  have hvalidMid : midClos.Valid exprSyntax 1 := ⟨by simp [midClos], by simp [midClos]⟩
  have hvalid : bodyWhnf.Valid exprSyntax 1 :=
    ⟨by simp [bodyWhnf], by simp [bodyWhnf, exprSyntax, exprValidShape]⟩
  have hraw14 : (natRecFlatTable.denote 14).hasLooseBVar 0 = false := by
    rw [nrTbl_den_14]; rfl
  have hraw7 : (natRecFlatTable.denote 7).hasLooseBVar 0 = false := by
    rw [nrTbl_den_7]; rfl
  have hden1 : Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1
      (.clos 1 [] 1) = zeroE := by
    rw [denoteAt_clos_eq_substAll]
    simp [leanBacking, flatTableBacking, natRecFlatStore, nrTbl_den_1, Expr.substAll_nil,
      Expr.liftN_zero]
  have hdenR : Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1
      (.rigid 0) = .bvar 0 := by
    rw [denoteAt_rigid]; rfl
  have hdenMid : Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1 midClos =
      .app (.const `Fam []) (.bvar 0) := by
    rw [denoteAt_clos_eq_substAll]
    simp only [List.map_cons, List.map_nil, hden1, hdenR]
    simp [leanBacking, flatTableBacking, natRecFlatStore, nrTbl_den_14, Expr.substAll]
  have hden : Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1 bodyWhnf =
      .app (.const `Fam []) (.bvar 0) := by
    rw [denoteAt_app]
    simp only [List.map_cons, List.map_nil, denoteAt_clos_eq_substAll, hden1, hdenR]
    simp [leanBacking, flatTableBacking, natRecFlatStore, nrTbl_den_13, nrTbl_den_7,
      Expr.substAll, exprSyntax, exprMkNode]
  have htrue : (Places.denoteAt (leanBacking flatTableBacking true) (natRecFlatStore pg) 1
      bodyWhnf).hasLooseBVar 0 = true := by
    rw [hden]; rfl
  refine ⟨hrun, hvalidMid, hvalid, hraw14, hraw7, hdenMid, hden, htrue, ?_⟩
  intro mIdx z s R_out uR hcam
  have hfalse := hcam.body_no_major
  rw [htrue] at hfalse
  cases hfalse

/-- **Negative Control 3B (Non-constant motive boundary & non-refutation):**
For the genuinely dependent motive `motive = λ n : Nat => Fam n`:
1. `ConstantActualMotive` is provably FALSE (honest fast-path boundary);
2. Yet **Regime 1A (`rec_major_steps_typed_sound`) STILL succeeds**, deriving
   `TypedDefEq` for `Nat.rec.{1} motive z step ((fun x => x) (Nat.succ Nat.zero))`
   ≡ `Nat.rec.{1} motive z step (Nat.succ Nat.zero)` at the dependent return type
   `motive ((fun x => x) (Nat.succ Nat.zero))`! -/
theorem control3B_nonConstant_motive_boundary_and_regime1A (pg : ProjGuardPolicy) :
    let motive := Expr.lam natE (.app (.const `Fam []) (.bvar 0))
    let Γ : List LocalDecl :=
      [.cdecl (.forallE natE (.forallE (.app motive (.bvar 0)) (.app motive (succE (.bvar 1))))),
       .cdecl (.app motive zeroE)]
    let preArgs := [motive, .bvar 1, .bvar 0]
    let major := Expr.app (.lam natE (.bvar 0)) (succE zeroE)
    (∀ (mIdx : Nat) (dom body R_out : Expr) (uR : VLevel),
      ¬ ConstantActualMotive (natRec1Succ_coreAdmitted (pg := pg)) Γ preArgs mIdx dom body R_out uR) ∧
    TypedDefEq true pg natRecEnv natRecEqs 0 .safe Γ
      (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app major)
      (((Expr.const `Nat.rec [.succ .zero]).appN preArgs).app (succE zeroE))
      (.app motive major) := by
  intro motive Γ preArgs major
  refine ⟨?_, ?_⟩
  · intro mIdx dom body R_out uR hcam
    have hidx : mIdx = 3 := by
      have hr := hcam.recRet_eq
      simp [natRec1Succ_coreAdmitted, natRecRet] at hr
      exact hr.symm
    subst hidx
    have hm := hcam.motive_eq
    simp only [natRec1SuccRule, Nat.sub_self, preArgs, List.getElem_cons_zero, motive,
      Expr.lam.injEq] at hm
    obtain ⟨_, rfl⟩ := hm
    have hno := hcam.body_no_major
    simp [Expr.hasLooseBVar] at hno
  · have hctx : CtxFastTyped true pg natRecEnv natRecEqs 0 .safe Γ := trivial
    have hadm := natRecCfg_admitted pg hctx
    have hm_ty : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ motive
        (natRecMotiveDom.instL [.succ .zero]) :=
      .lamDF (nr_nat_sort.toTyped natRecEnv_closed)
        (.appDF (nr_fam_fast.toTyped natRecEnv_closed) (.bvar .zeroC))
    have hz_ty : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ (.bvar 1)
        (.app motive zeroE) := by
      simpa [Γ, Expr.lift, Expr.liftN, motive, natE, zeroE] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ) (.succ .zeroC)
    have hs_ty : TypedHasType true pg natRecEnv natRecEqs 0 .safe Γ (.bvar 0)
        (.forallE natE (.forallE (.app motive (.bvar 0)) (.app motive (succE (.bvar 1))))) := by
      simpa [Γ, Expr.lift, Expr.liftN, motive, natE, succE, succC] using
        TypedDefEq.bvar (ext := true) (pg := pg) (E := natRecEnv) (eqs := natRecEqs)
          (U := 0) (safety := .safe) (Γ := Γ) .zeroC
    have hfill : GeneralFilling true pg natRecEnv natRecEqs 0 .safe Γ
        (telescopePrefix natRec1PreDoms natRec1PreDoms.length) preArgs.reverse := by
      refine .next (.next (.next .empty ?_) ?_) ?_
      · simpa [Expr.substAll, natRecMotiveDom, Expr.instL, VLevel.inst, natE] using hm_ty
      · simpa [Expr.substAll, natRecZeroDom, Expr.instL, zeroE, motive] using hz_ty
      · simpa [Expr.substAll, natRecSuccDom, Expr.instL, Expr.liftN, natE, succE, succC, motive] using hs_ty
    have hmajor_fast : FastTyped true pg natRecEnv natRecEqs 0 .safe Γ major natE :=
      .app (.lam nr_nat_sort (.bvar .zeroC)) (.app nr_succ_fast nr_zero_fast)
    have hstep1 : leanFastStep (natRecCfg pg Γ) major = some (succE zeroE) := rfl
    have hred : Relation.ReflTransGen (fun x y => leanFastStep (natRecCfg pg Γ) x = some y)
        major (succE zeroE) := .single hstep1
    obtain ⟨_, _, happ, _⟩ :=
      rec_major_steps_typed_sound hadm (r := natRec1SuccRule) (natRec1Succ_coreAdmitted (pg := pg))
        (preArgs := preArgs) rfl hfill
        (by simpa [natRecCfg, natRec1Succ_coreAdmitted, Expr.substAll, natE] using hmajor_fast) hred
    simpa [natRecCfg, natRec1SuccRule, natRec1Succ_coreAdmitted, natRecRet, preArgs,
      Expr.substAll, Expr.liftN_zero] using happ

end Controls

end Mettapedia.Machines.Places.InstantiatedMotive
