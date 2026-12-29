module

public import Mettapedia.Machines.Places.TelescopeFormation

/-!
# Both-sided pure-data spine congruence and mixed-direction domain transport on `Place`s

This module provides a small, general affirmative spine-congruence companion for
comparing two applications of a constant (in particular a pure-data constructor)
at an **exact** shared universe-level vector `ls`, across all parameters and
fields, over an **arbitrary** local context `Γ : List LocalDecl` (including
`.ldecl` local definitions) and arbitrary `(ext, pg, E, eqs, U, safety)` — with
**no K-rule, no quotients, no proof erasure, no unique-typing assumption, and no
typing inversion**.

## Scope: Caller Equivalence vs. Witness-Preserving Support & Narrow Positive Scheduling

* **Affirmative equivalence only (never refutation):** every main theorem here
  is a narrow, replayable **positive** scheduling rule concluding
  `TypedDefEq ext pg E eqs U safety Γ lhs rhs resTy` (caller-facing definitional
  equality). Failure of any fast path — mismatching head constant names,
  `eqPlaceAt = false`, missing `FormedTelescope`, or failed `ProjGuardStable` —
  **never** implies `¬ TypedDefEq` and must never be inverted into an inequality
  (verified explicitly in `Controls.negative_fast_path_failure_not_refutation`).
* **Caller equivalence vs. witness-preserving support:** establishing
  `TypedDefEq` in an ambient context `Γ` (which may contain `.ldecl` local
  definitions unfolded via `bvarZeta`) is **caller equivalence**, distinct from
  tracking witness-preserving derivation support under binder paths and reduction
  observations (`Mettapedia.Machines.Places.DerivationSupport`). Checking spine
  congruence does not erase or bypass local-definition support obligations when
  reusing sub-derivations across modified contexts
  (illustrated in `Controls.negative_equivalence_depends_on_local_def_support`).

## Section A — Typed Left Spine ONLY (NO `FormedTelescope` required)

Every definition and theorem in Section A uses **only** the typed left spine
(`TypedDefEq.constDF` + `TypedDefEq.appDF` + optional `Check.Lift` casts):
**zero `FormedTelescope` evidence is used anywhere in Section A.**

**Exact domain-cast order in Regime A (one-way, strictly left-opened):**
At each spine index `k = 0, …, n - 1`:
1. Expose `(domPlace_k, codPlace_k)` from the current left-opened Π-place via `openLayer`.
2. Obtain `Γ ⊢ x_k ≡ y_k : T_k` (either directly or from a single diagonal check on `x_k`
   unified with `y_k` via `eqPlaceAt`).
3. Apply one directional cast `Check.Lift Γ T_k domPlace_k` into the **left-opened**
   domain `D_k[x₀, …, x_{k-1}]`.
4. Advance the codomain with the **left** argument `x_k` via `substBinder0 xPlace_k codPlace_k`.

Main Section A items:
* `ComparedLeftSpine` and `PlaceComparedLeftSpine`
* `place_left_spine_same_arg`, `ComparedLeftSpine.enter_eqPlaceAt`,
  `PlaceComparedLeftSpine.enter_eqPlaceAt` (single-check identical-argument shortcuts)
* `left_spine_appN_congr`, `left_spine_const_congr`, `left_spine_forallTel_congr`,
  `left_spine_forallTel_full_congr`, `place_left_spine_const_congr`,
  `place_left_spine_const_congr_clos`

## Section B — Mixed Direction & Right-Opened Domain Transport (EXPLICIT `FormedTelescope` REQUIRED)

Every theorem in Section B **explicitly requires `FormedTelescope`**
(`Mettapedia.Machines.Places.TelescopeFormation.FormedTelescope`), together with
`EnvClosed E eqs` and `ext = true → ProjGuardStable pg ls`, and uses only
`lamDF`, `appDF`, `beta`, `symm`, `trans`, `defeqDF`, and `TelescopeFormation`
weakening/substitution.

**Exact domain-cast order in Regime B (explicitly staged):**
At a mixed-direction argument index `k`:
1. **Stage 1 (Prefix-to-domain bridge, backed by `FormedTelescope`):**
   From the left-aligned prefix `(x₀..x_{k-1}, y₀..y_{k-1})`, `place_mixed_domain_lift`
   establishes `Γ ⊢ D_k[xs] ≡ D_k[ys] : Sort (lvls[k].inst ls)`, yielding both
   `hLR : Check.Lift Γ D_k[xs] D_k[ys]` and `hRL : Check.Lift Γ D_k[ys] D_k[xs]`.
2. **Stage 2 (Inferred type ⟶ right-opened domain ⟶ left-opened domain ⟶ optional `symm`):**
   Given `Γ ⊢ y_k ≡ x_k : T_k` and an input cast `hCastIn : Check.Lift Γ T_k D_k[ys]`,
   compose `hCastIn.trans hRL` (first into `D_k[ys]`, then from `D_k[ys]` into `D_k[xs]`),
   flip via `TypedDefEq.symm` to `Γ ⊢ x_k ≡ y_k : D_k[xs]`, and advance the left spine
   with `x_k`.
3. **Stage 3 (Optional return-type flip, backed by `hB`):**
   Once saturated at `B[xs]`, cast `B[xs] ⟶ B[ys]` via
   `mixed_result_type_congr_of_formedTelescope` (`defeqDF`), then apply `TypedDefEq.symm`
   to reach `Γ ⊢ c.{ls} ys ≡ c.{ls} xs : B[ys]`.

## Section C — Concrete Positive & Negative Controls (`Controls`)

1. **Positive 1 (Regime A, NO `FormedTelescope`):** polymorphic 2-argument
   pure-data constructor `Box.mk.{u} (A : Sort u) (x : A) : Box.{u} A` at exact
   level vector `[.succ .zero]` in `.ldecl` context `letPropCtx` on `FlatExprTable`,
   checking identical parameter `L → L` once via `eqPlaceAt` across two distinct
   `Place` closures and comparing fields via `bvarZeta`.
2. **Positive 2 (Regime B, WITH `FormedTelescope`):** same constructor on the
   same `FlatExprTable` and `.ldecl` context where arg 0 differs conversionally
   (`L → L ≡ Prop → Prop` via `bvarZeta`), arg 1 is supplied flipped in the
   right-opened domain `Prop → Prop` and transported via `place_mixed_domain_lift`
   + `place_mixed_arg_flip_symm`, and the final result flips to `Box.{1} (Prop → Prop)`
   via `mixed_const_spine_symm_to_right_type`.
3. **Negative 1 (Regime B & exact-level precondition boundaries):** unformed domains
   `[.bvar 0]` and `[.sort .zero, .bvar 1]` fail `FormedTelescope`; `ProjGuardStable
   .semEqZero [.zero]` fails on an actual `FormedTelescope`; mismatched and distinct
   level vectors fail exact level-vector alignment.
4. **Negative 2 (Fast-path failure does NOT imply `¬ TypedDefEq`):** concrete
   `TypedDefEq` counterexamples showing that (a) mismatching head constants
   (`Box.mkAlias ≠ Box.mk`), (b) `eqPlaceAt = false`, and (c) failure of Regime B's
   `ProjGuardStable .semEqZero [.zero]` all occur on pairs where `TypedDefEq`
   **provably holds**.
5. **Negative 3 (Caller equivalence vs. local-definition support):** demonstrates
   directly in `Spec.TypedDefEq` that caller equivalence established via `bvarZeta`
   in `letPropCtx` relies on local-definition support absent from a `.cdecl`-only
   context of the same binder type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineCongruence

open Lean4Lean
open _root_.Lean (DefinitionSafety Name)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Machines.Places
open Mettapedia.Machines.Places.LeanExpr
open Mettapedia.Machines.Places.TelescopeFormation

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (xs : List α) (x : α), P xs → P (xs ++ [x])) :
    ∀ xs : List α, P xs := by
  intro xs
  have hrev : ∀ rs : List α, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hnil
    | cons x rs ih =>
      rw [List.reverse_cons]
      exact hsnoc rs.reverse x ih
  simpa only [List.reverse_reverse] using hrev xs.reverse

/-! ============================================================================
# Section A — Typed Left Spine ONLY (NO `FormedTelescope` required)

Every definition and theorem in this section relies exclusively on the typed
left spine (`TypedDefEq.constDF`, `TypedDefEq.appDF`, `TypedDefEq.trans`,
`TypedDefEq.symm`, and optional `Check.Lift` casts). No `FormedTelescope`, no
K-rule, no quotients, no proof erasure, no unique-typing assumption, and no
typing inversion are used anywhere in Section A. All results hold for arbitrary
`Γ : List LocalDecl` (including `.ldecl` local definitions) and arbitrary
`(ext, pg, E, eqs, U, safety)`.
============================================================================ -/

section SectionA_LeftSpineOnly

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Inductive left-aligned argument-spine comparison along a literal Π-telescope `ty`.
At each step, `(x, y)` is compared in the domain `A` opened with the preceding
**left** arguments (`B.inst x`), over an arbitrary local context `Γ : List LocalDecl`
(including `.ldecl` local definitions). -/
inductive ComparedLeftSpine
    (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) :
    Expr → List Expr → List Expr → Expr → Prop where
  | stop {ty : Expr} :
      ComparedLeftSpine ext pg E eqs U safety Γ ty [] [] ty
  | enter {A B x y : Expr} {xs ys : List Expr} {resTy : Expr} :
      TypedDefEq ext pg E eqs U safety Γ x y A →
      ComparedLeftSpine ext pg E eqs U safety Γ (B.inst x) xs ys resTy →
      ComparedLeftSpine ext pg E eqs U safety Γ (.forallE A B) (x :: xs) (y :: ys) resTy

section ComparedLeftSpineLemmas

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

/-- **Regime A (NO `FormedTelescope`):** compared argument lists have equal length. -/
theorem ComparedLeftSpine.length_eq {ty resTy : Expr} {xs ys : List Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ ty xs ys resTy) :
    xs.length = ys.length := by
  induction h with
  | stop => rfl
  | enter _ _ ih => exact congrArg Nat.succ ih

/-- **Regime A (NO `FormedTelescope`):** an empty left spine forces an empty right
spine and preserves the type unchanged. -/
theorem ComparedLeftSpine.nil_left {ty resTy : Expr} {ys : List Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ ty [] ys resTy) :
    ys = [] ∧ resTy = ty := by
  cases h
  exact ⟨rfl, rfl⟩

/-- **Regime A (NO `FormedTelescope`):** left-side diagonal typing derived from
a left-aligned comparison using only `trans` and `symm`. -/
theorem ComparedLeftSpine.left_diag {ty resTy : Expr} {xs ys : List Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ ty xs ys resTy) :
    ComparedLeftSpine ext pg E eqs U safety Γ ty xs xs resTy := by
  induction h with
  | stop => exact .stop
  | enter hxy _ ih => exact .enter (.trans hxy (.symm hxy)) ih

/-- **Regime A (NO `FormedTelescope`):** extend a left-aligned spine comparison
at the back by one more argument pair `(x, y)` in the exposed left-opened domain. -/
theorem ComparedLeftSpine.snoc {ty A B x y : Expr} {xs ys : List Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ ty xs ys (.forallE A B))
    (hxy : TypedDefEq ext pg E eqs U safety Γ x y A) :
    ComparedLeftSpine ext pg E eqs U safety Γ ty (xs ++ [x]) (ys ++ [y]) (B.inst x) := by
  generalize hEq : Expr.forallE A B = resTy at h
  induction h with
  | stop =>
    cases hEq
    exact .enter hxy .stop
  | enter hhead _ ih =>
    exact .enter hhead (ih hEq)

/-- **Regime A (NO `FormedTelescope`):** concatenate two consecutive segments of a
left-aligned spine comparison (e.g., parameters followed by fields). -/
theorem ComparedLeftSpine.append {ty midTy resTy : Expr} {xs₁ xs₂ ys₁ ys₂ : List Expr}
    (h₁ : ComparedLeftSpine ext pg E eqs U safety Γ ty xs₁ ys₁ midTy)
    (h₂ : ComparedLeftSpine ext pg E eqs U safety Γ midTy xs₂ ys₂ resTy) :
    ComparedLeftSpine ext pg E eqs U safety Γ ty (xs₁ ++ xs₂) (ys₁ ++ ys₂) resTy := by
  induction h₁ with
  | stop => exact h₂
  | enter hxy _ ih => exact .enter hxy (ih h₂)

/-- **Regime A (NO `FormedTelescope`):** split a concatenated left-aligned spine
comparison at a matching prefix length. -/
theorem ComparedLeftSpine.split_append {ty resTy : Expr} {xs₁ xs₂ ys₁ ys₂ : List Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ ty (xs₁ ++ xs₂) (ys₁ ++ ys₂) resTy)
    (hlen : xs₁.length = ys₁.length) :
    ∃ midTy,
      ComparedLeftSpine ext pg E eqs U safety Γ ty xs₁ ys₁ midTy ∧
      ComparedLeftSpine ext pg E eqs U safety Γ midTy xs₂ ys₂ resTy := by
  induction xs₁ generalizing ty ys₁ with
  | nil =>
    cases ys₁ with
    | nil => exact ⟨ty, .stop, h⟩
    | cons _ _ => cases hlen
  | cons x xs₁' ih =>
    cases ys₁ with
    | nil => cases hlen
    | cons y ys₁' =>
      cases h with
      | enter hxy tail =>
        obtain ⟨midTy, h1, h2⟩ := ih tail (Nat.succ.inj hlen)
        exact ⟨midTy, .enter hxy h1, h2⟩

/-- **Regime A (NO `FormedTelescope`):** cast a step's argument comparison into
the left-opened domain `A` via `Check.Lift` and advance `ComparedLeftSpine`. -/
theorem ComparedLeftSpine.enter_cast {A B T x y resTy : Expr} {xs ys : List Expr}
    (hlift : Check.Lift ext pg E eqs U safety Γ T A)
    (hxy : TypedDefEq ext pg E eqs U safety Γ x y T)
    (htail : ComparedLeftSpine ext pg E eqs U safety Γ (B.inst x) xs ys resTy) :
    ComparedLeftSpine ext pg E eqs U safety Γ (.forallE A B) (x :: xs) (y :: ys) resTy :=
  .enter (hlift x y hxy) htail

/-- **Regime A (NO `FormedTelescope`):** identical-argument step requiring only a
single diagonal typing derivation `Γ ⊢ x ≡ x : A`. -/
theorem ComparedLeftSpine.enter_same {A B x resTy : Expr} {xs ys : List Expr}
    (hx : TypedDefEq ext pg E eqs U safety Γ x x A)
    (htail : ComparedLeftSpine ext pg E eqs U safety Γ (B.inst x) xs ys resTy) :
    ComparedLeftSpine ext pg E eqs U safety Γ (.forallE A B) (x :: xs) (x :: ys) resTy :=
  .enter hx htail

/-- **Regime A (NO `FormedTelescope`):** single-check identical-argument shortcut
on `Place`s. When `eqPlaceAt V b d xPlace d yPlace = true`, one diagonal typing
derivation on `xPlace` (plus an optional directional `Check.Lift` cast into the
left-opened domain `A`) supplies `Γ ⊢ ⟦xPlace⟧ ≡ ⟦yPlace⟧ : A` without checking
`yPlace` a second time. -/
theorem place_left_spine_same_arg {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
    {d : Nat} {xPlace yPlace : Place Node ExprHead} {T A : Expr}
    (hxValid : xPlace.Valid exprSyntax d)
    (hyValid : yPlace.Valid exprSyntax d)
    (heq : eqPlaceAt V b d xPlace d yPlace = true)
    (hlift : Check.Lift ext pg E eqs U safety Γ T A)
    (hx : TypedDefEq ext pg E eqs U safety Γ (denoteAt V b d xPlace) (denoteAt V b d xPlace) T) :
    TypedDefEq ext pg E eqs U safety Γ (denoteAt V b d xPlace) (denoteAt V b d yPlace) A := by
  have hden : denoteAt V b d xPlace = denoteAt V b d yPlace :=
    (eqPlaceAt_iff V b hxValid.1 hxValid.2 hyValid.1 hyValid.2).mp heq
  rw [← hden]
  exact hlift _ _ hx

/-- **Regime A (NO `FormedTelescope`):** advance `ComparedLeftSpine` across two
`Place` arguments certified equal by `eqPlaceAt`, using only a single diagonal
typing check on `xPlace` plus an optional directional `Check.Lift`. -/
theorem ComparedLeftSpine.enter_eqPlaceAt {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
    {d : Nat} {A body T resTy : Expr} {xPlace yPlace : Place Node ExprHead}
    {xs ys : List Expr}
    (hxValid : xPlace.Valid exprSyntax d)
    (hyValid : yPlace.Valid exprSyntax d)
    (heq : eqPlaceAt V b d xPlace d yPlace = true)
    (hlift : Check.Lift ext pg E eqs U safety Γ T A)
    (hx : TypedDefEq ext pg E eqs U safety Γ (denoteAt V b d xPlace) (denoteAt V b d xPlace) T)
    (htail : ComparedLeftSpine ext pg E eqs U safety Γ
      (body.inst (denoteAt V b d xPlace)) xs ys resTy) :
    ComparedLeftSpine ext pg E eqs U safety Γ (.forallE A body)
      (denoteAt V b d xPlace :: xs) (denoteAt V b d yPlace :: ys) resTy :=
  .enter (place_left_spine_same_arg hxValid hyValid heq hlift hx) htail

/-- **Regime A (NO `FormedTelescope`):** exact result type of walking a literal
`forallTel` telescope under an arbitrary accumulated substitution `σ`. -/
theorem ComparedLeftSpine.resTy_forallTel_substAll
    {doms xs ys σ : List Expr} {B resTy : Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ
      ((Expr.forallTel doms B).substAll σ 0) xs ys resTy)
    (hlen : xs.length ≤ doms.length) :
    resTy = (Expr.forallTel (doms.drop xs.length) B).substAll (xs.reverse ++ σ) 0 := by
  induction xs generalizing doms ys σ with
  | nil =>
    obtain ⟨_, rfl⟩ := h.nil_left
    simp
  | cons x xs' ih =>
    cases doms with
    | nil => cases hlen
    | cons A ds =>
      simp only [Expr.forallTel_cons, Expr.substAll] at h
      cases h with
      | enter _ tail =>
        rw [← Expr.substAll_cons] at tail
        have hrec := ih tail (Nat.le_of_succ_le_succ hlen)
        simpa [List.append_assoc] using hrec

/-- **Regime A (NO `FormedTelescope`):** exact result type of walking a
universe-instantiated literal telescope `(Expr.forallTel doms B).instL ls`. -/
theorem ComparedLeftSpine.resTy_forallTel_instL
    {doms xs ys : List Expr} {B resTy : Expr} {ls : List VLevel}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy)
    (hlen : xs.length ≤ doms.length) :
    resTy = ((Expr.forallTel (doms.drop xs.length) B).instL ls).substAll xs.reverse 0 := by
  have h' : ComparedLeftSpine ext pg E eqs U safety Γ
      ((Expr.forallTel (doms.map (·.instL ls)) (B.instL ls)).substAll [] 0) xs ys resTy := by
    simpa only [Expr.instL_forallTel, Expr.substAll_nil, Expr.liftN_zero] using h
  have hres := h'.resTy_forallTel_substAll (by simpa using hlen)
  simpa only [List.append_nil, Expr.instL_forallTel, List.map_drop] using hres

/-- **Regime A (NO `FormedTelescope`):** walking `xs.length ≤ doms.length` binders
of a literal `forallTel` never depends on the final body `B₁`, which can be
replaced by any other body `B₂`. -/
theorem ComparedLeftSpine.change_body_forallTel
    {doms xs ys σ : List Expr} {B₁ B₂ resTy : Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ
      ((Expr.forallTel doms B₁).substAll σ 0) xs ys resTy)
    (hlen : xs.length ≤ doms.length) :
    ComparedLeftSpine ext pg E eqs U safety Γ
      ((Expr.forallTel doms B₂).substAll σ 0) xs ys
      ((Expr.forallTel (doms.drop xs.length) B₂).substAll (xs.reverse ++ σ) 0) := by
  induction xs generalizing doms ys σ with
  | nil =>
    obtain ⟨rfl, _⟩ := h.nil_left
    simpa using ComparedLeftSpine.stop
  | cons x xs' ih =>
    cases doms with
    | nil => cases hlen
    | cons A ds =>
      simp only [Expr.forallTel_cons, Expr.substAll] at h
      cases h with
      | enter hxy tail =>
        rw [← Expr.substAll_cons] at tail
        have ih' := ih tail (Nat.le_of_succ_le_succ hlen)
        simp only [Expr.forallTel_cons, Expr.substAll]
        refine .enter hxy ?_
        rw [← Expr.substAll_cons]
        simpa [List.append_assoc] using ih'

/-- **Regime A (NO `FormedTelescope`):** extract a `GeneralFilling` for the left
arguments `xs.reverse` from a `ComparedLeftSpine` along a literal `forallTel`. -/
theorem ComparedLeftSpine.toGeneralFilling_left
    {doms xs ys : List Expr} {B resTy : Expr}
    (h : ComparedLeftSpine ext pg E eqs U safety Γ (Expr.forallTel doms B) xs ys resTy)
    (hlen : xs.length ≤ doms.length) :
    GeneralFilling ext pg E eqs U safety Γ (telescopePrefix doms xs.length) xs.reverse := by
  suffices ∀ (pre σ ds xs' ys' : List Expr) {r : Expr},
      GeneralFilling ext pg E eqs U safety Γ pre σ →
      ComparedLeftSpine ext pg E eqs U safety Γ ((Expr.forallTel ds B).substAll σ 0) xs' ys' r →
      xs'.length ≤ ds.length →
      GeneralFilling ext pg E eqs U safety Γ
        (telescopePrefix ds xs'.length ++ pre) (xs'.reverse ++ σ) by
    have h' : ComparedLeftSpine ext pg E eqs U safety Γ
        ((Expr.forallTel doms B).substAll [] 0) xs ys resTy := by
      simpa only [Expr.substAll_nil, Expr.liftN_zero] using h
    simpa only [List.append_nil] using this [] [] doms xs ys .empty h' hlen
  intro pre σ ds xs' ys' r hfill hcmp hle
  induction xs' generalizing pre σ ds ys' with
  | nil =>
    obtain ⟨_, _⟩ := hcmp.nil_left
    simpa using hfill
  | cons x rest ih =>
    cases ds with
    | nil => cases hle
    | cons A ds' =>
      simp only [Expr.forallTel_cons, Expr.substAll] at hcmp
      cases hcmp with
      | enter hxy tail =>
        rw [← Expr.substAll_cons] at tail
        have hfill' : GeneralFilling ext pg E eqs U safety Γ (A :: pre) (x :: σ) :=
          .next hfill (.trans hxy (.symm hxy))
        have ih' := ih (A :: pre) (x :: σ) ds' _ hfill' tail (Nat.le_of_succ_le_succ hle)
        simpa [telescopePrefix, List.append_assoc] using ih'

/-- **Regime A (NO `FormedTelescope`):** build a diagonal `ComparedLeftSpine`
along a literal `forallTel` from a `GeneralFilling` of its prefix binders. -/
theorem generalFilling_toComparedLeftSpine
    {doms xs : List Expr} {B : Expr}
    (hfill : GeneralFilling ext pg E eqs U safety Γ (telescopePrefix doms xs.length) xs.reverse)
    (hlen : xs.length ≤ doms.length) :
    ComparedLeftSpine ext pg E eqs U safety Γ (Expr.forallTel doms B) xs xs
      ((Expr.forallTel (doms.drop xs.length) B).substAll xs.reverse 0) := by
  induction xs using list_snoc_ind with
  | hnil =>
    simpa only [List.length_nil, List.drop_zero, List.reverse_nil, Expr.substAll_nil,
      Expr.liftN_zero] using ComparedLeftSpine.stop
  | hsnoc xs' x ih =>
    have hlt : xs'.length < doms.length := by
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    have hlen' : (xs' ++ [x]).length = xs'.length + 1 := by simp
    rw [hlen', telescopePrefix_succ hlt, List.reverse_append, List.reverse_singleton,
      List.singleton_append] at hfill
    cases hfill with
    | next hpref hx =>
      have hsp := ih hpref (Nat.le_of_lt hlt)
      rw [List.drop_eq_getElem_cons hlt, Expr.forallTel_cons, Expr.substAll] at hsp
      have hsnoc := hsp.snoc hx
      rw [← Expr.substAll_cons] at hsnoc
      simpa only [hlen', List.reverse_append, List.reverse_singleton, List.singleton_append]
        using hsnoc

end ComparedLeftSpineLemmas

/-! ### Section A.1 — Main `Expr`-level Left-Spine Congruence Theorems (NO `FormedTelescope`) -/

section SectionA_ExprTheorems

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Pure iterated `TypedDefEq.appDF` congruence along a left-aligned spine comparison,
for arbitrary `Γ : List LocalDecl` (including `.ldecl` local definitions). -/
theorem left_spine_appN_congr {f f' ty resTy : Expr} {xs ys : List Expr}
    (hf : TypedDefEq ext pg E eqs U safety Γ f f' ty)
    (hcmp : ComparedLeftSpine ext pg E eqs U safety Γ ty xs ys resTy) :
    TypedDefEq ext pg E eqs U safety Γ (f.appN xs) (f'.appN ys) resTy := by
  induction hcmp generalizing f f' with
  | stop => exact hf
  | enter hxy _ ih => exact ih (.appDF hf hxy)

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Both-sided constant-head congruence at an **exact** shared universe-level vector
`ls`, across all parameters and fields, via pure `constDF` + iterated `appDF`.
Requires zero `FormedTelescope`, zero K, zero quotients, zero proof erasure, and
zero unique-typing assumptions; retains arbitrary ambient `Γ` including `.ldecl`s. -/
theorem left_spine_const_congr {c : Name} {ci : ConstInfo} {ls : List VLevel}
    {xs ys : List Expr} {resTy : Expr}
    (hlk : E.lookup c = some ci)
    (hallow : constAllowed safety ci)
    (hlwf : ci.type.LevelWF ci.uvars)
    (hlen : ls.length = ci.uvars)
    (hls : ∀ l ∈ ls, l.WF U)
    (hcmp : ComparedLeftSpine ext pg E eqs U safety Γ (ci.type.instL ls) xs ys resTy) :
    TypedDefEq ext pg E eqs U safety Γ
      ((Expr.const c ls).appN xs) ((Expr.const c ls).appN ys) resTy :=
  left_spine_appN_congr (.constDF hlk hallow hlwf hls hls hlen (forall₂_equiv_refl ls)) hcmp

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Specialization of `left_spine_const_congr` to a constant whose declared type is a
literal telescope `ci.type = Expr.forallTel doms B`, computing the exact
left-substituted result type
`((Expr.forallTel (doms.drop xs.length) B).instL ls).substAll xs.reverse 0`. -/
theorem left_spine_forallTel_congr {c : Name} {ci : ConstInfo} {ls : List VLevel}
    {doms xs ys : List Expr} {B resTy : Expr}
    (hlk : E.lookup c = some ci)
    (hty : ci.type = Expr.forallTel doms B)
    (hallow : constAllowed safety ci)
    (hlwf : ci.type.LevelWF ci.uvars)
    (hulen : ls.length = ci.uvars)
    (hls : ∀ l ∈ ls, l.WF U)
    (hxlen : xs.length ≤ doms.length)
    (hcmp : ComparedLeftSpine ext pg E eqs U safety Γ (ci.type.instL ls) xs ys resTy) :
    TypedDefEq ext pg E eqs U safety Γ
      ((Expr.const c ls).appN xs) ((Expr.const c ls).appN ys)
      (((Expr.forallTel (doms.drop xs.length) B).instL ls).substAll xs.reverse 0) := by
  have hres := (hty ▸ hcmp).resTy_forallTel_instL hxlen
  rw [← hres]
  exact left_spine_const_congr hlk hallow hlwf hulen hls hcmp

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Fully saturated (`xs.length = doms.length`) specialization of
`left_spine_forallTel_congr`, concluding result type `(B.instL ls).substAll xs.reverse 0`. -/
theorem left_spine_forallTel_full_congr {c : Name} {ci : ConstInfo} {ls : List VLevel}
    {doms xs ys : List Expr} {B resTy : Expr}
    (hlk : E.lookup c = some ci)
    (hty : ci.type = Expr.forallTel doms B)
    (hallow : constAllowed safety ci)
    (hlwf : ci.type.LevelWF ci.uvars)
    (hulen : ls.length = ci.uvars)
    (hls : ∀ l ∈ ls, l.WF U)
    (hxlen : xs.length = doms.length)
    (hcmp : ComparedLeftSpine ext pg E eqs U safety Γ (ci.type.instL ls) xs ys resTy) :
    TypedDefEq ext pg E eqs U safety Γ
      ((Expr.const c ls).appN xs) ((Expr.const c ls).appN ys)
      ((B.instL ls).substAll xs.reverse 0) := by
  have h := left_spine_forallTel_congr hlk hty hallow hlwf hulen hls (Nat.le_of_eq hxlen) hcmp
  simpa only [hxlen, List.drop_length, Expr.forallTel_nil] using h

end SectionA_ExprTheorems

/-! ### Section A.2 — Zero-Materialization `Place` Left Spine (NO `FormedTelescope`) -/

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Zero-materialization `Place`-indexed left-spine comparison over any backing
`V : Backing exprSyntax B Node` (including `exprBacking` and `flatTableBacking`)
at ambient depth `d`.

**Exact directional cast order at each step:**
1. Expose `(domPlace, codPlace)` via `openLayer` on the left-opened Π-place.
2. Cast the argument comparison `Γ ⊢ ⟦xPlace⟧ ≡ ⟦yPlace⟧ : ⟦inferredPlace⟧`
   directionally into `domPlace` via `Check.Lift`.
3. Advance the codomain in O(1) with the **left** argument via
   `substBinder0 xPlace codPlace`.

Works for arbitrary `Γ : List LocalDecl` (including `.ldecl` local definitions)
with zero `FormedTelescope`. -/
inductive PlaceComparedLeftSpine
    {B Node : Type} (V : Backing exprSyntax B Node) (b : B)
    (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) (d : Nat) :
    Place Node ExprHead → List (Place Node ExprHead) → List (Place Node ExprHead) →
    Place Node ExprHead → Prop where
  | stop {tyPlace : Place Node ExprHead} :
      tyPlace.Valid exprSyntax d →
      PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d tyPlace [] [] tyPlace
  | enter {piPlace domPlace codPlace inferredPlace xPlace yPlace resPlace : Place Node ExprHead}
      {xsPlaces ysPlaces : List (Place Node ExprHead)} :
      piPlace.Valid exprSyntax d →
      openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)] →
      xPlace.Valid exprSyntax d →
      Check.Lift ext pg E eqs U safety Γ
        (denoteAt V b d inferredPlace) (denoteAt V b d domPlace) →
      TypedDefEq ext pg E eqs U safety Γ
        (denoteAt V b d xPlace) (denoteAt V b d yPlace) (denoteAt V b d inferredPlace) →
      PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
        (substBinder0 xPlace codPlace) xsPlaces ysPlaces resPlace →
      PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
        piPlace (xPlace :: xsPlaces) (yPlace :: ysPlaces) resPlace

section PlaceComparedLeftSpineLemmas

variable {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

/-- **Regime A (NO `FormedTelescope`):** compared `Place` argument lists have equal length. -/
theorem PlaceComparedLeftSpine.length_eq {d : Nat}
    {tyPlace resPlace : Place Node ExprHead} {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (h : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d tyPlace xsPlaces ysPlaces resPlace) :
    xsPlaces.length = ysPlaces.length := by
  induction h with
  | stop _ => rfl
  | enter _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

/-- **Regime A (NO `FormedTelescope`):** the final result `Place` stays valid at depth `d`. -/
theorem PlaceComparedLeftSpine.resPlace_valid {d : Nat}
    {tyPlace resPlace : Place Node ExprHead} {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (h : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d tyPlace xsPlaces ysPlaces resPlace) :
    resPlace.Valid exprSyntax d := by
  induction h with
  | stop hv => exact hv
  | enter _ _ _ _ _ _ ih => exact ih

/-- **Regime A (NO `FormedTelescope`):** step constructor using a boolean
`Place`-level conversion checker `convCheck` sound for `Check.Lift`. -/
theorem PlaceComparedLeftSpine.enter_conv {d : Nat}
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        Check.Lift ext pg E eqs U safety Γ (denoteAt V b d p) (denoteAt V b d q))
    {piPlace domPlace codPlace inferredPlace xPlace yPlace resPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)])
    (hinfValid : inferredPlace.Valid exprSyntax d)
    (hxValid : xPlace.Valid exprSyntax d)
    (hconv : convCheck inferredPlace domPlace = true)
    (hxy : TypedDefEq ext pg E eqs U safety Γ
      (denoteAt V b d xPlace) (denoteAt V b d yPlace) (denoteAt V b d inferredPlace))
    (htail : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      (substBinder0 xPlace codPlace) xsPlaces ysPlaces resPlace) :
    PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      piPlace (xPlace :: xsPlaces) (yPlace :: ysPlaces) resPlace := by
  have hdomValid : domPlace.Valid exprSyntax d :=
    ⟨by simpa using openLayer_wf V b d hpiValid.1 (0, domPlace) (by rw [hopen, NodeForm.fields]; simp),
      openLayer_wellShaped V b d hpiValid.2 (0, domPlace) (by rw [hopen, NodeForm.fields]; simp)⟩
  exact .enter hpiValid hopen hxValid
    (convSound inferredPlace domPlace hinfValid hdomValid hconv) hxy htail

/-- **Regime A (NO `FormedTelescope`):** single-check identical-argument shortcut
on `PlaceComparedLeftSpine`. When `eqPlaceAt V b d xPlace d yPlace = true`, one
diagonal typing derivation on `xPlace` (plus an optional directional `Check.Lift`
cast) advances the spine without checking `yPlace` twice. -/
theorem PlaceComparedLeftSpine.enter_eqPlaceAt {d : Nat}
    {piPlace domPlace codPlace inferredPlace xPlace yPlace resPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)])
    (hxValid : xPlace.Valid exprSyntax d)
    (hyValid : yPlace.Valid exprSyntax d)
    (heq : eqPlaceAt V b d xPlace d yPlace = true)
    (hlift : Check.Lift ext pg E eqs U safety Γ
      (denoteAt V b d inferredPlace) (denoteAt V b d domPlace))
    (hx : TypedDefEq ext pg E eqs U safety Γ
      (denoteAt V b d xPlace) (denoteAt V b d xPlace) (denoteAt V b d inferredPlace))
    (htail : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      (substBinder0 xPlace codPlace) xsPlaces ysPlaces resPlace) :
    PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      piPlace (xPlace :: xsPlaces) (yPlace :: ysPlaces) resPlace := by
  have hden : denoteAt V b d xPlace = denoteAt V b d yPlace :=
    (eqPlaceAt_iff V b hxValid.1 hxValid.2 hyValid.1 hyValid.2).mp heq
  exact .enter hpiValid hopen hxValid hlift (hden ▸ hx) htail

/-- **Regime A (NO `FormedTelescope`):** extend a `PlaceComparedLeftSpine` at the
back via `openLayer` + directional `Check.Lift` + `substBinder0`. -/
theorem PlaceComparedLeftSpine.snoc {d : Nat}
    {tyPlace piPlace domPlace codPlace inferredPlace xPlace yPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (hpref : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      tyPlace xsPlaces ysPlaces piPlace)
    (hopen : openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)])
    (hxValid : xPlace.Valid exprSyntax d)
    (hlift : Check.Lift ext pg E eqs U safety Γ
      (denoteAt V b d inferredPlace) (denoteAt V b d domPlace))
    (hxy : TypedDefEq ext pg E eqs U safety Γ
      (denoteAt V b d xPlace) (denoteAt V b d yPlace) (denoteAt V b d inferredPlace)) :
    PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      tyPlace (xsPlaces ++ [xPlace]) (ysPlaces ++ [yPlace]) (substBinder0 xPlace codPlace) := by
  induction hpref with
  | stop hpiValid =>
    exact .enter hpiValid hopen hxValid hlift hxy
      (.stop (substBinder0_valid_of_openLayer hpiValid hopen (by simp) hxValid))
  | enter hpiValid' hopen' hxValid' hlift' hxy' _ ih =>
    exact .enter hpiValid' hopen' hxValid' hlift' hxy' (ih hopen)

/-- **Regime A (NO `FormedTelescope`):** back-extension identical-argument
shortcut via `eqPlaceAt`. -/
theorem PlaceComparedLeftSpine.snoc_eqPlaceAt {d : Nat}
    {tyPlace piPlace domPlace codPlace inferredPlace xPlace yPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (hpref : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      tyPlace xsPlaces ysPlaces piPlace)
    (hopen : openLayer V b d piPlace = .op .forallE [(0, domPlace), (1, codPlace)])
    (hxValid : xPlace.Valid exprSyntax d)
    (hyValid : yPlace.Valid exprSyntax d)
    (heq : eqPlaceAt V b d xPlace d yPlace = true)
    (hlift : Check.Lift ext pg E eqs U safety Γ
      (denoteAt V b d inferredPlace) (denoteAt V b d domPlace))
    (hx : TypedDefEq ext pg E eqs U safety Γ
      (denoteAt V b d xPlace) (denoteAt V b d xPlace) (denoteAt V b d inferredPlace)) :
    PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      tyPlace (xsPlaces ++ [xPlace]) (ysPlaces ++ [yPlace]) (substBinder0 xPlace codPlace) := by
  have hden : denoteAt V b d xPlace = denoteAt V b d yPlace :=
    (eqPlaceAt_iff V b hxValid.1 hxValid.2 hyValid.1 hyValid.2).mp heq
  exact hpref.snoc hopen hxValid hlift (hden ▸ hx)

/-- **Regime A (NO `FormedTelescope`):** denotational soundness of
`PlaceComparedLeftSpine` into `ComparedLeftSpine`. -/
theorem PlaceComparedLeftSpine.toComparedLeftSpine {d : Nat}
    {tyPlace resPlace : Place Node ExprHead} {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (h : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d tyPlace xsPlaces ysPlaces resPlace) :
    ComparedLeftSpine ext pg E eqs U safety Γ
      (denoteAt V b d tyPlace)
      (xsPlaces.map (denoteAt V b d))
      (ysPlaces.map (denoteAt V b d))
      (denoteAt V b d resPlace) := by
  induction h with
  | stop _ => exact .stop
  | enter hpiValid hopen _ hlift hxy _ ih =>
    rw [denoteAt_eq_forallE_of_openLayer hpiValid hopen]
    refine .enter (hlift _ _ hxy) ?_
    rwa [denoteAt_substBinder0_of_openLayer hpiValid hopen (by simp)]

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Zero-materialization `Place` constant-head congruence over **any** backing
`V : Backing exprSyntax B Node` (including `flatTableBacking`), walking
`openLayer` + `substBinder0` + `Check.Lift` across all parameters and fields at
exact level vector `ls` over arbitrary ambient `Γ : List LocalDecl`. -/
theorem place_left_spine_const_congr {d : Nat} {c : Name} {ci : ConstInfo} {ls : List VLevel}
    {tyPlace resPlace : Place Node ExprHead} {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (hlk : E.lookup c = some ci)
    (hallow : constAllowed safety ci)
    (hlwf : ci.type.LevelWF ci.uvars)
    (hlen : ls.length = ci.uvars)
    (hls : ∀ l ∈ ls, l.WF U)
    (hty : denoteAt V b d tyPlace = ci.type.instL ls)
    (hcmp : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d tyPlace xsPlaces ysPlaces resPlace) :
    TypedDefEq ext pg E eqs U safety Γ
      ((Expr.const c ls).appN (xsPlaces.map (denoteAt V b d)))
      ((Expr.const c ls).appN (ysPlaces.map (denoteAt V b d)))
      (denoteAt V b d resPlace) :=
  left_spine_const_congr hlk hallow hlwf hlen hls (hty ▸ hcmp.toComparedLeftSpine)

/-- **Regime A (Typed Left Spine ONLY, NO `FormedTelescope`):**
Convenience wrapper of `place_left_spine_const_congr` for a closed declaration
type stored as `.clos tyNode [] orig` at an arbitrary closure origin `orig : Nat`. -/
theorem place_left_spine_const_congr_clos {d orig : Nat} {c : Name} {ci : ConstInfo}
    {ls : List VLevel} {tyNode : Node} {resPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (closed : EnvClosed E eqs)
    (hlk : E.lookup c = some ci)
    (hallow : constAllowed safety ci)
    (hlwf : ci.type.LevelWF ci.uvars)
    (hlen : ls.length = ci.uvars)
    (hls : ∀ l ∈ ls, l.WF U)
    (htyNode : V.denoteNode b tyNode = ci.type.instL ls)
    (hcmp : PlaceComparedLeftSpine V b ext pg E eqs U safety Γ d
      (.clos tyNode [] orig) xsPlaces ysPlaces resPlace) :
    TypedDefEq ext pg E eqs U safety Γ
      ((Expr.const c ls).appN (xsPlaces.map (denoteAt V b d)))
      ((Expr.const c ls).appN (ysPlaces.map (denoteAt V b d)))
      (denoteAt V b d resPlace) := by
  have hty : denoteAt V b d (.clos tyNode [] orig) = ci.type.instL ls := by
    have hcl : (ci.type.instL ls).ClosedN 0 := (closed.type_closed hlk).instL ls
    simpa only [List.map_nil, Expr.substAll_nil, Expr.liftN_zero] using
      denoteAt_clos_eq_substAll_zero (V := V) (b := b) (d := d) (orig := orig)
        (argPlaces := []) hcl rfl htyNode
  exact place_left_spine_const_congr hlk hallow hlwf hlen hls hty hcmp

end PlaceComparedLeftSpineLemmas

end SectionA_LeftSpineOnly

/-! ============================================================================
# Section B — Mixed Direction & Right-Opened Domain Transport
# (EXPLICIT `FormedTelescope` REQUIRED)

Every theorem in this section explicitly requires `FormedTelescope`
(`Mettapedia.Machines.Places.TelescopeFormation.FormedTelescope`) together with
`EnvClosed E eqs` and `ext = true → ProjGuardStable pg ls`.

Every proof uses ONLY `lamDF`, `appDF`, `beta`, `symm`, `trans`, `defeqDF`, and
`TelescopeFormation` weakening/substitution — ZERO K-rule, ZERO quotients, ZERO
proof erasure, ZERO unique-typing assumption, and ZERO typing inversion — and
holds for arbitrary `Γ : List LocalDecl` (including `.ldecl` local definitions),
arbitrary closure origins `origL origR : Nat`, and arbitrary
`(ext, pg, E, eqs, U, safety)`.
============================================================================ -/

section SectionB_MixedDirectionWithFormedTelescope

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U U' : Nat} {safety : DefinitionSafety}

/-- **Regime B (`FormedTelescope` weakening into arbitrary `Γ`):**
Weakens a declaration-level `FormedTelescope` (over base context `[]`) into an
arbitrary ambient context `Γ : List LocalDecl` (including `.ldecl` local
definitions) via `TypedDefEq.weak_append_right`. -/
theorem formedTelescope_weak_nil (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    (Γ : List LocalDecl) :
    FormedTelescope ext pg E eqs U safety Γ doms lvls where
  length_eq := formed.length_eq
  binder_formed := fun k hk => by
    have hdom : TypedDefEq ext pg E eqs U safety (telescopePrefixCtx doms k)
        doms[k] doms[k] (.sort (lvls[k]'(formed.length_eq ▸ hk))) := by
      simpa using formed.binder_formed k hk
    exact TypedDefEq.weak_append_right closed (formed.ctxClosed_nil closed (Nat.le_of_lt hk))
      hdom Γ

/-- **Regime B (`FormedTelescope`-backed domain abstraction over arbitrary `Γ`):**
Generalizes `FieldTransport.DomainFn` to concrete `(ext, pg, E, eqs, U, safety)`
and arbitrary `Γ : List LocalDecl` (including `.ldecl` local definitions).

`LocalDomainFn ... Γ s n u f T` packages the `n`-th binder domain (of sort `u`)
of a literal Π-telescope `s` as an `n`-ary λ-abstraction `f : T`. Applying
`lamDF`, `appDF`, and `beta` to `f` relates left-opened and right-opened domains
with zero typing inversion, zero unique typing, zero K, zero quotients, and zero
proof erasure. -/
inductive LocalDomainFn
    (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Nat → VLevel → Expr → Expr → Prop where
  | here {Γ : List LocalDecl} {a b : Expr} {u : VLevel} :
      TypedDefEq ext pg E eqs U safety Γ a a (.sort u) →
      LocalDomainFn ext pg E eqs U safety Γ (.forallE a b) 0 u a (.sort u)
  | next {Γ : List LocalDecl} {a b f T : Expr} {n : Nat} {l u : VLevel} :
      TypedDefEq ext pg E eqs U safety Γ a a (.sort l) →
      LocalDomainFn ext pg E eqs U safety (.cdecl a :: Γ) b n u f T →
      LocalDomainFn ext pg E eqs U safety Γ (.forallE a b) (n + 1) u (.lam a f) (.forallE a T)

namespace LocalDomainFn

/-- Build `LocalDomainFn` over any base context `Δ₀` directly from
`FormedTelescope ... Δ₀ doms lvls`. -/
theorem of_formedTelescope_over
    {Δ₀ : List LocalDecl} {doms : List Expr} {lvls : List VLevel} {k : Nat}
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls)
    (hk : k < doms.length) (B : Expr) :
    ∃ f T, LocalDomainFn ext pg E eqs U safety Δ₀ (Expr.forallTel doms B) k
      (lvls[k]'(formed.length_eq ▸ hk)) f T := by
  induction doms generalizing Δ₀ lvls k with
  | nil => cases hk
  | cons A ds ih =>
    cases lvls with
    | nil => cases formed.length_eq
    | cons l ls =>
      have hA : TypedDefEq ext pg E eqs U safety Δ₀ A A (.sort l) := by
        simpa using formed.binder_formed 0 (Nat.succ_pos _)
      cases k with
      | zero =>
        exact ⟨A, .sort l, .here hA⟩
      | succ j =>
        have hj : j < ds.length := Nat.lt_of_succ_lt_succ hk
        have hrest : FormedTelescope ext pg E eqs U safety (.cdecl A :: Δ₀) ds ls :=
          { length_eq := Nat.succ.inj formed.length_eq
            binder_formed := fun m hm => by
              have hstep := formed.binder_formed (m + 1) (Nat.succ_lt_succ hm)
              simpa only [telescopePrefixCtx_cons_succ, List.append_assoc,
                List.singleton_append, List.getElem_cons_succ] using hstep }
        obtain ⟨f, T, hfn⟩ := ih hrest hj
        exact ⟨.lam A f, .forallE A T, .next hA hfn⟩

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Build `LocalDomainFn` for any binder index `k < doms.length` of a universe-specialized
declaration telescope `(Expr.forallTel doms B).instL ls` in an **arbitrary**
ambient context `Γ : List LocalDecl` (including `.ldecl` local definitions), using
`FormedTelescope.instL` + `TypedDefEq.weak_append_right`. -/
theorem of_formedTelescope
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {k : Nat} (hk : k < doms.length) (Γ : List LocalDecl) (B : Expr) :
    ∃ f T, LocalDomainFn ext pg E eqs U' safety Γ ((Expr.forallTel doms B).instL ls) k
      ((lvls[k]'(formed.length_eq ▸ hk)).inst ls) f T := by
  have hinst : FormedTelescope ext pg E eqs U' safety []
      (doms.map (·.instL ls)) (lvls.map (VLevel.inst ls)) := by
    simpa using formed.instL hls hpg
  have hweak : FormedTelescope ext pg E eqs U' safety Γ
      (doms.map (·.instL ls)) (lvls.map (VLevel.inst ls)) :=
    formedTelescope_weak_nil closed hinst Γ
  obtain ⟨f, T, hfn⟩ := of_formedTelescope_over hweak (by simpa using hk) (B.instL ls)
  rw [← Expr.instL_forallTel] at hfn
  refine ⟨f, T, ?_⟩
  simpa only [List.getElem_map] using hfn

/-- The abstracted domain function `f` is well-typed at `T` (pure `lamDF`). -/
theorem typed {Γ : List LocalDecl} {s f T : Expr} {n : Nat} {u : VLevel}
    (fn : LocalDomainFn ext pg E eqs U safety Γ s n u f T) :
    TypedDefEq ext pg E eqs U safety Γ f f T := by
  induction fn with
  | here h => exact h
  | next hA _ ih => exact .lamDF hA ih

/-- Substituting a typed argument into `LocalDomainFn` preserves `LocalDomainFn`. -/
theorem plug (closed : EnvClosed E eqs)
    {Γ Δ Ξ : List LocalDecl} {v a s f T : Expr} {k n : Nat} {u : VLevel}
    (arg : TypedDefEq ext pg E eqs U safety Γ v v a)
    (fn : LocalDomainFn ext pg E eqs U safety Δ s n u f T)
    (I : InstCtx Γ (.cdecl a) v k Δ Ξ) :
    LocalDomainFn ext pg E eqs U safety Ξ (s.inst v k) n u (f.inst v k) (T.inst v k) := by
  induction fn generalizing Ξ k with
  | here h => exact .here (h.instN closed (d₀ := .cdecl a) arg I)
  | next hA _ ih =>
    exact .next (hA.instN closed (d₀ := .cdecl a) arg I) (ih I.succ)

/-- Congruent head functions applied to a `ComparedLeftSpine` pair `(xs, ys)` of
length `n` agree at `Sort u` (pure `appDF` + `plug`). -/
theorem congr (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {s f g w T t : Expr} {xs ys : List Expr} {n : Nat} {u : VLevel}
    (fn : LocalDomainFn ext pg E eqs U safety Γ s n u f T)
    (paired : ComparedLeftSpine ext pg E eqs U safety Γ s xs ys t)
    (width : xs.length = n)
    (head : TypedDefEq ext pg E eqs U safety Γ g w T) :
    TypedDefEq ext pg E eqs U safety Γ (g.appN xs) (w.appN ys) (.sort u) := by
  induction paired generalizing f g w n T with
  | stop =>
    subst n
    cases fn
    exact head
  | enter hxy _ ih =>
    subst n
    cases fn with
    | next _ rest =>
      have here := rest.plug closed (.trans hxy (.symm hxy)) .zero
      rw [Expr.appN_cons, Expr.appN_cons]
      exact ih here rfl (.appDF head hxy)

/-- Beta-reducing `f.appN xs` along a diagonal spine recovers the opened domain `a`
at `Sort u` (pure `beta` + `congr` + `trans`, zero typing inversion). -/
theorem beta (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {s f T a b : Expr} {xs : List Expr} {n : Nat} {u : VLevel}
    (fn : LocalDomainFn ext pg E eqs U safety Γ s n u f T)
    (diag : ComparedLeftSpine ext pg E eqs U safety Γ s xs xs (.forallE a b))
    (width : xs.length = n) :
    TypedDefEq ext pg E eqs U safety Γ (f.appN xs) a (.sort u) := by
  induction xs generalizing s f T n with
  | nil =>
    cases diag
    subst n
    cases fn with
    | here h => exact h
  | cons v xs ih =>
    subst n
    cases diag with
    | @enter A _ _ _ _ _ _ typed tail =>
      cases fn with
      | @next _ _ _ body C _ _ _ _ next =>
        have here := next.plug closed typed .zero
        have hbeta : TypedDefEq ext pg E eqs U safety Γ
            (.app (.lam A body) v) (body.inst v) (C.inst v) :=
          .beta next.typed typed
        have middle := here.congr closed tail rfl hbeta
        have finish := ih here tail rfl
        rw [Expr.appN_cons]
        exact .trans middle finish

/-- Compare the left-opened domain `a` and right-opened domain `A` at `Sort u`
given a `LocalDomainFn`, a left-aligned comparison `paired`, and right-side
diagonal spine typing `right`. -/
theorem domains (closed : EnvClosed E eqs)
    {Γ : List LocalDecl} {s f T a b A B : Expr} {xs ys : List Expr} {n : Nat} {u : VLevel}
    (fn : LocalDomainFn ext pg E eqs U safety Γ s n u f T)
    (paired : ComparedLeftSpine ext pg E eqs U safety Γ s xs ys (.forallE a b))
    (right : ComparedLeftSpine ext pg E eqs U safety Γ s ys ys (.forallE A B))
    (width : xs.length = n) :
    TypedDefEq ext pg E eqs U safety Γ a A (.sort u) := by
  have left := fn.beta closed paired.left_diag width
  have middle := fn.congr closed paired width fn.typed
  have finish := fn.beta closed right (paired.length_eq.symm.trans width)
  exact .trans (.symm left) (.trans middle finish)

end LocalDomainFn

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Under an explicit `FormedTelescope`, a left-aligned comparison `ComparedLeftSpine`
on `(xs, ys)` automatically induces right-side diagonal spine typing on `(ys, ys)`,
over an arbitrary ambient context `Γ : List LocalDecl` (including `.ldecl`s).

Uses only `LocalDomainFn.domains`, `defeqDF`, `symm`, and `trans` — zero K,
zero quotients, zero proof erasure, zero unique typing. -/
theorem ComparedLeftSpine.right_diag_of_formedTelescope
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {xs ys : List Expr} {resTy : Expr}
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy)
    (hlen : xs.length ≤ doms.length) :
    ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) ys ys
      (((Expr.forallTel (doms.drop ys.length) B).instL ls).substAll ys.reverse 0) := by
  induction xs using list_snoc_ind generalizing ys resTy with
  | hnil =>
    obtain ⟨rfl, _⟩ := paired.nil_left
    simpa only [List.length_nil, List.drop_zero, List.reverse_nil, Expr.substAll_nil,
      Expr.liftN_zero] using ComparedLeftSpine.stop
  | hsnoc xs' x ih =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys', y, rfl⟩
    · have hlenEq := paired.length_eq
      simp at hlenEq
    · rw [List.concat_eq_append] at paired ⊢
      have hlenPref : xs'.length = ys'.length := by
        have hlenEq := paired.length_eq
        simp at hlenEq
        exact hlenEq
      have hlt : xs'.length < doms.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      obtain ⟨midTy, hpref, hlast⟩ := paired.split_append hlenPref
      have hmid : midTy =
          ((Expr.forallTel (doms.drop xs'.length) B).instL ls).substAll xs'.reverse 0 :=
        hpref.resTy_forallTel_instL (Nat.le_of_lt hlt)
      rw [List.drop_eq_getElem_cons hlt, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hmid
      rw [hmid] at hpref hlast
      cases hlast with
      | enter hxy hstop =>
        obtain ⟨_, _⟩ := hstop.nil_left
        have hrightPref := ih hpref (Nat.le_of_lt hlt)
        rw [← hlenPref, List.drop_eq_getElem_cons hlt, Expr.forallTel_cons,
          Expr.instL, Expr.substAll] at hrightPref
        obtain ⟨f, T, fn⟩ :=
          LocalDomainFn.of_formedTelescope closed formed hls hpg hlt Γ B
        have hdom := fn.domains closed hpref hrightPref rfl
        have hy : TypedDefEq ext pg E eqs U' safety Γ y y
            ((doms[xs'.length].instL ls).substAll ys'.reverse 0) :=
          .defeqDF hdom (.trans (.symm hxy) hxy)
        have hsnoc := hrightPref.snoc hy
        rw [← Expr.substAll_cons] at hsnoc
        have hlenY : (ys' ++ [y]).length = xs'.length + 1 := by simp [hlenPref]
        simpa only [hlenY, List.reverse_append, List.reverse_singleton, List.singleton_append]
          using hsnoc

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Derives right-side `GeneralFilling` for `ys.reverse` directly from `FormedTelescope`
and a left-aligned comparison `ComparedLeftSpine` on `(xs, ys)`. -/
theorem ComparedLeftSpine.toGeneralFilling_right_of_formedTelescope
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {xs ys : List Expr} {resTy : Expr}
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy)
    (hlen : xs.length ≤ doms.length) :
    GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms ys.length).map (·.instL ls)) ys.reverse := by
  have hright := paired.right_diag_of_formedTelescope closed formed hls hpg hlen
  rw [Expr.instL_forallTel] at hright
  have hfill := hright.toGeneralFilling_left (by rw [List.length_map, ← paired.length_eq]; exact hlen)
  simpa only [telescopePrefix_map] using hfill

/-! ### Section B.1 — Mixed-Direction Domain Congruence (`Expr` level, EXPLICIT `FormedTelescope`) -/

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Main mixed-direction domain-congruence theorem: given explicit `FormedTelescope`,
`EnvClosed`, `ext = true → ProjGuardStable pg ls`, and a left-aligned prefix
comparison `ComparedLeftSpine` of length `k < doms.length` over arbitrary ambient
`Γ : List LocalDecl` (including `.ldecl` local definitions), the left-opened and
right-opened `k`-th domains are definitionally equal at `Sort (lvls[k].inst ls)`.

Right-side diagonal typing is derived automatically from `FormedTelescope` via
`ComparedLeftSpine.right_diag_of_formedTelescope`. -/
theorem mixed_domain_congr_of_formedTelescope
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {k : Nat} (hk : k < doms.length)
    {xs ys : List Expr} {resTy : Expr}
    (hxlen : xs.length = k)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy) :
    TypedDefEq ext pg E eqs U' safety Γ
      ((doms[k].instL ls).substAll xs.reverse 0)
      ((doms[k].instL ls).substAll ys.reverse 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst ls)) := by
  have hle : xs.length ≤ doms.length := hxlen ▸ Nat.le_of_lt hk
  have hright := paired.right_diag_of_formedTelescope closed formed hls hpg hle
  have hresL := paired.resTy_forallTel_instL hle
  rw [hxlen, List.drop_eq_getElem_cons hk, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hresL
  rw [hresL] at paired
  have hylen : ys.length = k := paired.length_eq.symm.trans hxlen
  rw [hylen, List.drop_eq_getElem_cons hk, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hright
  obtain ⟨f, T, fn⟩ := LocalDomainFn.of_formedTelescope closed formed hls hpg hk Γ B
  exact fn.domains closed paired hright hxlen

/-- Unconditional `pg = .strictNeverZero` corollary of
`mixed_domain_congr_of_formedTelescope`. -/
theorem mixed_domain_congr_of_formedTelescope_strict
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext .strictNeverZero E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    {Γ : List LocalDecl} {k : Nat} (hk : k < doms.length)
    {xs ys : List Expr} {resTy : Expr}
    (hxlen : xs.length = k)
    (paired : ComparedLeftSpine ext .strictNeverZero E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy) :
    TypedDefEq ext .strictNeverZero E eqs U' safety Γ
      ((doms[k].instL ls).substAll xs.reverse 0)
      ((doms[k].instL ls).substAll ys.reverse 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst ls)) :=
  mixed_domain_congr_of_formedTelescope closed formed hls
    (fun _ => projGuardStable_strict ls) hk hxlen paired

/-- Unconditional `ext = false` (core judgment) corollary of
`mixed_domain_congr_of_formedTelescope`. -/
theorem mixed_domain_congr_of_formedTelescope_core
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope false pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    {Γ : List LocalDecl} {k : Nat} (hk : k < doms.length)
    {xs ys : List Expr} {resTy : Expr}
    (hxlen : xs.length = k)
    (paired : ComparedLeftSpine false pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy) :
    TypedDefEq false pg E eqs U' safety Γ
      ((doms[k].instL ls).substAll xs.reverse 0)
      ((doms[k].instL ls).substAll ys.reverse 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst ls)) :=
  mixed_domain_congr_of_formedTelescope closed formed hls
    (fun h => absurd h (by decide)) hk hxlen paired

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Single-shot variant when the caller already holds a right-side `GeneralFilling`
for `ys.reverse` (avoiding the inductive prefix pass over `0 .. k-1`). -/
theorem mixed_domain_congr_of_filling
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {k : Nat} (hk : k < doms.length)
    {xs ys : List Expr} {resTy : Expr}
    (hxlen : xs.length = k)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy)
    (rightFill : GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL ls)) ys.reverse) :
    TypedDefEq ext pg E eqs U' safety Γ
      ((doms[k].instL ls).substAll xs.reverse 0)
      ((doms[k].instL ls).substAll ys.reverse 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst ls)) := by
  have hylen : ys.length = k := paired.length_eq.symm.trans hxlen
  have hfill' : GeneralFilling ext pg E eqs U' safety Γ
      (telescopePrefix (doms.map (·.instL ls)) ys.length) ys.reverse := by
    simpa only [hylen, telescopePrefix_map] using rightFill
  have hright := generalFilling_toComparedLeftSpine hfill' (B := B.instL ls)
    (by rw [List.length_map, hylen]; exact Nat.le_of_lt hk)
  rw [← Expr.instL_forallTel, hylen, ← List.map_drop, ← Expr.instL_forallTel,
    List.drop_eq_getElem_cons hk, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hright
  have hresL := paired.resTy_forallTel_instL (hxlen ▸ Nat.le_of_lt hk)
  rw [hxlen, List.drop_eq_getElem_cons hk, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hresL
  rw [hresL] at paired
  obtain ⟨f, T, fn⟩ := LocalDomainFn.of_formedTelescope closed formed hls hpg hk Γ B
  exact fn.domains closed paired hright hxlen

/-! ### Section B.2 — Backing-Generic `Place` Mixed-Direction Transport (EXPLICIT `FormedTelescope`) -/

section PlaceMixedDirection

variable {Bk Node : Type} {V : Backing exprSyntax Bk Node} {b : Bk}

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Over **any** `Backing exprSyntax Bk Node` (including `exprBacking` and
`flatTableBacking`) and **arbitrary** closure origins `origL origR : Nat`,
delivers the sort-typed domain equality AND **both** directions of `Check.Lift`
between the left-opened domain closure `.clos domNode xsEnv origL` and the
right-opened domain closure `.clos domNode ysEnv origR`.

Here `xsEnv` and `ysEnv` are newest-first closure environments matching
`Place.clos`, so their reverses `(xsEnv.map (denoteAt V b d)).reverse` and
`(ysEnv.map (denoteAt V b d)).reverse` are outermost-first application spines. -/
theorem place_mixed_domain_lift
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {d origL origR k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL ls)
    {xsEnv ysEnv : List (Place Node ExprHead)} {resTy : Expr}
    (hlenL : xsEnv.length = k)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      (xsEnv.map (denoteAt V b d)).reverse
      (ysEnv.map (denoteAt V b d)).reverse
      resTy) :
    TypedDefEq ext pg E eqs U' safety Γ
      (denoteAt V b d (.clos domNode xsEnv origL))
      (denoteAt V b d (.clos domNode ysEnv origR))
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst ls)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (denoteAt V b d (.clos domNode xsEnv origL))
      (denoteAt V b d (.clos domNode ysEnv origR)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (denoteAt V b d (.clos domNode ysEnv origR))
      (denoteAt V b d (.clos domNode xsEnv origL)) := by
  have hcl : (doms[k].instL ls).ClosedN k := (formed.domClosedN_nil closed hk).instL ls
  have hlenR : ysEnv.length = k := by
    have hEq := paired.length_eq
    simp only [List.length_reverse, List.length_map] at hEq
    exact hEq.symm.trans hlenL
  have hdeq : TypedDefEq ext pg E eqs U' safety Γ
      ((doms[k].instL ls).substAll (xsEnv.map (denoteAt V b d)) 0)
      ((doms[k].instL ls).substAll (ysEnv.map (denoteAt V b d)) 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst ls)) := by
    have h := mixed_domain_congr_of_formedTelescope closed formed hls hpg hk
      (by simp [hlenL]) paired
    simpa only [List.reverse_reverse] using h
  rw [← denoteAt_clos_eq_substAll_zero (V := V) (b := b) (d := d) (orig := origL) hcl hlenL hdomNode,
      ← denoteAt_clos_eq_substAll_zero (V := V) (b := b) (d := d) (orig := origR) hcl hlenR hdomNode]
    at hdeq
  exact ⟨hdeq, Check.Lift.of_sort hdeq, Check.Lift.of_sort (.symm hdeq)⟩

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
`PlaceComparedLeftSpine` front-end for `place_mixed_domain_lift`, taking
outermost-first `xsPlaces ysPlaces` and delivering both directions of `Check.Lift`
on `.clos domNode xsPlaces.reverse origL` and `.clos domNode ysPlaces.reverse origR`. -/
theorem place_mixed_domain_lift_of_placeSpine
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {d origL origR k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL ls)
    {tyPlace resPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (hty : denoteAt V b d tyPlace = (Expr.forallTel doms B).instL ls)
    (hlenL : xsPlaces.length = k)
    (paired : PlaceComparedLeftSpine V b ext pg E eqs U' safety Γ d
      tyPlace xsPlaces ysPlaces resPlace) :
    TypedDefEq ext pg E eqs U' safety Γ
      (denoteAt V b d (.clos domNode xsPlaces.reverse origL))
      (denoteAt V b d (.clos domNode ysPlaces.reverse origR))
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst ls)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (denoteAt V b d (.clos domNode xsPlaces.reverse origL))
      (denoteAt V b d (.clos domNode ysPlaces.reverse origR)) ∧
    Check.Lift ext pg E eqs U' safety Γ
      (denoteAt V b d (.clos domNode ysPlaces.reverse origR))
      (denoteAt V b d (.clos domNode xsPlaces.reverse origL)) := by
  have hcmp : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      ((xsPlaces.reverse).map (denoteAt V b d)).reverse
      ((ysPlaces.reverse).map (denoteAt V b d)).reverse
      (denoteAt V b d resPlace) := by
    simpa only [List.map_reverse, List.reverse_reverse, hty] using paired.toComparedLeftSpine
  exact place_mixed_domain_lift closed formed hls hpg hk hdomNode (by simpa using hlenL) hcmp

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED, explicit two-stage cast order):**
Given a flipped argument comparison `Γ ⊢ y_k ≡ x_k : T_k` together with an input
directional cast `hCastIn : Check.Lift Γ T_k D_k[ys]` into the **right-opened**
domain `D_k[ys]`, executes the exact two-stage cast order:
1. Cast `T_k ⟶ D_k[ys]` (`hCastIn`), then `D_k[ys] ⟶ D_k[xs]` (`hRL` from
   `place_mixed_domain_lift`, backed by `FormedTelescope`), composed via `Check.Lift.trans`;
2. Flip via `TypedDefEq.symm` to `Γ ⊢ x_k ≡ y_k : D_k[xs]`;
3. Advance `ComparedLeftSpine` from length `k` to `k + 1` with left argument `x_k`. -/
theorem place_mixed_arg_cast_flip_symm
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {d origL origR k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL ls)
    {xsEnv ysEnv : List (Place Node ExprHead)} {resTy T xk yk : Expr}
    (hlenL : xsEnv.length = k)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      (xsEnv.map (denoteAt V b d)).reverse
      (ysEnv.map (denoteAt V b d)).reverse
      resTy)
    (hCastIn : Check.Lift ext pg E eqs U' safety Γ T
      (denoteAt V b d (.clos domNode ysEnv origR)))
    (hyx_inferred : TypedDefEq ext pg E eqs U' safety Γ yk xk T) :
    TypedDefEq ext pg E eqs U' safety Γ xk yk
      (denoteAt V b d (.clos domNode xsEnv origL)) ∧
    ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      ((xsEnv.map (denoteAt V b d)).reverse ++ [xk])
      ((ysEnv.map (denoteAt V b d)).reverse ++ [yk])
      (((Expr.forallTel (doms.drop (k + 1)) B).instL ls).substAll
        (xk :: xsEnv.map (denoteAt V b d)) 0) := by
  have hlifts :=
    place_mixed_domain_lift (V := V) (b := b) (origL := origL) (origR := origR) (B := B)
      closed formed hls hpg hk hdomNode hlenL paired
  have hRL := hlifts.2.2
  have hxy_place : TypedDefEq ext pg E eqs U' safety Γ xk yk
      (denoteAt V b d (.clos domNode xsEnv origL)) :=
    .symm ((hCastIn.trans hRL) yk xk hyx_inferred)
  have hcl : (doms[k].instL ls).ClosedN k := (formed.domClosedN_nil closed hk).instL ls
  have hxy_expr : TypedDefEq ext pg E eqs U' safety Γ xk yk
      ((doms[k].instL ls).substAll (xsEnv.map (denoteAt V b d)) 0) := by
    rwa [denoteAt_clos_eq_substAll_zero (V := V) (b := b) (d := d) (orig := origL)
      hcl hlenL hdomNode] at hxy_place
  have hresL := paired.resTy_forallTel_instL (by simp [hlenL, Nat.le_of_lt hk])
  simp only [List.length_reverse, List.length_map, hlenL, List.reverse_reverse] at hresL
  rw [List.drop_eq_getElem_cons hk, Expr.forallTel_cons, Expr.instL, Expr.substAll] at hresL
  rw [hresL] at paired
  have hsnoc := paired.snoc hxy_expr
  rw [← Expr.substAll_cons] at hsnoc
  exact ⟨hxy_place, hsnoc⟩

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Mixed-direction flipped argument transport on `Place`s: specialization of
`place_mixed_arg_cast_flip_symm` when `Γ ⊢ y_k ≡ x_k : ⟦.clos domNode ysEnv origR⟧`
is already typed in the **right-opened** domain `D_k[ys]`. -/
theorem place_mixed_arg_flip_symm
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {d origL origR k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL ls)
    {xsEnv ysEnv : List (Place Node ExprHead)} {resTy xk yk : Expr}
    (hlenL : xsEnv.length = k)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      (xsEnv.map (denoteAt V b d)).reverse
      (ysEnv.map (denoteAt V b d)).reverse
      resTy)
    (hyx_right : TypedDefEq ext pg E eqs U' safety Γ yk xk
      (denoteAt V b d (.clos domNode ysEnv origR))) :
    TypedDefEq ext pg E eqs U' safety Γ xk yk
      (denoteAt V b d (.clos domNode xsEnv origL)) ∧
    ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      ((xsEnv.map (denoteAt V b d)).reverse ++ [xk])
      ((ysEnv.map (denoteAt V b d)).reverse ++ [yk])
      (((Expr.forallTel (doms.drop (k + 1)) B).instL ls).substAll
        (xk :: xsEnv.map (denoteAt V b d)) 0) :=
  place_mixed_arg_cast_flip_symm (V := V) (b := b) (origL := origL) (origR := origR) (B := B)
    closed formed hls hpg hk hdomNode hlenL paired (Check.Lift.refl _) hyx_right

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Non-flipped mixed-direction argument transport on `Place`s: given
`Γ ⊢ x_k ≡ y_k : ⟦.clos domNode ysEnv origR⟧` proved in the right-opened domain
`D_k[ys]`, transports it via `place_mixed_domain_lift` into `D_k[xs]` and advances
`ComparedLeftSpine` from length `k` to `k + 1`. -/
theorem place_mixed_arg_right_dom
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {d origL origR k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL ls)
    {xsEnv ysEnv : List (Place Node ExprHead)} {resTy xk yk : Expr}
    (hlenL : xsEnv.length = k)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      (xsEnv.map (denoteAt V b d)).reverse
      (ysEnv.map (denoteAt V b d)).reverse
      resTy)
    (hxy_right : TypedDefEq ext pg E eqs U' safety Γ xk yk
      (denoteAt V b d (.clos domNode ysEnv origR))) :
    TypedDefEq ext pg E eqs U' safety Γ xk yk
      (denoteAt V b d (.clos domNode xsEnv origL)) ∧
    ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls)
      ((xsEnv.map (denoteAt V b d)).reverse ++ [xk])
      ((ysEnv.map (denoteAt V b d)).reverse ++ [yk])
      (((Expr.forallTel (doms.drop (k + 1)) B).instL ls).substAll
        (xk :: xsEnv.map (denoteAt V b d)) 0) :=
  place_mixed_arg_flip_symm (V := V) (b := b) (origL := origL) (origR := origR) (B := B)
    closed formed hls hpg hk hdomNode hlenL paired (.symm hxy_right)

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Zero-materialization `PlaceComparedLeftSpine` step using a flipped comparison
proved in the right-opened domain `.clos domNode ysPlaces.reverse origR`,
advancing the codomain closure in O(1) via `substBinder0 xkPlace codPlace`. -/
theorem place_mixed_arg_flip_symm_placeSpine
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {d origL origR k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL ls)
    {tyPlace piPlace codPlace xkPlace ykPlace : Place Node ExprHead}
    {xsPlaces ysPlaces : List (Place Node ExprHead)}
    (hty : denoteAt V b d tyPlace = (Expr.forallTel doms B).instL ls)
    (hlenL : xsPlaces.length = k)
    (paired : PlaceComparedLeftSpine V b ext pg E eqs U' safety Γ d
      tyPlace xsPlaces ysPlaces piPlace)
    (hopen : openLayer V b d piPlace =
      .op .forallE [(0, .clos domNode xsPlaces.reverse origL), (1, codPlace)])
    (hxkValid : xkPlace.Valid exprSyntax d)
    (hyx_right : TypedDefEq ext pg E eqs U' safety Γ
      (denoteAt V b d ykPlace) (denoteAt V b d xkPlace)
      (denoteAt V b d (.clos domNode ysPlaces.reverse origR))) :
    PlaceComparedLeftSpine V b ext pg E eqs U' safety Γ d
      tyPlace (xsPlaces ++ [xkPlace]) (ysPlaces ++ [ykPlace])
      (substBinder0 xkPlace codPlace) := by
  have hlifts :=
    place_mixed_domain_lift_of_placeSpine (V := V) (b := b) (origL := origL) (origR := origR)
      (B := B) closed formed hls hpg hk hdomNode hty hlenL paired
  exact paired.snoc hopen hxkValid (Check.Lift.refl _) (.symm (hlifts.2.2 _ _ hyx_right))

end PlaceMixedDirection

/-! ### Section B.3 — Return-Type Congruence & Flip to Right-Opened Type (EXPLICIT `FormedTelescope`) -/

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
When the return type `B` is also formed over the full telescope context
`telescopePrefixCtx doms doms.length`, a fully saturated left-aligned spine
comparison `(xs, ys)` induces definitional equality between the left-opened and
right-opened return types `(B.instL ls).substAll xs.reverse 0` and
`(B.instL ls).substAll ys.reverse 0` at `Sort (uB.inst ls)`. -/
theorem mixed_result_type_congr_of_formedTelescope
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr} {uB : VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    (hB : TypedDefEq ext pg E eqs U safety (telescopePrefixCtx doms doms.length) B B (.sort uB))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {xs ys : List Expr} {resTy : Expr}
    (hxlen : xs.length = doms.length)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy) :
    TypedDefEq ext pg E eqs U' safety Γ
      ((B.instL ls).substAll xs.reverse 0)
      ((B.instL ls).substAll ys.reverse 0)
      (.sort (uB.inst ls)) := by
  have formedExt : FormedTelescope ext pg E eqs U safety [] (doms ++ [B]) (lvls ++ [uB]) :=
    formed.snoc (by simpa using hB)
  have hpaired' : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel (doms.map (·.instL ls)) (B.instL ls)).substAll [] 0) xs ys resTy := by
    simpa only [Expr.instL_forallTel, Expr.substAll_nil, Expr.liftN_zero] using paired
  have hchanged :=
    hpaired'.change_body_forallTel (B₂ := .forallE (B.instL ls) (.sort .zero))
      (by rw [List.length_map, hxlen]; exact Nat.le_refl _)
  have hchanged' : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel (doms ++ [B]) (.sort .zero)).instL ls) xs ys
      ((Expr.forallTel ((doms.map (·.instL ls)).drop xs.length)
        (.forallE (B.instL ls) (.sort .zero))).substAll (xs.reverse ++ []) 0) := by
    simpa only [Expr.forallTel_append, Expr.forallTel_cons, Expr.forallTel_nil,
      Expr.instL_forallTel, Expr.instL, VLevel.inst, Expr.substAll_nil, Expr.liftN_zero]
      using hchanged
  have hk : doms.length < (doms ++ [B]).length := by simp
  have hcongr :=
    mixed_domain_congr_of_formedTelescope closed formedExt hls hpg hk hxlen hchanged'
  have hdomEq : (doms ++ [B])[doms.length] = B := by simp
  have hlvlEq : (lvls ++ [uB])[doms.length]'(by simp [← formed.length_eq]) = uB := by
    simp [formed.length_eq]
  simpa only [hdomEq, hlvlEq] using hcongr

/-- Unconditional `pg = .strictNeverZero` corollary of
`mixed_result_type_congr_of_formedTelescope`. -/
theorem mixed_result_type_congr_of_formedTelescope_strict
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr} {uB : VLevel}
    (formed : FormedTelescope ext .strictNeverZero E eqs U safety [] doms lvls)
    (hB : TypedDefEq ext .strictNeverZero E eqs U safety
      (telescopePrefixCtx doms doms.length) B B (.sort uB))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    {Γ : List LocalDecl} {xs ys : List Expr} {resTy : Expr}
    (hxlen : xs.length = doms.length)
    (paired : ComparedLeftSpine ext .strictNeverZero E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy) :
    TypedDefEq ext .strictNeverZero E eqs U' safety Γ
      ((B.instL ls).substAll xs.reverse 0)
      ((B.instL ls).substAll ys.reverse 0)
      (.sort (uB.inst ls)) :=
  mixed_result_type_congr_of_formedTelescope closed formed hB hls
    (fun _ => projGuardStable_strict ls) hxlen paired

/-- Unconditional `ext = false` corollary of
`mixed_result_type_congr_of_formedTelescope`. -/
theorem mixed_result_type_congr_of_formedTelescope_core
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr} {uB : VLevel}
    (formed : FormedTelescope false pg E eqs U safety [] doms lvls)
    (hB : TypedDefEq false pg E eqs U safety
      (telescopePrefixCtx doms doms.length) B B (.sort uB))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    {Γ : List LocalDecl} {xs ys : List Expr} {resTy : Expr}
    (hxlen : xs.length = doms.length)
    (paired : ComparedLeftSpine false pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy) :
    TypedDefEq false pg E eqs U' safety Γ
      ((B.instL ls).substAll xs.reverse 0)
      ((B.instL ls).substAll ys.reverse 0)
      (.sort (uB.inst ls)) :=
  mixed_result_type_congr_of_formedTelescope closed formed hB hls
    (fun h => absurd h (by decide)) hxlen paired

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Flips a fully saturated spine comparison `Γ ⊢ f.appN xs ≡ f'.appN ys : B[xs]`
into the **right-opened** result type `Γ ⊢ f'.appN ys ≡ f.appN xs : B[ys]` via
`defeqDF` + `symm`. -/
theorem mixed_spine_symm_to_right_type
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel} {B : Expr} {uB : VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    (hB : TypedDefEq ext pg E eqs U safety (telescopePrefixCtx doms doms.length) B B (.sort uB))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    {Γ : List LocalDecl} {f f' resTy : Expr} {xs ys : List Expr}
    (hxlen : xs.length = doms.length)
    (hf : TypedDefEq ext pg E eqs U' safety Γ f f' ((Expr.forallTel doms B).instL ls))
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ
      ((Expr.forallTel doms B).instL ls) xs ys resTy) :
    TypedDefEq ext pg E eqs U' safety Γ
      (f'.appN ys) (f.appN xs) ((B.instL ls).substAll ys.reverse 0) := by
  have hres := paired.resTy_forallTel_instL (Nat.le_of_eq hxlen)
  simp only [hxlen, List.drop_length, Expr.forallTel_nil] at hres
  have happ : TypedDefEq ext pg E eqs U' safety Γ
      (f.appN xs) (f'.appN ys) ((B.instL ls).substAll xs.reverse 0) :=
    hres ▸ left_spine_appN_congr hf paired
  have hBcongr := mixed_result_type_congr_of_formedTelescope closed formed hB hls hpg hxlen paired
  exact .symm (.defeqDF hBcongr happ)

/-- **Regime B (EXPLICIT `FormedTelescope` REQUIRED):**
Constant-head specialization of `mixed_spine_symm_to_right_type`, flipping
`Γ ⊢ c.{ls} xs ≡ c.{ls} ys : B[xs]` to `Γ ⊢ c.{ls} ys ≡ c.{ls} xs : B[ys]`. -/
theorem mixed_const_spine_symm_to_right_type
    (closed : EnvClosed E eqs)
    {c : Name} {ci : ConstInfo} {doms : List Expr} {lvls : List VLevel}
    {B resTy : Expr} {uB : VLevel} {ls : List VLevel} {Γ : List LocalDecl}
    {xs ys : List Expr}
    (hlk : E.lookup c = some ci)
    (hty : ci.type = Expr.forallTel doms B)
    (hallow : constAllowed safety ci)
    (hlwf : ci.type.LevelWF ci.uvars)
    (hulen : ls.length = ci.uvars)
    (hls : ∀ l ∈ ls, l.WF U')
    (hpg : ext = true → ProjGuardStable pg ls)
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    (hB : TypedDefEq ext pg E eqs U safety (telescopePrefixCtx doms doms.length) B B (.sort uB))
    (hxlen : xs.length = doms.length)
    (paired : ComparedLeftSpine ext pg E eqs U' safety Γ (ci.type.instL ls) xs ys resTy) :
    TypedDefEq ext pg E eqs U' safety Γ
      ((Expr.const c ls).appN ys) ((Expr.const c ls).appN xs) ((B.instL ls).substAll ys.reverse 0) :=
  mixed_spine_symm_to_right_type closed formed hB hls hpg hxlen
    (hty ▸ .constDF hlk hallow hlwf hls hls hulen (forall₂_equiv_refl ls))
    (hty ▸ paired)

end SectionB_MixedDirectionWithFormedTelescope

/-! ============================================================================
# Section C — Concrete Positive & Negative Controls (`Controls`)
============================================================================ -/

namespace Controls

/-- Pure-data polymorphic 1-parameter inductive type `Box.{u} (A : Sort u) : Sort u`
with 2-argument constructor `Box.mk.{u} (A : Sort u) (x : A) : Box.{u} A`. -/
def kBox : Name := `Box
def kMkBox : Name := `Box.mk
def kMkBoxAlias : Name := `Box.mkAlias

/-- Binder domains of `Box.mk.{u} (A : Sort u) (x : A) : Box.{u} A`. -/
def boxDoms : List Expr :=
  [.sort (.param 0), .bvar 0]

/-- Binder sorts of `Box.mk.{u}`. -/
def boxLvls : List VLevel :=
  [.succ (.param 0), .param 0]

/-- Return type of `Box.mk.{u}` under its 2 binders: `Box.{u} A`. -/
def boxRet : Expr :=
  .app (.const kBox [.param 0]) (.bvar 1)

/-- Declared type of `Box.{u} : Sort u → Sort u`. -/
def boxTy : Expr :=
  .forallE (.sort (.param 0)) (.sort (.param 0))

/-- Declared type of `Box.mk.{u}` as a literal telescope. -/
def mkBoxTy : Expr :=
  Expr.forallTel boxDoms boxRet

def boxInfo : ConstInfo :=
  .inductInfo kBox 1 boxTy 1 0 0 [kBox] [kMkBox] false false false

def mkBoxInfo : ConstInfo :=
  .ctorInfo kMkBox 1 mkBoxTy kBox 0 1 1 false

/-- Transparent alias `def Box.mkAlias.{u} : (A : Sort u) → A → Box.{u} A := Box.mk.{u}`,
used in Negative Control 2 to demonstrate that distinct head constants still admit
`TypedDefEq` via `delta`. -/
def mkBoxAliasInfo : ConstInfo :=
  .defnInfo kMkBoxAlias 1 mkBoxTy (.const kMkBox [.param 0]) .safe

def boxEnv : Env :=
  (Env.empty.extend boxInfo).extend mkBoxInfo

def boxAliasEnv : Env :=
  boxEnv.extend mkBoxAliasInfo

theorem boxEnv_lookup_box : boxEnv.lookup kBox = some boxInfo := by
  simp [boxEnv, Env.extend, Env.empty, boxInfo, mkBoxInfo, ConstInfo.name, kBox, kMkBox]

theorem boxEnv_lookup_mkBox : boxEnv.lookup kMkBox = some mkBoxInfo := by
  simp [boxEnv, Env.extend, Env.empty, boxInfo, mkBoxInfo, ConstInfo.name, kBox, kMkBox]

theorem boxAliasEnv_lookup_mkBoxAlias : boxAliasEnv.lookup kMkBoxAlias = some mkBoxAliasInfo := by
  simp [boxAliasEnv, Env.extend, mkBoxAliasInfo, ConstInfo.name]

theorem boxAliasEnv_lookup_mkBox : boxAliasEnv.lookup kMkBox = some mkBoxInfo := by
  simp [boxAliasEnv, boxEnv, Env.extend, Env.empty, boxInfo, mkBoxInfo, mkBoxAliasInfo,
    ConstInfo.name, kBox, kMkBox, kMkBoxAlias]

theorem boxEnv_closed : EnvClosed boxEnv (fun _ => False) :=
  (envClosed_empty.extend (ci := boxInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := mkBoxInfo) ⟨trivial, ⟨by decide, ⟨trivial, by decide⟩⟩⟩ (fun _ h => by cases h)

theorem mkBoxInfo_allowed : constAllowed .safe mkBoxInfo :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem boxInfo_allowed : constAllowed .safe boxInfo :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem mkBoxAliasInfo_allowed : constAllowed .safe mkBoxAliasInfo :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Ambient `.ldecl` context `let L : Type := Prop` (`d = 1`). -/
def letPropCtx : List LocalDecl :=
  [.ldecl (.sort (.succ .zero)) (.sort .zero)]

/-- Ambient `.cdecl`-only context `L : Type` (`d = 1`): identical binder type
to `letPropCtx`, with no local definition. -/
def cdeclTypeCtx : List LocalDecl :=
  [.cdecl (.sort (.succ .zero))]

/-- Flat `Array` DAG table storing the specialized `Box.mk.{1}` signature and
pure-data arguments:
* `0`: `bvar 0` (also `boxDoms[1].instL [1]`)
* `1`: `bvar 1`
* `2`: `Sort 0` (`Prop`)
* `3`: `Sort 1` (`Type`)
* `4`: `Box.{1}`
* `5`: `Box.{1} (bvar 1)` (`boxRet.instL [1]`)
* `6`: `(x : bvar 0) → Box.{1} (bvar 1)`
* `7`: `(A : Sort 1) → (x : A) → Box.{1} A` (`mkBoxTy.instL [1]`)
* `8`: `bvar 0 → bvar 1` (`L → L` at `d = 1`)
* `9`: `Prop → Prop`
* `10`: `fun (p : bvar 0) => p` (`fun p : L => p` at `d = 1`)
* `11`: `fun (p : Prop) => p`. -/
def boxFlatTable : FlatExprTable where
  entries := #[
    .bvar 0,
    .bvar 1,
    .op (.sort .zero) [],
    .op (.sort (.succ .zero)) [],
    .op (.const kBox [.succ .zero]) [],
    .op .app [(0, 4), (0, 1)],
    .op .forallE [(0, 0), (1, 5)],
    .op .forallE [(0, 3), (1, 6)],
    .op .forallE [(0, 0), (1, 1)],
    .op .forallE [(0, 2), (1, 2)],
    .op .lam [(0, 0), (1, 0)],
    .op .lam [(0, 2), (1, 0)]
  ]
  wf := by
    intro i hi head fs hEntry
    have hlt : i < 12 := hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · cases hEntry
    · cases hEntry
    · cases hEntry; exact ⟨rfl, fun _ h => nomatch h⟩
    · cases hEntry; exact ⟨rfl, fun _ h => nomatch h⟩
    · cases hEntry; exact ⟨rfl, fun _ h => nomatch h⟩
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · omega

private theorem boxFlatTable_denotes :
    boxFlatTable.denote 0 = .bvar 0 ∧
    boxFlatTable.denote 1 = .bvar 1 ∧
    boxFlatTable.denote 2 = .sort .zero ∧
    boxFlatTable.denote 3 = .sort (.succ .zero) ∧
    boxFlatTable.denote 4 = .const kBox [.succ .zero] ∧
    boxFlatTable.denote 5 = .app (.const kBox [.succ .zero]) (.bvar 1) ∧
    boxFlatTable.denote 6 = .forallE (.bvar 0) (.app (.const kBox [.succ .zero]) (.bvar 1)) ∧
    boxFlatTable.denote 7 = mkBoxTy.instL [.succ .zero] ∧
    boxFlatTable.denote 8 = .forallE (.bvar 0) (.bvar 1) ∧
    boxFlatTable.denote 9 = .forallE (.sort .zero) (.sort .zero) ∧
    boxFlatTable.denote 10 = .lam (.bvar 0) (.bvar 0) ∧
    boxFlatTable.denote 11 = .lam (.sort .zero) (.bvar 0) := by
  have hd0 : boxFlatTable.denote 0 = .bvar 0 := by rw [FlatExprTable.denote]; rfl
  have hd1 : boxFlatTable.denote 1 = .bvar 1 := by rw [FlatExprTable.denote]; rfl
  have hd2 : boxFlatTable.denote 2 = .sort .zero := by
    rw [boxFlatTable.denote_op (by decide) rfl]; rfl
  have hd3 : boxFlatTable.denote 3 = .sort (.succ .zero) := by
    rw [boxFlatTable.denote_op (by decide) rfl]; rfl
  have hd4 : boxFlatTable.denote 4 = .const kBox [.succ .zero] := by
    rw [boxFlatTable.denote_op (by decide) rfl]; rfl
  have hd5 : boxFlatTable.denote 5 = .app (.const kBox [.succ .zero]) (.bvar 1) := by
    rw [boxFlatTable.denote_op (by decide) rfl]; simp [hd4, hd1, exprMkNode]
  have hd6 : boxFlatTable.denote 6 =
      .forallE (.bvar 0) (.app (.const kBox [.succ .zero]) (.bvar 1)) := by
    rw [boxFlatTable.denote_op (by decide) rfl]; simp [hd0, hd5, exprMkNode]
  have hd7 : boxFlatTable.denote 7 = mkBoxTy.instL [.succ .zero] := by
    rw [boxFlatTable.denote_op (by decide) rfl]
    simp [hd3, hd6, exprMkNode, mkBoxTy, boxDoms, boxRet, Expr.forallTel, Expr.instL, VLevel.inst]
  have hd8 : boxFlatTable.denote 8 = .forallE (.bvar 0) (.bvar 1) := by
    rw [boxFlatTable.denote_op (by decide) rfl]; simp [hd0, hd1, exprMkNode]
  have hd9 : boxFlatTable.denote 9 = .forallE (.sort .zero) (.sort .zero) := by
    rw [boxFlatTable.denote_op (by decide) rfl]; simp [hd2, exprMkNode]
  have hd10 : boxFlatTable.denote 10 = .lam (.bvar 0) (.bvar 0) := by
    rw [boxFlatTable.denote_op (by decide) rfl]; simp [hd0, exprMkNode]
  have hd11 : boxFlatTable.denote 11 = .lam (.sort .zero) (.bvar 0) := by
    rw [boxFlatTable.denote_op (by decide) rfl]; simp [hd2, hd0, exprMkNode]
  exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11⟩

private theorem imax_one_one_equiv_one :
    VLevel.imax (.succ .zero) (.succ .zero) ≈ .succ .zero := by decide

/-- Helper: `L → L : Sort 1` in `letPropCtx` (in any environment `E`). -/
private theorem lToL_typed_in_letPropCtx {E : Env} :
    TypedDefEq true .strictNeverZero E (fun _ => False) 0 .safe letPropCtx
      (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1)) (.sort (.succ .zero)) := by
  have hpi : TypedDefEq true .strictNeverZero E (fun _ => False) 0 .safe letPropCtx
      (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1))
      (.sort (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (.bvar .zeroL) (.bvar (.succ .zeroL))
  exact .defeqDF (.sortDF (l := .imax (.succ .zero) (.succ .zero)) (l' := .succ .zero)
    ⟨trivial, trivial⟩ trivial imax_one_one_equiv_one) hpi

/-- Helper: `L → L ≡ Prop → Prop : Sort 1` in `letPropCtx` via `bvarZeta`. -/
private theorem lToL_eq_propToProp_in_letPropCtx :
    TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      (.forallE (.bvar 0) (.bvar 1)) (.forallE (.sort .zero) (.sort .zero))
      (.sort (.succ .zero)) := by
  have hL : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      (.bvar 0) (.sort .zero) (.sort (.succ .zero)) :=
    .bvarZeta rfl .zero
  have hL1 : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe
      (.cdecl (.bvar 0) :: letPropCtx) (.bvar 1) (.sort .zero) (.sort (.succ .zero)) :=
    .bvarZeta rfl (.succ .zero)
  exact .defeqDF (.sortDF (l := .imax (.succ .zero) (.succ .zero)) (l' := .succ .zero)
    ⟨trivial, trivial⟩ trivial imax_one_one_equiv_one) (.forallEDF hL hL1)

/-! ### Positive Control 1 — Regime A (Left Spine ONLY, NO `FormedTelescope`, `.ldecl`, `FlatExprTable`) -/

/-- **Positive Control 1 (Regime A — Typed Left Spine ONLY, ZERO `FormedTelescope`):**
Compares two pure-data applications of `Box.mk.{1}` in `.ldecl` ambient context
`letPropCtx = [let L : Type := Prop]` on `boxFlatTable`:
* Parameter `A` is identical (`L → L : Type`), represented by two **distinct**
  `Place` closures `.clos 8 [] 1` and `.clos 8 [.rigid 0] 0` unified via the
  single-check `eqPlaceAt` shortcut (`PlaceComparedLeftSpine.enter_eqPlaceAt`).
* Field `x₁ = fun (p : L) => p` vs `x₂ = fun (p : Prop) => p` (pure non-`Prop`
  functions in `L → L : Type`) is compared via `bvarZeta` in the left-opened domain.
* Concludes `Box.mk.{1} (L → L) x₁ ≡ Box.mk.{1} (L → L) x₂ : Box.{1} (L → L)` via
  `place_left_spine_const_congr` using **zero `FormedTelescope`**. -/
theorem positive_regimeA_left_spine_box_example :
    let a0PlaceL : Place Nat ExprHead := .clos 8 [] 1
    let a0PlaceR : Place Nat ExprHead := .clos 8 [.rigid 0] 0
    a0PlaceL ≠ a0PlaceR ∧
    eqPlaceAt flatTableBacking boxFlatTable 1 a0PlaceL 1 a0PlaceR = true ∧
    TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      ((Expr.const kMkBox [.succ .zero]).appN
        [.forallE (.bvar 0) (.bvar 1), .lam (.bvar 0) (.bvar 0)])
      ((Expr.const kMkBox [.succ .zero]).appN
        [.forallE (.bvar 0) (.bvar 1), .lam (.sort .zero) (.bvar 0)])
      (.app (.const kBox [.succ .zero]) (.forallE (.bvar 0) (.bvar 1))) := by
  obtain ⟨hd0, _, _, hd3, _, hd5, _, hd7, hd8, _, hd10, hd11⟩ := boxFlatTable_denotes
  let a0PlaceL : Place Nat ExprHead := .clos 8 [] 1
  let a0PlaceR : Place Nat ExprHead := .clos 8 [.rigid 0] 0
  let x1Place : Place Nat ExprHead := .clos 10 [] 1
  let x2Place : Place Nat ExprHead := .clos 11 [] 1
  let piPlace : Place Nat ExprHead := .clos 7 [] 0
  let cod0Place : Place Nat ExprHead := Place.enterBinders 1 1 6 [] 0
  let pi1Place : Place Nat ExprHead := .clos 6 [a0PlaceL] 0
  let cod1Place : Place Nat ExprHead := Place.enterBinders 1 1 5 [a0PlaceL] 0
  let resPlace : Place Nat ExprHead := .clos 5 [x1Place, a0PlaceL] 0
  have hne : a0PlaceL ≠ a0PlaceR := by
    dsimp only [a0PlaceL, a0PlaceR]
    intro h; cases h
  have ha0LValid : a0PlaceL.Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have ha0RValid : a0PlaceR.Valid exprSyntax 1 :=
    ⟨by
        rw [Place.wf_clos]
        refine ⟨Nat.zero_le 1, fun q hq => ?_⟩
        simp only [List.mem_singleton] at hq
        subst hq; rw [Place.wf_rigid]; decide,
      by
        rw [Place.wellShaped_clos]
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq; rw [Place.wellShaped_rigid]; trivial⟩
  have hx1Valid : x1Place.Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have hpiValid : piPlace.Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.zero_le 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have hpi1Valid : pi1Place.Valid exprSyntax 1 :=
    ⟨by
        rw [Place.wf_clos]
        refine ⟨Nat.zero_le 1, fun q hq => ?_⟩
        simp only [List.mem_singleton] at hq
        exact hq ▸ ha0LValid.1,
      by
        rw [Place.wellShaped_clos]
        intro q hq
        simp only [List.mem_singleton] at hq
        exact hq ▸ ha0LValid.2⟩
  have hresValid : resPlace.Valid exprSyntax 1 :=
    ⟨by
        rw [Place.wf_clos]
        refine ⟨Nat.zero_le 1, fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hx1Valid.1
        · exact ha0LValid.1,
      by
        rw [Place.wellShaped_clos]
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hx1Valid.2
        · exact ha0LValid.2⟩
  have hdenA0L : denoteAt flatTableBacking boxFlatTable 1 a0PlaceL =
      .forallE (.bvar 0) (.bvar 1) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd8, Expr.substAll_nil, Expr.liftN_zero]
  have hdenA0R : denoteAt flatTableBacking boxFlatTable 1 a0PlaceR =
      .forallE (.bvar 0) (.bvar 1) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd8, denoteAt_rigid, exprSyntax, Expr.substAll, Expr.liftN_bvar]
  have heqA0 : eqPlaceAt flatTableBacking boxFlatTable 1 a0PlaceL 1 a0PlaceR = true :=
    (eqPlaceAt_iff flatTableBacking boxFlatTable
      ha0LValid.1 ha0LValid.2 ha0RValid.1 ha0RValid.2).mpr (hdenA0L.trans hdenA0R.symm)
  have hdenX1 : denoteAt flatTableBacking boxFlatTable 1 x1Place = .lam (.bvar 0) (.bvar 0) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd10, Expr.substAll_nil, Expr.liftN_zero]
  have hdenX2 : denoteAt flatTableBacking boxFlatTable 1 x2Place = .lam (.sort .zero) (.bvar 0) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd11, Expr.substAll_nil, Expr.liftN_zero]
  have hdenDom0 : denoteAt flatTableBacking boxFlatTable 1 (.clos 3 [] 0) = .sort (.succ .zero) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd3, Expr.substAll_nil, Expr.liftN]
  have hdenDom1 : denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [a0PlaceL] 0) =
      .forallE (.bvar 0) (.bvar 1) := by
    rw [denoteAt_clos_eq_substAll]
    simp only [List.map_cons, List.map_nil, hdenA0L]
    simp [flatTableBacking, hd0, Expr.substAll]
  have hdenPi : denoteAt flatTableBacking boxFlatTable 1 piPlace = mkBoxTy.instL [.succ .zero] := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd7, mkBoxTy, boxDoms, boxRet, Expr.forallTel, Expr.instL,
      VLevel.inst, Expr.substAll_nil, Expr.liftN]
  have hdenRes : denoteAt flatTableBacking boxFlatTable 1 resPlace =
      .app (.const kBox [.succ .zero]) (.forallE (.bvar 0) (.bvar 1)) := by
    rw [denoteAt_clos_eq_substAll]
    simp only [List.map_cons, List.map_nil, hdenA0L]
    simp [flatTableBacking, hd5, Expr.substAll]
  have hopen0 : openLayer flatTableBacking boxFlatTable 1 piPlace =
      .op .forallE [(0, .clos 3 [] 0), (1, cod0Place)] := by
    show openLayer flatTableBacking boxFlatTable 1 (.clos 7 [] 0) = _
    rw [openLayer]; rfl
  have hopen1 : openLayer flatTableBacking boxFlatTable 1 pi1Place =
      .op .forallE [(0, .clos 0 [a0PlaceL] 0), (1, cod1Place)] := by
    show openLayer flatTableBacking boxFlatTable 1 (.clos 6 [a0PlaceL] 0) = _
    rw [openLayer]; rfl
  have hx1x2 : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      (denoteAt flatTableBacking boxFlatTable 1 x1Place)
      (denoteAt flatTableBacking boxFlatTable 1 x2Place)
      (denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [a0PlaceL] 0)) := by
    rw [hdenX1, hdenX2, hdenDom1]
    exact .lamDF (.bvarZeta rfl .zero) (.bvar .zeroC)
  have hspine1 : PlaceComparedLeftSpine flatTableBacking boxFlatTable
      true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx 1
      pi1Place [x1Place] [x2Place] resPlace :=
    .enter hpi1Valid hopen1 hx1Valid (Check.Lift.refl _) hx1x2 (.stop hresValid)
  have hspine0 : PlaceComparedLeftSpine flatTableBacking boxFlatTable
      true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx 1
      piPlace [a0PlaceL, x1Place] [a0PlaceR, x2Place] resPlace :=
    PlaceComparedLeftSpine.enter_eqPlaceAt hpiValid hopen0 ha0LValid ha0RValid heqA0
      (Check.Lift.refl _) (by rw [hdenA0L, hdenDom0]; exact lToL_typed_in_letPropCtx) hspine1
  have hcongr := place_left_spine_const_congr (V := flatTableBacking) (b := boxFlatTable)
    boxEnv_lookup_mkBox mkBoxInfo_allowed (by decide) rfl (by decide) hdenPi hspine0
  simp only [List.map_cons, List.map_nil, hdenA0L, hdenA0R, hdenX1, hdenX2, hdenRes] at hcongr
  exact ⟨hne, heqA0, hcongr⟩

/-! ### Positive Control 2 — Regime B (Mixed Direction WITH `FormedTelescope`, `.ldecl`, `FlatExprTable`) -/

/-- Explicit `FormedTelescope` certificate for `Box.mk.{u}`'s binder telescope
`[Sort u, bvar 0]` with sorts `[Sort (u + 1), Sort u]`. -/
theorem boxDoms_formed :
    FormedTelescope true .strictNeverZero boxEnv (fun _ => False) 1 .safe [] boxDoms boxLvls :=
  .cons (.sortDF (by decide) (by decide) rfl) (.cons (.bvar .zeroC) .nil)

/-- Explicit return-type formation certificate `Box.{u} A : Sort u` over the
full binder context of `Box.mk.{u}`. -/
theorem boxRet_formed :
    TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 1 .safe
      (telescopePrefixCtx boxDoms boxDoms.length) boxRet boxRet (.sort (.param 0)) := by
  have hbox : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 1 .safe
      (telescopePrefixCtx boxDoms boxDoms.length)
      (.const kBox [.param 0]) (.const kBox [.param 0])
      (.forallE (.sort (.param 0)) (.sort (.param 0))) :=
    TypedDefEq.constDF (ext := true) (pg := .strictNeverZero) (E := boxEnv)
      (eqs := fun _ => False) (U := 1) (safety := .safe)
      (Γ := telescopePrefixCtx boxDoms boxDoms.length)
      boxEnv_lookup_box boxInfo_allowed (by decide) (by decide) (by decide) rfl
      (forall₂_equiv_refl _)
  exact TypedDefEq.appDF (B := .sort (.param 0)) hbox (.bvar (.succ .zeroC))

/-- **Positive Control 2 (Regime B — Mixed Direction WITH `FormedTelescope`):**
On the same `boxFlatTable` and `.ldecl` ambient context `letPropCtx`:
* Argument 0 differs conversionally via `bvarZeta`:
  `a₀ = L → L ≡ Prop → Prop = b₀ : Sort 1`.
* Argument 1 is supplied **flipped** in the **right-opened** domain
  `D₁[b₀] = Prop → Prop`: `y₁ = fun p : Prop => p ≡ fun p : L => p = x₁ : Prop → Prop`.
* `place_mixed_domain_lift` delivers both directions of `Check.Lift` between
  `.clos 0 [a0Place] 0` (`L → L`) and `.clos 0 [b0Place] 0` (`Prop → Prop`).
* `place_mixed_arg_flip_symm` transports `y₁ ≡ x₁ : D₁[b₀]` back into `D₁[a₀]`
  and advances `ComparedLeftSpine` to `[a₀, x₁]` vs `[b₀, y₁]`.
* `left_spine_forallTel_full_congr` yields `Box.mk.{1} a₀ x₁ ≡ Box.mk.{1} b₀ y₁ : Box.{1} a₀`,
  and `mixed_const_spine_symm_to_right_type` transports and flips to
  `Box.mk.{1} b₀ y₁ ≡ Box.mk.{1} a₀ x₁ : Box.{1} b₀`. -/
theorem positive_regimeB_mixed_direction_box_example :
    let a0Place : Place Nat ExprHead := .clos 8 [] 1
    let b0Place : Place Nat ExprHead := .clos 9 [] 1
    let a0 : Expr := .forallE (.bvar 0) (.bvar 1)
    let b0 : Expr := .forallE (.sort .zero) (.sort .zero)
    let x1 : Expr := .lam (.bvar 0) (.bvar 0)
    let y1 : Expr := .lam (.sort .zero) (.bvar 0)
    Check.Lift true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      (denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [a0Place] 0))
      (denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [b0Place] 0)) ∧
    Check.Lift true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      (denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [b0Place] 0))
      (denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [a0Place] 0)) ∧
    TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      ((Expr.const kMkBox [.succ .zero]).appN [a0, x1])
      ((Expr.const kMkBox [.succ .zero]).appN [b0, y1])
      (.app (.const kBox [.succ .zero]) a0) ∧
    TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      ((Expr.const kMkBox [.succ .zero]).appN [b0, y1])
      ((Expr.const kMkBox [.succ .zero]).appN [a0, x1])
      (.app (.const kBox [.succ .zero]) b0) := by
  obtain ⟨hd0, _, _, _, _, _, _, _, hd8, hd9, _, _⟩ := boxFlatTable_denotes
  let a0Place : Place Nat ExprHead := .clos 8 [] 1
  let b0Place : Place Nat ExprHead := .clos 9 [] 1
  let a0 : Expr := .forallE (.bvar 0) (.bvar 1)
  let b0 : Expr := .forallE (.sort .zero) (.sort .zero)
  let x1 : Expr := .lam (.bvar 0) (.bvar 0)
  let y1 : Expr := .lam (.sort .zero) (.bvar 0)
  have hdenA0 : denoteAt flatTableBacking boxFlatTable 1 a0Place = a0 := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd8, a0, Expr.substAll_nil, Expr.liftN_zero]
  have hdenB0 : denoteAt flatTableBacking boxFlatTable 1 b0Place = b0 := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd9, b0, Expr.substAll_nil, Expr.liftN_zero]
  have hdenDomR : denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [b0Place] 0) = b0 := by
    rw [denoteAt_clos_eq_substAll]
    simp only [List.map_cons, List.map_nil, hdenB0]
    simp [flatTableBacking, hd0, Expr.substAll]
  -- Prefix comparison of length 1: argument 0 (`a₀ ≡ b₀ : Sort 1` via `bvarZeta`).
  have hpref1 : ComparedLeftSpine true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      ((Expr.forallTel boxDoms boxRet).instL [.succ .zero])
      ([a0Place].map (denoteAt flatTableBacking boxFlatTable 1)).reverse
      ([b0Place].map (denoteAt flatTableBacking boxFlatTable 1)).reverse
      ((Expr.forallE (.bvar 0) (.app (.const kBox [.succ .zero]) (.bvar 1))).inst a0) := by
    simp only [List.map_cons, List.map_nil, List.reverse_singleton, hdenA0, hdenB0,
      boxDoms, boxRet, Expr.forallTel, Expr.instL, VLevel.inst]
    exact .enter lToL_eq_propToProp_in_letPropCtx .stop
  -- Stage 1: both directions of `Check.Lift` between `D₁[a₀]` and `D₁[b₀]` from `FormedTelescope`.
  have hlifts :=
    place_mixed_domain_lift (V := flatTableBacking) (b := boxFlatTable)
      (d := 1) (origL := 0) (origR := 0) (k := 1) (domNode := 0) (ls := [.succ .zero]) (B := boxRet)
      boxEnv_closed boxDoms_formed (by decide) (fun _ => projGuardStable_strict _)
      (by decide) (by simpa [flatTableBacking, boxDoms, Expr.instL] using hd0) rfl hpref1
  -- Flipped argument-1 comparison supplied directly in the RIGHT-opened domain `D₁[b₀] = Prop → Prop`.
  have hyx_right : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      y1 x1 (denoteAt flatTableBacking boxFlatTable 1 (.clos 0 [b0Place] 0)) := by
    rw [hdenDomR]
    exact .lamDF (.symm (.bvarZeta rfl .zero)) (.bvar .zeroC)
  -- Stage 2: transport flipped right-opened comparison back into `D₁[a₀]` and advance the spine.
  have hstep :=
    place_mixed_arg_flip_symm (V := flatTableBacking) (b := boxFlatTable)
      (d := 1) (origL := 0) (origR := 0) (k := 1) (domNode := 0) (ls := [.succ .zero]) (B := boxRet)
      boxEnv_closed boxDoms_formed (by decide) (fun _ => projGuardStable_strict _)
      (by decide) (by simpa [flatTableBacking, boxDoms, Expr.instL] using hd0) rfl hpref1 hyx_right
  have hfull' : ComparedLeftSpine true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      (mkBoxInfo.type.instL [.succ .zero]) [a0, x1] [b0, y1]
      (((Expr.forallTel (boxDoms.drop 2) boxRet).instL [.succ .zero]).substAll [x1, a0] 0) := by
    simpa only [mkBoxInfo, ConstInfo.type, mkBoxTy, List.map_cons, List.map_nil,
      List.reverse_singleton, List.singleton_append, hdenA0, hdenB0] using hstep.2
  -- Left-opened full constructor congruence (`Box.{1} a₀`).
  have hleftCongr : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      ((Expr.const kMkBox [.succ .zero]).appN [a0, x1])
      ((Expr.const kMkBox [.succ .zero]).appN [b0, y1])
      (.app (.const kBox [.succ .zero]) a0) := by
    have h := left_spine_forallTel_full_congr (U := 0) (ls := [.succ .zero])
      (xs := [a0, x1]) (ys := [b0, y1])
      boxEnv_lookup_mkBox rfl mkBoxInfo_allowed (by decide) rfl (by decide) rfl hfull'
    simpa [boxRet, Expr.instL, VLevel.inst, Expr.substAll] using h
  -- Stage 3: flip and transport return type to the RIGHT-opened type (`Box.{1} b₀`).
  have hrightFlip : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      ((Expr.const kMkBox [.succ .zero]).appN [b0, y1])
      ((Expr.const kMkBox [.succ .zero]).appN [a0, x1])
      (.app (.const kBox [.succ .zero]) b0) := by
    have h := mixed_const_spine_symm_to_right_type (U' := 0) (ls := [.succ .zero])
      (xs := [a0, x1]) (ys := [b0, y1])
      boxEnv_closed boxEnv_lookup_mkBox rfl mkBoxInfo_allowed (by decide) rfl (by decide)
      (fun _ => projGuardStable_strict _) boxDoms_formed boxRet_formed rfl hfull'
    simpa [boxRet, Expr.instL, VLevel.inst, Expr.substAll] using h
  exact ⟨hlifts.2.1, hlifts.2.2, hleftCongr, hrightFlip⟩

/-! ### Negative Control 1 — Regime B Formation, Guard, and Exact-Level Boundaries -/

/-- **Negative Control 1 (Regime B & exact-level precondition boundaries):**
1. Unformed domains `[.bvar 0]` and `[.sort .zero, .bvar 1]` provably fail
   `FormedTelescope` for every level list `lvls` in every closed environment,
   isolating why Regime B mixed-direction transport cannot drop explicit
   telescope formation.
2. Under `ext = true, pg = .semEqZero`, `ProjGuardStable .semEqZero [.zero]` is
   provably false on an actual `FormedTelescope` in the closed environment
   `MetatheoryControl.wEnv`, isolating why the guard-stability premise is
   essential under `.semEqZero`.
3. Mismatched level vector length (`2 ≠ mkBoxInfo.uvars`) and distinct level
   vectors (`[.zero]` vs `[.succ .zero]`) fail exact level-vector alignment. -/
theorem negative_regimeB_boundaries {ext : Bool} {pg : ProjGuardPolicy}
    {E : Env} {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) :
    (∀ lvls : List VLevel, ¬ FormedTelescope ext pg E eqs U safety [] [.bvar 0] lvls) ∧
    (∀ lvls : List VLevel,
      ¬ FormedTelescope ext pg E eqs U safety [] [.sort .zero, .bvar 1] lvls) ∧
    (FormedTelescope true .semEqZero MetatheoryControl.wEnv (fun _ => False) 1 .safe []
      [.proj MetatheoryControl.kS 0 (.const MetatheoryControl.kC [.param 0])] [.zero] ∧
      ¬ ProjGuardStable .semEqZero [.zero]) ∧
    (([VLevel.succ .zero, .zero]).length ≠ mkBoxInfo.uvars) ∧
    ¬ List.Forall₂ (· ≈ ·) ([VLevel.zero] : List VLevel) [.succ .zero] := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro lvls hformed
    have hcl := hformed.domClosedN_nil closed (k := 0) (by decide)
    exact Nat.not_lt_zero 0 hcl
  · intro lvls hformed
    have hcl := hformed.domClosedN_nil closed (k := 1) (by decide)
    exact Nat.lt_irrefl 1 hcl
  · exact ⟨.cons MetatheoryControl.proj_poly .nil,
      MetatheoryControl.projGuardStable_semEqZero_fails⟩
  · intro h
    cases h with
    | cons h0 _ =>
      have hev := VLevel.equiv_def.mp h0 []
      simp [VLevel.eval] at hev

/-! ### Negative Control 2 — Fast-Path Failure Does NOT Imply `¬ TypedDefEq` -/

/-- **Negative Control 2 (Affirmative scheduling is NOT a refutation procedure):**
Concrete counterexamples directly in `TypedDefEq` proving that failure of any
fast path never implies `¬ TypedDefEq`:
1. **Head constant mismatch:** `kMkBoxAlias ≠ kMkBox` (so same-head congruence
   does not apply), YET `Box.mkAlias.{1} (L → L) x₁ ≡ Box.mk.{1} (L → L) x₂ : Box.{1} (L → L)`
   provably holds in `TypedDefEq` via `delta` + `left_spine_appN_congr`.
2. **Syntactic `eqPlaceAt` mismatch:** `eqPlaceAt flatTableBacking boxFlatTable 1 x1Place 1 x2Place = false`,
   YET `⟦x1Place⟧ ≡ ⟦x2Place⟧ : L → L` provably holds in `TypedDefEq` via `bvarZeta`.
3. **Regime B guard failure:** `¬ ProjGuardStable .semEqZero [.zero]` holds,
   YET `Box.mk.{0} (∀ p : Prop, p → p) (fun p h => h)` is provably self-equal in
   `TypedDefEq true .semEqZero` via Regime A `left_spine_const_congr`. -/
theorem negative_fast_path_failure_not_refutation :
    let a0 : Expr := .forallE (.bvar 0) (.bvar 1)
    let x1Place : Place Nat ExprHead := .clos 10 [] 1
    let x2Place : Place Nat ExprHead := .clos 11 [] 1
    let propIdTy : Expr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
    let propIdTm : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
    -- (1) Distinct head constants, yet `TypedDefEq` holds via `delta` + left spine:
    (kMkBoxAlias ≠ kMkBox ∧
      TypedDefEq true .strictNeverZero boxAliasEnv (fun _ => False) 0 .safe letPropCtx
        ((Expr.const kMkBoxAlias [.succ .zero]).appN [a0, .lam (.bvar 0) (.bvar 0)])
        ((Expr.const kMkBox [.succ .zero]).appN [a0, .lam (.sort .zero) (.bvar 0)])
        (.app (.const kBox [.succ .zero]) a0)) ∧
    -- (2) `eqPlaceAt = false`, yet `TypedDefEq` holds:
    (eqPlaceAt flatTableBacking boxFlatTable 1 x1Place 1 x2Place = false ∧
      TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
        (denoteAt flatTableBacking boxFlatTable 1 x1Place)
        (denoteAt flatTableBacking boxFlatTable 1 x2Place)
        a0) ∧
    -- (3) Regime B's `ProjGuardStable .semEqZero [.zero]` fails, yet `TypedDefEq` holds:
    (¬ ProjGuardStable .semEqZero [.zero] ∧
      TypedDefEq true .semEqZero boxEnv (fun _ => False) 0 .safe []
        ((Expr.const kMkBox [.zero]).appN [propIdTy, propIdTm])
        ((Expr.const kMkBox [.zero]).appN [propIdTy, propIdTm])
        (.app (.const kBox [.zero]) propIdTy)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hd10, hd11⟩ := boxFlatTable_denotes
  let a0 : Expr := .forallE (.bvar 0) (.bvar 1)
  let x1Place : Place Nat ExprHead := .clos 10 [] 1
  let x2Place : Place Nat ExprHead := .clos 11 [] 1
  let propIdTy : Expr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
  let propIdTm : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
  -- Part 1: distinct head constants yet equal via `delta` + `left_spine_appN_congr`.
  have hheadNe : kMkBoxAlias ≠ kMkBox := by
    intro h
    have hb : nameEqB kMkBoxAlias kMkBox = true := nameEqB_iff.mpr h
    cases hb
  have hdelta : TypedDefEq true .strictNeverZero boxAliasEnv (fun _ => False) 0 .safe letPropCtx
      (.const kMkBoxAlias [.succ .zero]) (.const kMkBox [.succ .zero])
      (mkBoxTy.instL [.succ .zero]) :=
    TypedDefEq.delta (ext := true) (pg := .strictNeverZero) (E := boxAliasEnv)
      (eqs := fun _ => False) (U := 0) (safety := .safe) (Γ := letPropCtx)
      (ls := [.succ .zero])
      boxAliasEnv_lookup_mkBoxAlias mkBoxAliasInfo_allowed rfl
      (by decide) (by decide) (by decide) rfl
  have hspineAlias : ComparedLeftSpine true .strictNeverZero boxAliasEnv (fun _ => False)
      0 .safe letPropCtx (mkBoxTy.instL [.succ .zero])
      [a0, .lam (.bvar 0) (.bvar 0)] [a0, .lam (.sort .zero) (.bvar 0)]
      (.app (.const kBox [.succ .zero]) a0) := by
    have harg1 : TypedDefEq true .strictNeverZero boxAliasEnv (fun _ => False) 0 .safe letPropCtx
        (.lam (.bvar 0) (.bvar 0)) (.lam (.sort .zero) (.bvar 0)) a0 :=
      .lamDF (.bvarZeta rfl .zero) (.bvar .zeroC)
    have hstep1 : ComparedLeftSpine true .strictNeverZero boxAliasEnv (fun _ => False)
        0 .safe letPropCtx
        ((Expr.forallE (.bvar 0) (.app (.const kBox [.succ .zero]) (.bvar 1))).inst a0)
        [.lam (.bvar 0) (.bvar 0)] [.lam (.sort .zero) (.bvar 0)]
        (.app (.const kBox [.succ .zero]) a0) := by
      have h1 := ComparedLeftSpine.enter (B := .app (.const kBox [.succ .zero]) a0.lift)
        harg1 .stop
      simpa [Expr.inst, Expr.instVar, Expr.inst_lift_self, Expr.liftN_zero, Expr.lift] using h1
    simpa [mkBoxTy, boxDoms, boxRet, Expr.forallTel, Expr.instL, VLevel.inst] using
      ComparedLeftSpine.enter lToL_typed_in_letPropCtx hstep1
  have hpart1 := left_spine_appN_congr hdelta hspineAlias
  -- Part 2: `eqPlaceAt = false` on `x1Place` vs `x2Place`, yet `TypedDefEq` holds.
  have hx1Valid : x1Place.Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have hx2Valid : x2Place.Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ h => nomatch h⟩,
      by rw [Place.wellShaped_clos]; intro _ h; cases h⟩
  have hdenX1 : denoteAt flatTableBacking boxFlatTable 1 x1Place = .lam (.bvar 0) (.bvar 0) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd10, Expr.substAll_nil, Expr.liftN_zero]
  have hdenX2 : denoteAt flatTableBacking boxFlatTable 1 x2Place = .lam (.sort .zero) (.bvar 0) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd11, Expr.substAll_nil, Expr.liftN_zero]
  have hneqPlace : eqPlaceAt flatTableBacking boxFlatTable 1 x1Place 1 x2Place = false := by
    cases h : eqPlaceAt flatTableBacking boxFlatTable 1 x1Place 1 x2Place with
    | false => rfl
    | true =>
      have heq := (eqPlaceAt_iff flatTableBacking boxFlatTable
        hx1Valid.1 hx1Valid.2 hx2Valid.1 hx2Valid.2).mp h
      rw [hdenX1, hdenX2] at heq
      cases heq
  have hpart2 : TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      (denoteAt flatTableBacking boxFlatTable 1 x1Place)
      (denoteAt flatTableBacking boxFlatTable 1 x2Place) a0 := by
    rw [hdenX1, hdenX2]
    exact .lamDF (.bvarZeta rfl .zero) (.bvar .zeroC)
  -- Part 3: `¬ ProjGuardStable .semEqZero [.zero]`, yet `Box.mk.{0}` is derivable via Regime A.
  have hpropIdTy : TypedDefEq true .semEqZero boxEnv (fun _ => False) 0 .safe []
      propIdTy propIdTy (.sort .zero) := by
    have hinner : TypedDefEq true .semEqZero boxEnv (fun _ => False) 0 .safe
        [.cdecl (.sort .zero)] (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1))
        (.sort .zero) := by
      have h0 : TypedDefEq true .semEqZero boxEnv (fun _ => False) 0 .safe
          [.cdecl (.sort .zero)] (.forallE (.bvar 0) (.bvar 1)) (.forallE (.bvar 0) (.bvar 1))
          (.sort (.imax .zero .zero)) :=
        .forallEDF (.bvar .zeroC) (.bvar (.succ .zeroC))
      exact .defeqDF (.sortDF (l := .imax .zero .zero) (l' := .zero)
        ⟨trivial, trivial⟩ trivial VLevel.imax_zero) h0
    have houter : TypedDefEq true .semEqZero boxEnv (fun _ => False) 0 .safe []
        propIdTy propIdTy (.sort (.imax (.succ .zero) .zero)) :=
      .forallEDF (.sortDF trivial trivial rfl) hinner
    exact .defeqDF (.sortDF (l := .imax (.succ .zero) .zero) (l' := .zero)
      ⟨trivial, trivial⟩ trivial VLevel.imax_zero) houter
  have hpropIdTm : TypedDefEq true .semEqZero boxEnv (fun _ => False) 0 .safe []
      propIdTm propIdTm propIdTy :=
    .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))
  have hspineZero : ComparedLeftSpine true .semEqZero boxEnv (fun _ => False) 0 .safe []
      (mkBoxInfo.type.instL [.zero]) [propIdTy, propIdTm] [propIdTy, propIdTm]
      (.app (.const kBox [.zero]) propIdTy) := by
    have hstep1 : ComparedLeftSpine true .semEqZero boxEnv (fun _ => False) 0 .safe []
        ((Expr.forallE (.bvar 0) (.app (.const kBox [.zero]) (.bvar 1))).inst propIdTy)
        [propIdTm] [propIdTm] (.app (.const kBox [.zero]) propIdTy) := by
      have h1 := ComparedLeftSpine.enter (B := .app (.const kBox [.zero]) propIdTy.lift)
        hpropIdTm .stop
      simpa [Expr.inst, Expr.instVar, Expr.inst_lift_self, Expr.liftN_zero, Expr.lift] using h1
    simpa [mkBoxInfo, ConstInfo.type, mkBoxTy, boxDoms, boxRet, Expr.forallTel, Expr.instL,
      VLevel.inst] using ComparedLeftSpine.enter hpropIdTy hstep1
  have hpart3 := left_spine_const_congr boxEnv_lookup_mkBox mkBoxInfo_allowed (by decide) rfl
    (by decide) hspineZero
  exact ⟨⟨hheadNe, hpart1⟩, ⟨hneqPlace, hpart2⟩,
    ⟨MetatheoryControl.projGuardStable_semEqZero_fails, hpart3⟩⟩

/-! ### Negative Control 3 — Caller Equivalence vs. Local-Definition Support -/

/-- **Negative Control 3 (Caller equivalence vs. witness-preserving support):**
`letPropCtx` (`[let L : Type := Prop]`) and `cdeclTypeCtx` (`[L : Type]`) have
the exact same binder type at index `0` (`LocalTyLookup _ 0 (.sort (.succ .zero))`),
and Positive Control 1 proves caller equivalence
`Box.mk.{1} (L → L) (fun p : L => p) ≡ Box.mk.{1} (L → L) (fun p : Prop => p)`
in `letPropCtx`. Yet `cdeclTypeCtx` has **no** local-definition entry at index `0`
(`∀ v T, ¬ LocalValLookup cdeclTypeCtx 0 v T`), so a derivation relying on
`bvarZeta` in `letPropCtx` cannot be silently transported into `cdeclTypeCtx`
without checking local-definition support (cf. `DerivationSupport`). -/
theorem negative_equivalence_depends_on_local_def_support :
    LocalTyLookup letPropCtx 0 (.sort (.succ .zero)) ∧
    LocalTyLookup cdeclTypeCtx 0 (.sort (.succ .zero)) ∧
    LocalValLookup letPropCtx 0 (.sort .zero) (.sort (.succ .zero)) ∧
    (∀ v T, ¬ LocalValLookup cdeclTypeCtx 0 v T) ∧
    TypedDefEq true .strictNeverZero boxEnv (fun _ => False) 0 .safe letPropCtx
      ((Expr.const kMkBox [.succ .zero]).appN
        [.forallE (.bvar 0) (.bvar 1), .lam (.bvar 0) (.bvar 0)])
      ((Expr.const kMkBox [.succ .zero]).appN
        [.forallE (.bvar 0) (.bvar 1), .lam (.sort .zero) (.bvar 0)])
      (.app (.const kBox [.succ .zero]) (.forallE (.bvar 0) (.bvar 1))) := by
  refine ⟨.zeroL, .zeroC, .zero, ?_, positive_regimeA_left_spine_box_example.2.2⟩
  intro v T h
  cases h

end Controls

end Mettapedia.Machines.Places.SpineCongruence
