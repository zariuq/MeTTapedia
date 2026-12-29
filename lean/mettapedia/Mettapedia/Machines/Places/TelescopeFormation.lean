module

public import Mettapedia.Machines.Places.DirectionalCast
public import Mettapedia.Languages.Lean.Spec.ProductSubstitution

/-!
# Isolated telescope formation and zero-retyping domain transport on `Place`s

When type-checking an application spine against a polymorphic Π-telescope whose
binders were already certified at declaration admission, each instantiated domain
is automatically a well-formed type in the current ambient context — including
contexts carrying `.ldecl` local let-bindings — without retyping the domain term.

This module isolates that argument cleanly from global product-injectivity or
backwards-conversion assumptions:

* `FormedTelescope ext pg E eqs U safety Δ₀ doms lvls`: isolated per-binder
  formation evidence for an outermost-first telescope `doms` with binder sorts
  `lvls` over a base context `Δ₀` (in particular `Δ₀ = []` for declaration
  signatures). No `ProductFormation.Bodies`, no product injectivity, and no
  backwards conversion are assumed.
* Automatic closedness (`FormedTelescope.ctxClosed`, `FormedTelescope.domClosedN`,
  `FormedTelescope.telClosed`) derived directly from `EnvClosed` and
  `TypedDefEq.closedN`, with no redundant syntactic closedness preconditions.
* `TypedDefEq.weak_append_right`: weakening below any closed local prefix `Δ`
  into an arbitrary ambient context `Γ : List LocalDecl` (supporting `.ldecl`
  local let-bindings), generalizing `TypedDefEq.weak0`.
* `GeneralFilling`: typed prefix-argument filling over an arbitrary ambient
  context `Γ : List LocalDecl` and arbitrary `(ext, pg, safety)`.
* One-shot `Expr` domain formation (`telescope_next_domain_formed` with explicit
  `ext = true → ProjGuardStable pg us`, plus unconditional
  `telescope_domain_formed_strict` for `pg = .strictNeverZero` and
  `telescope_domain_formed_core` for `ext = false`).
* Backing-generic `Place` bridge (`place_telescope_next_domain_formed`,
  `place_telescope_next_domain_formed_strict`, `place_telescope_next_domain_formed_core`)
  via `DirectionalCast.denoteAt_clos_eq_substAll` and `substAll_shift_irrel`,
  holding for any `Backing exprSyntax B Node` (including `exprBacking` and
  `flatTableBacking`) and any closure origin `orig : Nat`.
* O(1) spine step combinators (`place_telescope_advance_filling`,
  `place_telescope_consume_step`, `place_telescope_consume_step_strict`,
  `place_telescope_consume_step_core`) connecting `place_cast_sound` /
  `place_consume_cast_openLayer` to `GeneralFilling.next` (`xPlace :: argPlaces`)
  and next-domain formation.
* Concrete positive and negative controls verifying:
  1. A universe-polymorphic 3-binder dependent Π-telescope specialized into a
     context with an actively unfolded `.ldecl` (`bvarZeta`) on `FlatExprTable`,
     both one-shot and through `place_telescope_consume_step_strict`.
  2. Failure of `ProjGuardStable .semEqZero [.zero]` on an actual
     `FormedTelescope` under `ext = true, pg = .semEqZero`.
  3. Provable non-derivability of `TypedDefEq` and `FormedTelescope` on
     syntactically well-shaped Π-terms with unformed domains.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.TelescopeFormation

open Lean4Lean
open _root_.Lean (DefinitionSafety)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Machines.Places
open Mettapedia.Machines.Places.LeanExpr

/-! ## 1. Simultaneous-substitution shift irrelevance and closed-prefix weakening -/

/-- When `e` is closed at `σ.length + j`, simultaneous substitution `e.substAll σ k j`
never hits the out-of-range variable branch and is therefore independent of the outer
shift `k`. -/
theorem substAll_shift_irrel {e : Expr} {σ : List Expr} {j : Nat}
    (hclosed : e.ClosedN (σ.length + j)) (k₁ k₂ : Nat) :
    e.substAll σ k₁ j = e.substAll σ k₂ j := by
  induction e generalizing j with
  | bvar i =>
    rw [Expr.substAll_bvar, Expr.substAll_bvar]
    by_cases hij : i < j
    · simp [hij]
    · have hlt : i - j < σ.length := by
        change i < σ.length + j at hclosed
        omega
      rw [ite_eq_right hij, ite_eq_right hij]
      have hget : σ[i - j]? = some σ[i - j] := List.getElem?_eq_getElem hlt
      simp [hget]
  | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha =>
    exact congrArg₂ Expr.app (ihf hclosed.1) (iha hclosed.2)
  | lam A b ihA ihb =>
    exact congrArg₂ Expr.lam (ihA hclosed.1) (ihb (by simpa [Nat.add_assoc] using hclosed.2))
  | forallE A b ihA ihb =>
    exact congrArg₂ Expr.forallE (ihA hclosed.1) (ihb (by simpa [Nat.add_assoc] using hclosed.2))
  | letE A v b ihA ihv ihb =>
    rw [Expr.substAll, Expr.substAll, ihA hclosed.1, ihv hclosed.2.1,
      ihb (by simpa [Nat.add_assoc] using hclosed.2.2)]
  | proj t idx s ihs =>
    exact congrArg (Expr.proj t idx) (ihs hclosed)

/-- Level instantiation preserves `DeclClosed`. -/
theorem declClosed_instL {d : LocalDecl} {n : Nat} (hd : DeclClosed d n) (us : List VLevel) :
    DeclClosed (d.instL us) n := by
  cases d with
  | cdecl A => exact hd.instL us
  | ldecl A v => exact ⟨hd.1.instL us, hd.2.instL us⟩

/-- Level instantiation preserves `CtxClosed`. -/
theorem ctxClosed_instL {Δ : List LocalDecl} (hΔ : CtxClosed Δ) (us : List VLevel) :
    CtxClosed (Δ.map (LocalDecl.instL us)) := by
  induction Δ with
  | nil => trivial
  | cons d Δ ih =>
    refine ⟨ih hΔ.1, ?_⟩
    simpa [List.length_map] using declClosed_instL hΔ.2 us

/-- Lifting a closed local declaration at its own scope depth leaves it unchanged. -/
theorem declClosed_liftN_eq {d : LocalDecl} {n : Nat} (hd : DeclClosed d n) (m : Nat) :
    d.liftN m n = d := by
  cases d with
  | cdecl A =>
    simp only [LocalDecl.liftN]
    rw [hd.liftN_eq (Nat.le_refl n)]
  | ldecl A v =>
    simp only [LocalDecl.liftN]
    rw [hd.1.liftN_eq (Nat.le_refl n), hd.2.liftN_eq (Nat.le_refl n)]

/-- Appending an arbitrary ambient context `Γ` below a closed local prefix `Δ`
is a valid `LiftCtx` whose prefix declarations undergo no shift. -/
theorem LiftCtx.append_right_of_ctxClosed {Δ : List LocalDecl} (hΔ : CtxClosed Δ)
    (Γ : List LocalDecl) :
    LiftCtx Γ.length Δ.length Δ (Δ ++ Γ) := by
  induction Δ with
  | nil =>
    simpa only [List.length_nil, List.nil_append, List.append_nil] using LiftCtx.zero (Γ := []) Γ rfl
  | cons d Δ ih =>
    have hstep := LiftCtx.succ (d := d) (ih hΔ.1)
    rwa [declClosed_liftN_eq hΔ.2 Γ.length] at hstep

/-- **Closed-prefix weakening:** any judgment derived over a closed prefix `Δ`
weakens into `Δ ++ Γ` for an arbitrary ambient context `Γ : List LocalDecl`
(including `.ldecl` local let-bindings) without shifting terms or declarations. -/
theorem TypedDefEq.weak_append_right {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) {Δ : List LocalDecl} (hΔ : CtxClosed Δ)
    {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety Δ e₁ e₂ A)
    (Γ : List LocalDecl) :
    TypedDefEq ext pg E eqs U safety (Δ ++ Γ) e₁ e₂ A := by
  have hw := TypedDefEq.weakN closed H (LiftCtx.append_right_of_ctxClosed hΔ Γ)
  obtain ⟨h1, h2, h3⟩ := TypedDefEq.closedN closed H hΔ
  rwa [h1.liftN_eq (Nat.le_refl _), h2.liftN_eq (Nat.le_refl _), h3.liftN_eq (Nat.le_refl _)] at hw

/-! ## 2. Isolated per-binder telescope formation (`FormedTelescope`) -/

/-- The first `k` binder domains of an outermost-first telescope `doms`, stored
newest-first (`[doms[k-1], ..., doms[0]]`) to match de Bruijn context order. -/
def telescopePrefix (doms : List Expr) (k : Nat) : List Expr :=
  (doms.take k).reverse

/-- Prefix local context `[.cdecl doms[k-1], ..., .cdecl doms[0]]` for binder `k`
of an outermost-first telescope `doms`. -/
def telescopePrefixCtx (doms : List Expr) (k : Nat) : List LocalDecl :=
  (telescopePrefix doms k).map .cdecl

@[simp] theorem telescopePrefix_zero (doms : List Expr) :
    telescopePrefix doms 0 = [] := rfl

@[simp] theorem telescopePrefixCtx_zero (doms : List Expr) :
    telescopePrefixCtx doms 0 = [] := rfl

theorem telescopePrefix_length {doms : List Expr} {k : Nat} (hk : k ≤ doms.length) :
    (telescopePrefix doms k).length = k := by
  simp [telescopePrefix, Nat.min_eq_left hk]

theorem telescopePrefixCtx_length {doms : List Expr} {k : Nat} (hk : k ≤ doms.length) :
    (telescopePrefixCtx doms k).length = k := by
  simp [telescopePrefixCtx, telescopePrefix_length hk]

theorem telescopePrefix_succ {doms : List Expr} {k : Nat} (hk : k < doms.length) :
    telescopePrefix doms (k + 1) = doms[k] :: telescopePrefix doms k := by
  rw [telescopePrefix, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.reverse_append]
  rfl

theorem telescopePrefixCtx_succ {doms : List Expr} {k : Nat} (hk : k < doms.length) :
    telescopePrefixCtx doms (k + 1) = .cdecl doms[k] :: telescopePrefixCtx doms k := by
  simp [telescopePrefixCtx, telescopePrefix_succ hk]

theorem telescopePrefix_cons_succ (A : Expr) (doms : List Expr) (k : Nat) :
    telescopePrefix (A :: doms) (k + 1) = telescopePrefix doms k ++ [A] := by
  simp [telescopePrefix]

theorem telescopePrefixCtx_cons_succ (A : Expr) (doms : List Expr) (k : Nat) :
    telescopePrefixCtx (A :: doms) (k + 1) = telescopePrefixCtx doms k ++ [.cdecl A] := by
  simp [telescopePrefixCtx, telescopePrefix_cons_succ]

theorem telescopePrefix_map (f : Expr → Expr) (doms : List Expr) (k : Nat) :
    telescopePrefix (doms.map f) k = (telescopePrefix doms k).map f := by
  simp [telescopePrefix, List.map_take, List.map_reverse]

theorem telescopePrefixCtx_instL (us : List VLevel) (doms : List Expr) (k : Nat) :
    (telescopePrefixCtx doms k).map (LocalDecl.instL us) =
      ((telescopePrefix doms k).map (·.instL us)).map .cdecl := by
  simp [telescopePrefixCtx, List.map_map, Function.comp_def, LocalDecl.instL]

/-- **Isolated per-binder telescope formation evidence.**

For an outermost-first telescope `doms` with binder sorts `lvls` over a base
context `Δ₀` (in particular `Δ₀ = []` for declaration signatures), each binder
domain `doms[k]` is independently certified to inhabit `.sort lvls[k]` under the
prefix context of its preceding binders above `Δ₀`.

No global `ProductFormation.Bodies` invariant, product injectivity, or backwards
conversion is assumed. -/
structure FormedTelescope
    (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Δ₀ : List LocalDecl)
    (doms : List Expr) (lvls : List VLevel) : Prop where
  length_eq : doms.length = lvls.length
  binder_formed : ∀ (k : Nat) (hk : k < doms.length),
    TypedDefEq ext pg E eqs U safety
      (telescopePrefixCtx doms k ++ Δ₀)
      doms[k] doms[k] (.sort (lvls[k]'(length_eq ▸ hk)))

namespace FormedTelescope

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U U' : Nat} {safety : DefinitionSafety} {Δ₀ : List LocalDecl}

/-- The empty telescope is vacuously formed over any base context. -/
theorem nil : FormedTelescope ext pg E eqs U safety Δ₀ [] [] where
  length_eq := rfl
  binder_formed _ hk := absurd hk (Nat.not_lt_zero _)

/-- Prepending a formed binder extends `FormedTelescope`. -/
theorem cons {A : Expr} {l : VLevel} {doms : List Expr} {lvls : List VLevel}
    (hA : TypedDefEq ext pg E eqs U safety Δ₀ A A (.sort l))
    (hrest : FormedTelescope ext pg E eqs U safety (.cdecl A :: Δ₀) doms lvls) :
    FormedTelescope ext pg E eqs U safety Δ₀ (A :: doms) (l :: lvls) where
  length_eq := congrArg Nat.succ hrest.length_eq
  binder_formed := by
    intro k hk
    cases k with
    | zero => simpa using hA
    | succ j =>
      have hj : j < doms.length := Nat.lt_of_succ_lt_succ hk
      have hstep := hrest.binder_formed j hj
      simpa only [telescopePrefixCtx_cons_succ, List.append_assoc, List.singleton_append,
        List.getElem_cons_succ] using hstep

/-- Appending a formed binder to the end of a formed telescope preserves `FormedTelescope`. -/
theorem snoc {doms : List Expr} {lvls : List VLevel} {A : Expr} {l : VLevel}
    (h : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls)
    (hA : TypedDefEq ext pg E eqs U safety (telescopePrefixCtx doms doms.length ++ Δ₀) A A (.sort l)) :
    FormedTelescope ext pg E eqs U safety Δ₀ (doms ++ [A]) (lvls ++ [l]) where
  length_eq := by simp [h.length_eq]
  binder_formed := by
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < doms.length
    · have htake : (doms ++ [A]).take k = doms.take k := by
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      have hpre : telescopePrefixCtx (doms ++ [A]) k = telescopePrefixCtx doms k := by
        simp [telescopePrefixCtx, telescopePrefix, htake]
      have hdom : (doms ++ [A])[k] = doms[k] := List.getElem_append_left hlt
      have hlvl : (lvls ++ [l])[k]'(by simp [← h.length_eq]; omega) =
          lvls[k]'(h.length_eq ▸ hlt) := List.getElem_append_left (h.length_eq ▸ hlt)
      rw [hpre, hdom, hlvl]
      exact h.binder_formed k hlt
    · have heq : k = doms.length := by omega
      subst heq
      have htake : (doms ++ [A]).take doms.length = doms.take doms.length := by
        rw [List.take_append_of_le_length (Nat.le_refl _)]
      have hpre : telescopePrefixCtx (doms ++ [A]) doms.length =
          telescopePrefixCtx doms doms.length := by
        simp [telescopePrefixCtx, telescopePrefix, htake]
      have hdom : (doms ++ [A])[doms.length] = A := by simp
      have hlvl : (lvls ++ [l])[doms.length]'(by simp [← h.length_eq]) = l := by
        simp [h.length_eq]
      rw [hpre, hdom, hlvl]
      exact hA

/-- **Automatic prefix closedness:** every prefix context of a formed telescope over
a closed base context `Δ₀` is closed (derived via `TypedDefEq.closedN`). -/
theorem ctxClosed (closed : EnvClosed E eqs) (hΔ₀ : CtxClosed Δ₀)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls) :
    ∀ {k : Nat}, k ≤ doms.length → CtxClosed (telescopePrefixCtx doms k ++ Δ₀)
  | 0, _ => hΔ₀
  | k + 1, hk => by
    have hlt : k < doms.length := Nat.lt_of_succ_le hk
    have hprev := ctxClosed closed hΔ₀ formed (Nat.le_of_lt hlt)
    have hdomClosed := (TypedDefEq.closedN closed (formed.binder_formed k hlt) hprev).1
    rw [telescopePrefixCtx_succ hlt, List.cons_append]
    exact ⟨hprev, hdomClosed⟩

/-- For declaration signatures (`Δ₀ = []`), every prefix context is automatically closed. -/
theorem ctxClosed_nil (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {k : Nat} (hk : k ≤ doms.length) :
    CtxClosed (telescopePrefixCtx doms k) := by
  simpa using ctxClosed closed (Δ₀ := []) trivial formed hk

/-- **Automatic domain closedness:** each binder domain `doms[k]` of a formed telescope
is automatically closed at depth `k + Δ₀.length`. -/
theorem domClosedN (closed : EnvClosed E eqs) (hΔ₀ : CtxClosed Δ₀)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls)
    {k : Nat} (hk : k < doms.length) :
    doms[k].ClosedN (k + Δ₀.length) := by
  have hctx := formed.ctxClosed closed hΔ₀ (Nat.le_of_lt hk)
  have hcl := (TypedDefEq.closedN closed (formed.binder_formed k hk) hctx).1
  simpa [List.length_append, telescopePrefixCtx_length (Nat.le_of_lt hk)] using hcl

/-- For declaration signatures (`Δ₀ = []`), each binder domain `doms[k]` is
automatically closed at depth `k`. -/
theorem domClosedN_nil (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {k : Nat} (hk : k < doms.length) :
    doms[k].ClosedN k := by
  simpa using domClosedN closed (Δ₀ := []) trivial formed hk

/-- A formed telescope over `Δ₀ = []` satisfies `TelClosed 0 doms`. -/
theorem telClosed (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls) :
    TelClosed 0 doms := by
  suffices ∀ (n : Nat) (hn : n ≤ doms.length), TelClosed n (doms.drop n) by
    simpa using this 0 (Nat.zero_le _)
  intro n hn
  induction hrem : doms.length - n generalizing n with
  | zero =>
    have hge : doms.length ≤ n := by omega
    rw [List.drop_eq_nil_iff.mpr hge]
    trivial
  | succ m ih =>
    have hlt : n < doms.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    exact ⟨formed.domClosedN_nil closed hlt, ih (n + 1) (by omega) (by omega)⟩

/-- Universe-level instantiation preserves `FormedTelescope`, with explicit
`ext = true → ProjGuardStable pg us`. -/
theorem instL {doms : List Expr} {lvls : List VLevel} {us : List VLevel}
    (hus : ∀ u ∈ us, u.WF U') (hpg : ext = true → ProjGuardStable pg us)
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls) :
    FormedTelescope ext pg E eqs U' safety (Δ₀.map (LocalDecl.instL us))
      (doms.map (·.instL us)) (lvls.map (VLevel.inst us)) where
  length_eq := by simp [formed.length_eq]
  binder_formed := by
    intro k hk
    have hlt : k < doms.length := by simpa using hk
    have hstep := TypedDefEq.instL hus hpg (formed.binder_formed k hlt)
    rw [List.map_append, telescopePrefixCtx_instL] at hstep
    simpa [telescopePrefixCtx, telescopePrefix_map, List.getElem_map, Expr.instL] using hstep

/-- Forward soundness: a formed telescope plus a well-sorted body builds a
well-sorted iterated dependent product `Expr.forallTel doms B`. -/
theorem forallTel_formed {doms : List Expr} {lvls : List VLevel} {B : Expr} {lB : VLevel}
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls)
    (hB : TypedDefEq ext pg E eqs U safety (telescopePrefixCtx doms doms.length ++ Δ₀)
      B B (.sort lB)) :
    ∃ l, TypedDefEq ext pg E eqs U safety Δ₀ (Expr.forallTel doms B) (Expr.forallTel doms B)
      (.sort l) := by
  induction doms generalizing Δ₀ lvls with
  | nil =>
    exact ⟨lB, by simpa using hB⟩
  | cons A ds ih =>
    cases lvls with
    | nil => cases formed.length_eq
    | cons l ls =>
      have hA : TypedDefEq ext pg E eqs U safety Δ₀ A A (.sort l) := by
        simpa using formed.binder_formed 0 (Nat.succ_pos _)
      have hrest : FormedTelescope ext pg E eqs U safety (.cdecl A :: Δ₀) ds ls :=
        { length_eq := Nat.succ.inj formed.length_eq
          binder_formed := fun j hj => by
            have hstep := formed.binder_formed (j + 1) (Nat.succ_lt_succ hj)
            simpa only [telescopePrefixCtx_cons_succ, List.append_assoc,
              List.singleton_append, List.getElem_cons_succ] using hstep }
      have hB' : TypedDefEq ext pg E eqs U safety
          (telescopePrefixCtx ds ds.length ++ (.cdecl A :: Δ₀)) B B (.sort lB) := by
        simpa only [List.length_cons, telescopePrefixCtx_cons_succ, List.append_assoc,
          List.singleton_append] using hB
      obtain ⟨l', hbody⟩ := ih hrest hB'
      exact ⟨.imax l l', .forallEDF hA hbody⟩

end FormedTelescope

/-! ## 3. General prefix-argument filling over arbitrary `Γ : List LocalDecl` -/

/-- Typed filling of a sequence of `cdecl` binders `localTypes` (newest binder at
head, matching de Bruijn context order) by values `values` (matching newest-first
order for `Expr.substAll`), over an **arbitrary** ambient context `Γ : List LocalDecl`
(supporting both `.cdecl` and `.ldecl` local let-bindings) and arbitrary
`(ext, pg, safety)`. -/
inductive GeneralFilling
    (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) :
    List Expr → List Expr → Prop where
  | empty : GeneralFilling ext pg E eqs U safety Γ [] []
  | next {domain v : Expr} {types values : List Expr} :
      GeneralFilling ext pg E eqs U safety Γ types values →
      TypedDefEq ext pg E eqs U safety Γ v v (domain.substAll values 0) →
      GeneralFilling ext pg E eqs U safety Γ (domain :: types) (v :: values)

section Filling

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

theorem GeneralFilling.size {localTypes values : List Expr}
    (assigned : GeneralFilling ext pg E eqs U safety Γ localTypes values) :
    localTypes.length = values.length := by
  induction assigned <;> simp [*]

theorem GeneralFilling.singleton {A arg : Expr}
    (typed : TypedDefEq ext pg E eqs U safety Γ arg arg A) :
    GeneralFilling ext pg E eqs U safety Γ [A] [arg] :=
  .next .empty (by simpa only [Expr.substAll_nil, Expr.liftN_zero] using typed)

/-- Single-step context instantiation over an arbitrary ambient context `Γ`
(including `.ldecl` local let-bindings). -/
theorem single_general (before : List Expr) (Γ : List LocalDecl) (values : List Expr)
    (D arg : Expr) :
    InstCtx Γ (.cdecl (D.substAll values 0)) arg before.length
      ((ProductFormation.under values (before ++ [D])).map .cdecl ++ Γ)
      ((ProductFormation.under (arg :: values) before).map .cdecl ++ Γ) := by
  induction before with
  | nil => exact .zero
  | cons A rest ih =>
    simp only [List.cons_append, ProductFormation.under, List.length_append, List.length_cons,
      List.length_nil, List.map_cons]
    rw [Expr.substAll_cons]
    exact .succ (d := .cdecl (A.substAll values 0 (rest.length + 1))) ih

/-- Simultaneous substitution of a `GeneralFilling` into any judgment over an
arbitrary ambient context `Γ` (including `.ldecl`s) and arbitrary `(ext, pg, safety)`. -/
theorem GeneralFilling.substitute {localTypes values : List Expr}
    (assigned : GeneralFilling ext pg E eqs U safety Γ localTypes values)
    (closed : EnvClosed E eqs)
    {before : List Expr} {x y C : Expr}
    (judgment : TypedDefEq ext pg E eqs U safety
      ((before ++ localTypes).map .cdecl ++ Γ) x y C) :
    TypedDefEq ext pg E eqs U safety
      ((ProductFormation.under values before).map .cdecl ++ Γ)
      (x.substAll values 0 before.length)
      (y.substAll values 0 before.length)
      (C.substAll values 0 before.length) := by
  induction assigned generalizing before with
  | empty =>
    simpa only [ProductFormation.under_empty, List.append_nil, Expr.substAll_nil,
      Expr.liftN_zero] using judgment
  | @next domain v types values _ typed ih =>
    have earlier := ih (before := before ++ [domain])
      (by simpa only [List.append_assoc, List.singleton_append] using judgment)
    have result := TypedDefEq.instN closed (d₀ := .cdecl (domain.substAll values 0))
      typed earlier (single_general before Γ values domain v)
    simpa only [Expr.substAll_cons, List.length_append, List.length_cons, List.length_nil] using
      result

/-- Top-level (`before = []`) specialization of `GeneralFilling.substitute`. -/
theorem GeneralFilling.substitute_top {localTypes values : List Expr}
    (assigned : GeneralFilling ext pg E eqs U safety Γ localTypes values)
    (closed : EnvClosed E eqs)
    {x y C : Expr}
    (judgment : TypedDefEq ext pg E eqs U safety (localTypes.map .cdecl ++ Γ) x y C) :
    TypedDefEq ext pg E eqs U safety Γ
      (x.substAll values 0) (y.substAll values 0) (C.substAll values 0) :=
  assigned.substitute closed (before := []) judgment

end Filling

/-! ## 4. Main one-shot `Expr` domain-formation theorems -/

section ExprTheorems

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U U' : Nat} {safety : DefinitionSafety}

/-- Domain formation for a telescope formed over an arbitrary base context `Δ₀`,
specialized by universe levels `us` and prefix arguments `args`. -/
theorem telescope_next_domain_formed_over
    (closed : EnvClosed E eqs)
    {Δ₀ : List LocalDecl} {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety Δ₀ doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {k : Nat} (hk : k < doms.length) {args : List Expr}
    (assigned : GeneralFilling ext pg E eqs U' safety (Δ₀.map (LocalDecl.instL us))
      ((telescopePrefix doms k).map (·.instL us)) args) :
    TypedDefEq ext pg E eqs U' safety (Δ₀.map (LocalDecl.instL us))
      ((doms[k].instL us).substAll args 0)
      ((doms[k].instL us).substAll args 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) := by
  have hinst := TypedDefEq.instL hus hpg (formed.binder_formed k hk)
  rw [List.map_append, telescopePrefixCtx_instL] at hinst
  exact assigned.substitute_top closed hinst

/-- **Main one-shot `Expr` telescope domain-formation theorem (general policy):**
Given a closed environment, isolated per-binder formation evidence `formed` over
`[]` (declaration signature), universe specialization `us` with explicit
`ext = true → ProjGuardStable pg us`, an **arbitrary** ambient context `Γ`
(including `.ldecl` local let-bindings), and checked prefix arguments `args` for
the first `k` binders, the instantiated `k`-th domain is immediately a well-formed
type in `Sort (lvls[k].inst us)` without retyping.

Closedness of `doms` and its prefix contexts is derived automatically from
`EnvClosed` and `FormedTelescope` via `TypedDefEq.closedN`. -/
theorem telescope_next_domain_formed
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {Γ : List LocalDecl} {k : Nat} (hk : k < doms.length) {args : List Expr}
    (assigned : GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) args) :
    TypedDefEq ext pg E eqs U' safety Γ
      ((doms[k].instL us).substAll args 0)
      ((doms[k].instL us).substAll args 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) := by
  have hdom : TypedDefEq ext pg E eqs U safety (telescopePrefixCtx doms k)
      doms[k] doms[k] (.sort (lvls[k]'(formed.length_eq ▸ hk))) := by
    simpa using formed.binder_formed k hk
  have hctx : CtxClosed (telescopePrefixCtx doms k) :=
    formed.ctxClosed_nil closed (Nat.le_of_lt hk)
  have hinst : TypedDefEq ext pg E eqs U' safety
      ((telescopePrefixCtx doms k).map (LocalDecl.instL us))
      (doms[k].instL us) (doms[k].instL us)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) :=
    TypedDefEq.instL hus hpg hdom
  have hweak := TypedDefEq.weak_append_right closed (ctxClosed_instL hctx us) hinst Γ
  rw [telescopePrefixCtx_instL] at hweak
  exact assigned.substitute_top closed hweak

/-- Unconditional corollary of `telescope_next_domain_formed` for `pg = .strictNeverZero`
(discharging `ProjGuardStable` via `projGuardStable_strict`). -/
theorem telescope_domain_formed_strict
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext .strictNeverZero E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    {Γ : List LocalDecl} {k : Nat} (hk : k < doms.length) {args : List Expr}
    (assigned : GeneralFilling ext .strictNeverZero E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) args) :
    TypedDefEq ext .strictNeverZero E eqs U' safety Γ
      ((doms[k].instL us).substAll args 0)
      ((doms[k].instL us).substAll args 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) :=
  telescope_next_domain_formed closed formed hus (fun _ => projGuardStable_strict us) hk assigned

/-- Unconditional corollary of `telescope_next_domain_formed` for the core judgment
(`ext = false`, which has no projections). -/
theorem telescope_domain_formed_core
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope false pg E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    {Γ : List LocalDecl} {k : Nat} (hk : k < doms.length) {args : List Expr}
    (assigned : GeneralFilling false pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) args) :
    TypedDefEq false pg E eqs U' safety Γ
      ((doms[k].instL us).substAll args 0)
      ((doms[k].instL us).substAll args 0)
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) :=
  telescope_next_domain_formed closed formed hus (fun h => absurd h (by decide)) hk assigned

end ExprTheorems

/-! ## 5. Backing-generic `Place` bridge and O(1) spine step combinators -/

section PlaceTheorems

variable {B Node : Type} {V : Backing exprSyntax B Node} {b : B}
variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
variable {U U' : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

local notation "J" => TypedDefEq ext pg E eqs U' safety
local notation "L" => Check.Lift ext pg E eqs U' safety

/-- Denotation bridge for a closed telescope domain node in **any** `Backing`
and at **any** closure origin `orig : Nat`: because `doms[k].instL us` is closed
at depth `k = argPlaces.length`, the outer shift `d - orig` vanishes. -/
theorem denoteAt_clos_eq_substAll_zero
    {d orig k : Nat} {domNode : Node} {dom : Expr}
    {argPlaces : List (Place Node ExprHead)}
    (hclosed : dom.ClosedN k)
    (hlen : argPlaces.length = k)
    (hdomNode : V.denoteNode b domNode = dom) :
    denoteAt V b d (.clos domNode argPlaces orig) =
      dom.substAll (argPlaces.map (denoteAt V b d)) 0 := by
  rw [denoteAt_clos_eq_substAll, hdomNode]
  exact substAll_shift_irrel
    (by simpa [List.length_map, hlen] using hclosed) (d - orig) 0

/-- **Main one-shot `Place` telescope domain-formation theorem (general policy):**
Bridges `telescope_next_domain_formed` through `DirectionalCast.denoteAt_clos_eq_substAll`
to any `Backing exprSyntax B Node` (in-memory `exprBacking`, `flatTableBacking`,
`fnTableBacking`, or file-offset tables) and any closure origin `orig : Nat`. -/
theorem place_telescope_next_domain_formed
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {d orig k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL us)
    {argPlaces : List (Place Node ExprHead)}
    (assigned : GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) (argPlaces.map (denoteAt V b d))) :
    J Γ
      (denoteAt V b d (.clos domNode argPlaces orig))
      (denoteAt V b d (.clos domNode argPlaces orig))
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) := by
  have hcl : (doms[k].instL us).ClosedN k := (formed.domClosedN_nil closed hk).instL us
  have hlen : argPlaces.length = k := by
    have hsize := assigned.size
    rw [List.length_map, List.length_map, telescopePrefix_length (Nat.le_of_lt hk)] at hsize
    exact hsize.symm
  rw [denoteAt_clos_eq_substAll_zero (V := V) (b := b) hcl hlen hdomNode]
  exact telescope_next_domain_formed closed formed hus hpg hk assigned

/-- Unconditional corollary of `place_telescope_next_domain_formed` for
`pg = .strictNeverZero`. -/
theorem place_telescope_next_domain_formed_strict
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext .strictNeverZero E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    {d orig k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL us)
    {argPlaces : List (Place Node ExprHead)}
    (assigned : GeneralFilling ext .strictNeverZero E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) (argPlaces.map (denoteAt V b d))) :
    TypedDefEq ext .strictNeverZero E eqs U' safety Γ
      (denoteAt V b d (.clos domNode argPlaces orig))
      (denoteAt V b d (.clos domNode argPlaces orig))
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) :=
  place_telescope_next_domain_formed closed formed hus (fun _ => projGuardStable_strict us)
    hk hdomNode assigned

/-- Unconditional corollary of `place_telescope_next_domain_formed` for the core
judgment (`ext = false`). -/
theorem place_telescope_next_domain_formed_core
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope false pg E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    {d orig k : Nat} (hk : k < doms.length)
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL us)
    {argPlaces : List (Place Node ExprHead)}
    (assigned : GeneralFilling false pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) (argPlaces.map (denoteAt V b d))) :
    TypedDefEq false pg E eqs U' safety Γ
      (denoteAt V b d (.clos domNode argPlaces orig))
      (denoteAt V b d (.clos domNode argPlaces orig))
      (.sort ((lvls[k]'(formed.length_eq ▸ hk)).inst us)) :=
  place_telescope_next_domain_formed closed formed hus (fun h => absurd h (by decide))
    hk hdomNode assigned

/-- **O(1) filling-advance step via `place_cast_sound`:**
Casting a checked argument `x` (represented by `xPlace`) against
`domPlace := .clos domNode argPlaces orig` extends `GeneralFilling` from length
`k` to `k + 1` simply by consing `xPlace :: argPlaces`. -/
theorem place_telescope_advance_filling
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {us : List VLevel}
    {d orig k : Nat} (hk : k < doms.length)
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true → L Γ (denoteAt V b d p) (denoteAt V b d q))
    {domNode : Node} (hdomNode : V.denoteNode b domNode = doms[k].instL us)
    {argPlaces : List (Place Node ExprHead)}
    {x : Expr} {inferredType xPlace : Place Node ExprHead}
    (hinf : inferredType.Valid exprSyntax d)
    (hdomValid : (Place.clos domNode argPlaces orig).Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (assigned : GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) (argPlaces.map (denoteAt V b d)))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos domNode argPlaces orig) = true) :
    GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms (k + 1)).map (·.instL us))
      ((xPlace :: argPlaces).map (denoteAt V b d)) := by
  have childCast : J Γ x x (denoteAt V b d (.clos domNode argPlaces orig)) :=
    place_cast_sound (V := V) (b := b) convCheck convSound hinf hdomValid child hconv
  have hcl : (doms[k].instL us).ClosedN k := (formed.domClosedN_nil closed hk).instL us
  have hlen : argPlaces.length = k := by
    have hsize := assigned.size
    rw [List.length_map, List.length_map, telescopePrefix_length (Nat.le_of_lt hk)] at hsize
    exact hsize.symm
  rw [denoteAt_clos_eq_substAll_zero (V := V) (b := b) hcl hlen hdomNode] at childCast
  rw [telescopePrefix_succ hk, List.map_cons, List.map_cons, hx]
  exact .next assigned childCast

/-- **One-step spine-consumption and next-domain-formation combinator:**
Checking argument `x` (represented by `xPlace`) against a valid Π-place exposed
via `openLayer` with domain `domPlace := .clos domNode argPlaces orig` and
codomain `codPlace` simultaneously:
1. Checks the dependent application `(.app a x)` with O(1) codomain
   `substBinder0 xPlace codPlace` (via `place_consume_cast_openLayer`);
2. Advances `GeneralFilling` from length `k` to `k + 1` in O(1) (`xPlace :: argPlaces`);
3. Immediately certifies formation of the next domain `dom_{k+1}` at
   `Sort (lvls[k+1].inst us)` with zero retyping. -/
theorem place_telescope_consume_step
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext pg E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    (hpg : ext = true → ProjGuardStable pg us)
    {d orig origNext k : Nat} (hk1 : k + 1 < doms.length)
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true → L Γ (denoteAt V b d p) (denoteAt V b d q))
    {a x : Expr} {domNode nextDomNode : Node}
    {argPlaces : List (Place Node ExprHead)}
    {piPlace codPlace inferredType xPlace : Place Node ExprHead}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace =
      .op .forallE [(0, .clos domNode argPlaces orig), (1, codPlace)])
    (hdomNode : V.denoteNode b domNode = (doms[k]'(Nat.lt_of_succ_lt hk1)).instL us)
    (hnextDomNode : V.denoteNode b nextDomNode = doms[k + 1].instL us)
    (hinf : inferredType.Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (assigned : GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) (argPlaces.map (denoteAt V b d)))
    (parent : J Γ a a (denoteAt V b d piPlace))
    (child : J Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos domNode argPlaces orig) = true) :
    J Γ (.app a x) (.app a x) (denoteAt V b d (substBinder0 xPlace codPlace)) ∧
    GeneralFilling ext pg E eqs U' safety Γ
      ((telescopePrefix doms (k + 1)).map (·.instL us))
      ((xPlace :: argPlaces).map (denoteAt V b d)) ∧
    J Γ
      (denoteAt V b d (.clos nextDomNode (xPlace :: argPlaces) origNext))
      (denoteAt V b d (.clos nextDomNode (xPlace :: argPlaces) origNext))
      (.sort ((lvls[k + 1]'(formed.length_eq ▸ hk1)).inst us)) := by
  have hdomValid : (Place.clos domNode argPlaces orig).Valid exprSyntax d := by
    have hmem : (0, Place.clos domNode argPlaces orig) ∈ (openLayer V b d piPlace).fields := by
      rw [hopen, NodeForm.fields]
      simp
    exact ⟨by simpa using openLayer_wf V b d hpiValid.1 _ hmem,
      openLayer_wellShaped V b d hpiValid.2 _ hmem⟩
  have happ :=
    place_consume_cast_openLayer (V := V) (b := b) convCheck convSound
      hpiValid hopen hinf hx parent child hconv
  have hfill :=
    place_telescope_advance_filling (V := V) (b := b) closed formed (Nat.lt_of_succ_lt hk1)
      convCheck convSound hdomNode hinf hdomValid hx assigned child hconv
  have hnext :=
    place_telescope_next_domain_formed (V := V) (b := b) (orig := origNext)
      closed formed hus hpg hk1 hnextDomNode hfill
  exact ⟨happ, hfill, hnext⟩

/-- Unconditional `pg = .strictNeverZero` corollary of `place_telescope_consume_step`. -/
theorem place_telescope_consume_step_strict
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope ext .strictNeverZero E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    {d orig origNext k : Nat} (hk1 : k + 1 < doms.length)
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        Check.Lift ext .strictNeverZero E eqs U' safety Γ (denoteAt V b d p) (denoteAt V b d q))
    {a x : Expr} {domNode nextDomNode : Node}
    {argPlaces : List (Place Node ExprHead)}
    {piPlace codPlace inferredType xPlace : Place Node ExprHead}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace =
      .op .forallE [(0, .clos domNode argPlaces orig), (1, codPlace)])
    (hdomNode : V.denoteNode b domNode = (doms[k]'(Nat.lt_of_succ_lt hk1)).instL us)
    (hnextDomNode : V.denoteNode b nextDomNode = doms[k + 1].instL us)
    (hinf : inferredType.Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (assigned : GeneralFilling ext .strictNeverZero E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) (argPlaces.map (denoteAt V b d)))
    (parent : TypedDefEq ext .strictNeverZero E eqs U' safety Γ a a (denoteAt V b d piPlace))
    (child : TypedDefEq ext .strictNeverZero E eqs U' safety Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos domNode argPlaces orig) = true) :
    TypedDefEq ext .strictNeverZero E eqs U' safety Γ
      (.app a x) (.app a x) (denoteAt V b d (substBinder0 xPlace codPlace)) ∧
    GeneralFilling ext .strictNeverZero E eqs U' safety Γ
      ((telescopePrefix doms (k + 1)).map (·.instL us))
      ((xPlace :: argPlaces).map (denoteAt V b d)) ∧
    TypedDefEq ext .strictNeverZero E eqs U' safety Γ
      (denoteAt V b d (.clos nextDomNode (xPlace :: argPlaces) origNext))
      (denoteAt V b d (.clos nextDomNode (xPlace :: argPlaces) origNext))
      (.sort ((lvls[k + 1]'(formed.length_eq ▸ hk1)).inst us)) :=
  place_telescope_consume_step closed formed hus (fun _ => projGuardStable_strict us) hk1
    convCheck convSound hpiValid hopen hdomNode hnextDomNode hinf hx assigned parent child hconv

/-- Unconditional `ext = false` corollary of `place_telescope_consume_step`. -/
theorem place_telescope_consume_step_core
    (closed : EnvClosed E eqs)
    {doms : List Expr} {lvls : List VLevel}
    (formed : FormedTelescope false pg E eqs U safety [] doms lvls)
    {us : List VLevel} (hus : ∀ u ∈ us, u.WF U')
    {d orig origNext k : Nat} (hk1 : k + 1 < doms.length)
    (convCheck : Place Node ExprHead → Place Node ExprHead → Bool)
    (convSound : ∀ p q, p.Valid exprSyntax d → q.Valid exprSyntax d →
      convCheck p q = true →
        Check.Lift false pg E eqs U' safety Γ (denoteAt V b d p) (denoteAt V b d q))
    {a x : Expr} {domNode nextDomNode : Node}
    {argPlaces : List (Place Node ExprHead)}
    {piPlace codPlace inferredType xPlace : Place Node ExprHead}
    (hpiValid : piPlace.Valid exprSyntax d)
    (hopen : openLayer V b d piPlace =
      .op .forallE [(0, .clos domNode argPlaces orig), (1, codPlace)])
    (hdomNode : V.denoteNode b domNode = (doms[k]'(Nat.lt_of_succ_lt hk1)).instL us)
    (hnextDomNode : V.denoteNode b nextDomNode = doms[k + 1].instL us)
    (hinf : inferredType.Valid exprSyntax d)
    (hx : denoteAt V b d xPlace = x)
    (assigned : GeneralFilling false pg E eqs U' safety Γ
      ((telescopePrefix doms k).map (·.instL us)) (argPlaces.map (denoteAt V b d)))
    (parent : TypedDefEq false pg E eqs U' safety Γ a a (denoteAt V b d piPlace))
    (child : TypedDefEq false pg E eqs U' safety Γ x x (denoteAt V b d inferredType))
    (hconv : convCheck inferredType (.clos domNode argPlaces orig) = true) :
    TypedDefEq false pg E eqs U' safety Γ
      (.app a x) (.app a x) (denoteAt V b d (substBinder0 xPlace codPlace)) ∧
    GeneralFilling false pg E eqs U' safety Γ
      ((telescopePrefix doms (k + 1)).map (·.instL us))
      ((xPlace :: argPlaces).map (denoteAt V b d)) ∧
    TypedDefEq false pg E eqs U' safety Γ
      (denoteAt V b d (.clos nextDomNode (xPlace :: argPlaces) origNext))
      (denoteAt V b d (.clos nextDomNode (xPlace :: argPlaces) origNext))
      (.sort ((lvls[k + 1]'(formed.length_eq ▸ hk1)).inst us)) :=
  place_telescope_consume_step closed formed hus (fun h => absurd h (by decide)) hk1
    convCheck convSound hpiValid hopen hdomNode hnextDomNode hinf hx assigned parent child hconv

end PlaceTheorems

/-! ## 6. Positive and negative controls -/

namespace Controls

/-! ### Positive controls: polymorphic 3-binder dependent Π-telescope with `.ldecl` on `FlatExprTable` -/

/-- Polymorphic 3-binder dependent telescope (`U = 1`, parameter `u := .param 0`):
* Binder 0: `α : Sort u`
* Binder 1: `P : α → Prop`
* Binder 2: `h : ∀ (x : α), P x` (depends on both `α` and `P`). -/
def polyDepDoms : List Expr :=
  [ .sort (.param 0),
    .forallE (.bvar 0) (.sort .zero),
    .forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)) ]

/-- Corresponding binder universe levels for `polyDepDoms`. -/
def polyDepLvls : List VLevel :=
  [ .succ (.param 0),
    .imax (.param 0) (.succ .zero),
    .imax (.param 0) .zero ]

/-- Constructive proof from scratch that `polyDepDoms` is a formed telescope
under `ext = true, pg = .strictNeverZero, U = 1, safety = .safe` over `[]`. -/
theorem polyDepDoms_formed :
    FormedTelescope true .strictNeverZero Env.empty (fun _ => False) 1 .safe []
      polyDepDoms polyDepLvls := by
  have h0 : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 1 .safe []
      (.sort (.param 0)) (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF (by decide) (by decide) rfl
  have h1 : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 1 .safe
      [.cdecl (.sort (.param 0))]
      (.forallE (.bvar 0) (.sort .zero)) (.forallE (.bvar 0) (.sort .zero))
      (.sort (.imax (.param 0) (.succ .zero))) :=
    .forallEDF (.bvar .zeroC) (.sortDF (by decide) (by decide) rfl)
  have h2 : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 1 .safe
      [.cdecl (.forallE (.bvar 0) (.sort .zero)), .cdecl (.sort (.param 0))]
      (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)))
      (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)))
      (.sort (.imax (.param 0) .zero)) :=
    .forallEDF (.bvar (.succ .zeroC))
      (TypedDefEq.appDF (B := .sort .zero) (.bvar (.succ .zeroC)) (.bvar .zeroC))
  exact .cons h0 (.cons h1 (.cons h2 .nil))

/-- Ambient context containing a local `let`-binding `let L : Type := Prop` (`d = 1`). -/
def letPropCtx : List LocalDecl :=
  [.ldecl (.sort (.succ .zero)) (.sort .zero)]

/-- Flat `Array` DAG table storing the specialized telescope domains and terms:
* `0`: `bvar 0`
* `1`: `bvar 1`
* `2`: `app (bvar 1) (bvar 0)` (`P x`)
* `3`: `forallE (bvar 1) #2` (`dom₂ = ∀ (x : α), P x`)
* `4`: `lam (bvar 0) (bvar 0)` (`fun (x : L) => x`)
* `5`: `Sort 0` (`Prop`)
* `6`: `Sort 1` (`Type`)
* `7`: `forallE (bvar 0) #5` (`dom₁ = α → Prop`)
* `8`: `forallE #3 #6` (`(∀ x : α, P x) → Type`)
* `9`: `forallE #7 #8` (`(P : α → Prop) → (∀ x : α, P x) → Type`). -/
def polyDepFlatTable : FlatExprTable where
  entries := #[
    .bvar 0,
    .bvar 1,
    .op .app [(0, 1), (0, 0)],
    .op .forallE [(0, 1), (1, 2)],
    .op .lam [(0, 0), (1, 0)],
    .op (.sort .zero) [],
    .op (.sort (.succ .zero)) [],
    .op .forallE [(0, 0), (1, 5)],
    .op .forallE [(0, 3), (1, 6)],
    .op .forallE [(0, 7), (1, 8)]
  ]
  wf := by
    intro i hi head fs hEntry
    have hlt : i < 10 := hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · cases hEntry
    · cases hEntry
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
    · cases hEntry
      refine ⟨rfl, fun p hp => ?_⟩
      simp at hp; rcases hp with rfl | rfl <;> decide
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
    · omega

private theorem polyDepFlatTable_denotes :
    polyDepFlatTable.denote 0 = .bvar 0 ∧
    polyDepFlatTable.denote 1 = .bvar 1 ∧
    polyDepFlatTable.denote 2 = .app (.bvar 1) (.bvar 0) ∧
    polyDepFlatTable.denote 3 = .forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)) ∧
    polyDepFlatTable.denote 4 = .lam (.bvar 0) (.bvar 0) ∧
    polyDepFlatTable.denote 5 = .sort .zero ∧
    polyDepFlatTable.denote 6 = .sort (.succ .zero) ∧
    polyDepFlatTable.denote 7 = .forallE (.bvar 0) (.sort .zero) ∧
    polyDepFlatTable.denote 8 = .forallE (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0))) (.sort (.succ .zero)) ∧
    polyDepFlatTable.denote 9 =
      .forallE (.forallE (.bvar 0) (.sort .zero))
        (.forallE (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0))) (.sort (.succ .zero))) := by
  have hd0 : polyDepFlatTable.denote 0 = .bvar 0 := by rw [FlatExprTable.denote]; rfl
  have hd1 : polyDepFlatTable.denote 1 = .bvar 1 := by rw [FlatExprTable.denote]; rfl
  have hd2 : polyDepFlatTable.denote 2 = .app (.bvar 1) (.bvar 0) := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; simp [hd0, hd1, exprMkNode]
  have hd3 : polyDepFlatTable.denote 3 = .forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)) := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; simp [hd1, hd2, exprMkNode]
  have hd4 : polyDepFlatTable.denote 4 = .lam (.bvar 0) (.bvar 0) := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; simp [hd0, exprMkNode]
  have hd5 : polyDepFlatTable.denote 5 = .sort .zero := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; rfl
  have hd6 : polyDepFlatTable.denote 6 = .sort (.succ .zero) := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; rfl
  have hd7 : polyDepFlatTable.denote 7 = .forallE (.bvar 0) (.sort .zero) := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; simp [hd0, hd5, exprMkNode]
  have hd8 : polyDepFlatTable.denote 8 =
      .forallE (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0))) (.sort (.succ .zero)) := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; simp [hd3, hd6, exprMkNode]
  have hd9 : polyDepFlatTable.denote 9 =
      .forallE (.forallE (.bvar 0) (.sort .zero))
        (.forallE (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0))) (.sort (.succ .zero))) := by
    rw [polyDepFlatTable.denote_op (by decide) rfl]; simp [hd7, hd8, exprMkNode]
  exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩

/-- Helper typing argument 1 `fun (x : L) => x : L → Prop` in `letPropCtx` by
actually zeta-unfolding the `.ldecl` `let L : Type := Prop` via `bvarZeta`. -/
private theorem arg1_typed_in_letPropCtx :
    TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      (.lam (.bvar 0) (.bvar 0)) (.lam (.bvar 0) (.bvar 0))
      (.forallE (.bvar 0) (.sort .zero)) := by
  have hzeta : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe
      (.cdecl (.bvar 0) :: letPropCtx) (.bvar 1) (.sort .zero) (.sort (.succ .zero)) :=
    .bvarZeta rfl (.succ .zero)
  have hbody : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe
      (.cdecl (.bvar 0) :: letPropCtx) (.bvar 0) (.bvar 0) (.sort .zero) :=
    .defeqDF hzeta (.bvar .zeroC)
  exact .lamDF (.bvar .zeroL) hbody

/-- **Positive Control 1 (`FlatExprTable` + `.ldecl` + `orig = 0` at `d = 1`):**
Specializes `polyDepDoms` with `us = [.succ .zero]` (`u := 1`, `U' = 0`) in the
ambient context `letPropCtx := [let L : Type := Prop]`, supplies checked prefix
arguments `α := L` (`.rigid 0`) and `P := fun (x : L) => x` (`.clos 4 [] 1`,
typed using `bvarZeta` on the `.ldecl`!), and derives formation of the 3rd
instantiated domain `∀ (x : L), (fun y : L => y) x` at `Sort (imax 1 0)`
directly via `place_telescope_next_domain_formed_strict` without retyping. -/
theorem positive_formed_telescope_example :
    let arg0Place : Place Nat ExprHead := .rigid 0
    let arg1Place : Place Nat ExprHead := .clos 4 [] 1
    let dom2Place : Place Nat ExprHead := .clos 3 [arg1Place, arg0Place] 0
    TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      (denoteAt flatTableBacking polyDepFlatTable 1 dom2Place)
      (denoteAt flatTableBacking polyDepFlatTable 1 dom2Place)
      (.sort (.imax (.succ .zero) .zero)) ∧
    denoteAt flatTableBacking polyDepFlatTable 1 dom2Place =
      .forallE (.bvar 0) (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)) := by
  obtain ⟨_, _, _, hd3, hd4, _, _, _, _, _⟩ := polyDepFlatTable_denotes
  let arg0Place : Place Nat ExprHead := .rigid 0
  let arg1Place : Place Nat ExprHead := .clos 4 [] 1
  let dom2Place : Place Nat ExprHead := .clos 3 [arg1Place, arg0Place] 0
  have hden0 : denoteAt flatTableBacking polyDepFlatTable 1 arg0Place = .bvar 0 := by
    rw [denoteAt_rigid]; rfl
  have hden1 : denoteAt flatTableBacking polyDepFlatTable 1 arg1Place = .lam (.bvar 0) (.bvar 0) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd4, Expr.substAll_nil, Expr.liftN_zero]
  have hfill0 : GeneralFilling true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      ((telescopePrefix polyDepDoms 1).map (·.instL [.succ .zero]))
      ([arg0Place].map (denoteAt flatTableBacking polyDepFlatTable 1)) := by
    simp only [telescopePrefix, polyDepDoms, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, hden0, Expr.instL, VLevel.inst]
    exact .next .empty (.bvar .zeroL)
  have hfill1 : GeneralFilling true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      ((telescopePrefix polyDepDoms 2).map (·.instL [.succ .zero]))
      ([arg1Place, arg0Place].map (denoteAt flatTableBacking polyDepFlatTable 1)) := by
    rw [List.map_cons, hden1]
    have hstep :
        TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
          (.lam (.bvar 0) (.bvar 0)) (.lam (.bvar 0) (.bvar 0))
          (((Expr.forallE (.bvar 0) (.sort .zero)).instL [.succ .zero]).substAll
            ([arg0Place].map (denoteAt flatTableBacking polyDepFlatTable 1)) 0) := by
      simpa [hden0, Expr.instL, VLevel.inst, Expr.substAll] using arg1_typed_in_letPropCtx
    exact .next hfill0 hstep
  have hformed :
      TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
        (denoteAt flatTableBacking polyDepFlatTable 1 dom2Place)
        (denoteAt flatTableBacking polyDepFlatTable 1 dom2Place)
        (.sort (.imax (.succ .zero) .zero)) := by
    simpa [polyDepLvls, VLevel.inst] using
      place_telescope_next_domain_formed_strict (V := flatTableBacking) (b := polyDepFlatTable)
        (d := 1) (orig := 0) (k := 2) (domNode := 3) (us := [.succ .zero])
        envClosed_empty polyDepDoms_formed (by decide) (by decide)
        (by simpa [flatTableBacking, polyDepDoms, Expr.instL] using hd3) hfill1
  have hden2 : denoteAt flatTableBacking polyDepFlatTable 1 dom2Place =
      .forallE (.bvar 0) (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)) := by
    rw [denoteAt_clos_eq_substAll]
    simp only [List.map_cons, List.map_nil, hden0, hden1]
    simp [flatTableBacking, hd3, Expr.substAll, Expr.liftN]
  exact ⟨hformed, hden2⟩

/-- **Positive Control 2 (O(1) step combinator `place_telescope_consume_step_strict`):**
Steps the same polymorphic 3-binder telescope on `polyDepFlatTable` from `k = 1`
to `k = 2` via `place_telescope_consume_step_strict` with `eqPlaceAt`, simultaneously
checking the dependent application, extending `GeneralFilling` in O(1) to
`[.clos 4 [] 1, .rigid 0]`, and certifying formation of `dom₂` without retyping. -/
theorem positive_place_telescope_consume_step_example :
    let arg0Place : Place Nat ExprHead := .rigid 0
    let arg1Place : Place Nat ExprHead := .clos 4 [] 1
    let fnExpr : Expr :=
      .lam (.forallE (.bvar 0) (.sort .zero))
        (.lam (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0))) (.sort .zero))
    let cod1Place : Place Nat ExprHead := Place.enterBinders 1 1 8 [arg0Place] 0
    TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      (.app fnExpr (.lam (.bvar 0) (.bvar 0))) (.app fnExpr (.lam (.bvar 0) (.bvar 0)))
      (denoteAt flatTableBacking polyDepFlatTable 1 (substBinder0 arg1Place cod1Place)) ∧
    GeneralFilling true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      ((telescopePrefix polyDepDoms 2).map (·.instL [.succ .zero]))
      ([arg1Place, arg0Place].map (denoteAt flatTableBacking polyDepFlatTable 1)) ∧
    TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      (denoteAt flatTableBacking polyDepFlatTable 1 (.clos 3 [arg1Place, arg0Place] 0))
      (denoteAt flatTableBacking polyDepFlatTable 1 (.clos 3 [arg1Place, arg0Place] 0))
      (.sort (.imax (.succ .zero) .zero)) := by
  obtain ⟨_, _, _, hd3, hd4, _, _, hd7, _, hd9⟩ := polyDepFlatTable_denotes
  let arg0Place : Place Nat ExprHead := .rigid 0
  let arg1Place : Place Nat ExprHead := .clos 4 [] 1
  let piPlace : Place Nat ExprHead := .clos 9 [arg0Place] 0
  let dom1Place : Place Nat ExprHead := .clos 7 [arg0Place] 0
  let cod1Place : Place Nat ExprHead := Place.enterBinders 1 1 8 [arg0Place] 0
  let fnExpr : Expr :=
    .lam (.forallE (.bvar 0) (.sort .zero))
      (.lam (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0))) (.sort .zero))
  have hden0 : denoteAt flatTableBacking polyDepFlatTable 1 arg0Place = .bvar 0 := by
    rw [denoteAt_rigid]; rfl
  have hden1 : denoteAt flatTableBacking polyDepFlatTable 1 arg1Place = .lam (.bvar 0) (.bvar 0) := by
    rw [denoteAt_clos_eq_substAll]
    simp [flatTableBacking, hd4, Expr.substAll_nil, Expr.liftN_zero]
  have harg0Valid : arg0Place.Valid exprSyntax 1 :=
    ⟨by rw [Place.wf_rigid]; decide, by rw [Place.wellShaped_rigid]; trivial⟩
  have hpiValid : piPlace.Valid exprSyntax 1 := by
    refine ⟨?_, ?_⟩
    · rw [Place.wf_clos]
      refine ⟨Nat.zero_le 1, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      exact hq ▸ harg0Valid.1
    · rw [Place.wellShaped_clos]
      intro q hq
      simp only [List.mem_singleton] at hq
      exact hq ▸ harg0Valid.2
  have hdom1Valid : dom1Place.Valid exprSyntax 1 := by
    refine ⟨?_, ?_⟩
    · rw [Place.wf_clos]
      refine ⟨Nat.zero_le 1, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      exact hq ▸ harg0Valid.1
    · rw [Place.wellShaped_clos]
      intro q hq
      simp only [List.mem_singleton] at hq
      exact hq ▸ harg0Valid.2
  have hopen : openLayer flatTableBacking polyDepFlatTable 1 piPlace =
      .op .forallE [(0, dom1Place), (1, cod1Place)] := by
    show openLayer flatTableBacking polyDepFlatTable 1 (.clos 9 [arg0Place] 0) = _
    rw [openLayer]; rfl
  have hfn : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      fnExpr fnExpr (denoteAt flatTableBacking polyDepFlatTable 1 piPlace) := by
    have hpiDen : denoteAt flatTableBacking polyDepFlatTable 1 piPlace =
        .forallE (.forallE (.bvar 0) (.sort .zero))
          (.forallE (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0))) (.sort (.succ .zero))) := by
      rw [denoteAt_clos_eq_substAll]
      simp only [List.map_cons, List.map_nil, hden0]
      simp [flatTableBacking, hd9, Expr.substAll, Expr.liftN]
    rw [hpiDen]
    have hdom1T : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
        (.forallE (.bvar 0) (.sort .zero)) (.forallE (.bvar 0) (.sort .zero))
        (.sort (.imax (.succ .zero) (.succ .zero))) :=
      .forallEDF (.bvar .zeroL) (.sortDF trivial trivial rfl)
    have hdom2T : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe
        (.cdecl (.forallE (.bvar 0) (.sort .zero)) :: letPropCtx)
        (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)))
        (.forallE (.bvar 1) (.app (.bvar 1) (.bvar 0)))
        (.sort (.imax (.succ .zero) .zero)) :=
      .forallEDF (.bvar (.succ .zeroL))
        (TypedDefEq.appDF (B := .sort .zero) (.bvar (.succ .zeroC)) (.bvar .zeroC))
    exact .lamDF hdom1T (.lamDF hdom2T (.sortDF trivial trivial rfl))
  have hchild : TypedDefEq true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      (.lam (.bvar 0) (.bvar 0)) (.lam (.bvar 0) (.bvar 0))
      (denoteAt flatTableBacking polyDepFlatTable 1 dom1Place) := by
    have hdom1Den : denoteAt flatTableBacking polyDepFlatTable 1 dom1Place =
        .forallE (.bvar 0) (.sort .zero) := by
      rw [denoteAt_clos_eq_substAll]
      simp only [List.map_cons, List.map_nil, hden0]
      simp [flatTableBacking, hd7, Expr.substAll]
    rw [hdom1Den]
    exact arg1_typed_in_letPropCtx
  have hfill0 : GeneralFilling true .strictNeverZero Env.empty (fun _ => False) 0 .safe letPropCtx
      ((telescopePrefix polyDepDoms 1).map (·.instL [.succ .zero]))
      ([arg0Place].map (denoteAt flatTableBacking polyDepFlatTable 1)) := by
    simp only [telescopePrefix, polyDepDoms, List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, hden0, Expr.instL, VLevel.inst]
    exact .next .empty (.bvar .zeroL)
  have hconv : eqPlaceAt flatTableBacking polyDepFlatTable 1 dom1Place 1 dom1Place = true :=
    (eqPlaceAt_iff flatTableBacking polyDepFlatTable
      hdom1Valid.1 hdom1Valid.2 hdom1Valid.1 hdom1Valid.2).mpr rfl
  have hstep :=
    place_telescope_consume_step_strict (V := flatTableBacking) (b := polyDepFlatTable)
      (d := 1) (orig := 0) (origNext := 0) (k := 1) (domNode := 7) (nextDomNode := 3)
      (us := [.succ .zero])
      envClosed_empty polyDepDoms_formed (by decide) (by decide)
      (fun p q => eqPlaceAt flatTableBacking polyDepFlatTable 1 p 1 q)
      (fun p q hp hq h => by
        rw [(eqPlaceAt_iff flatTableBacking polyDepFlatTable hp.1 hp.2 hq.1 hq.2).mp h]
        exact Check.Lift.refl _)
      hpiValid hopen
      (by simpa [flatTableBacking, polyDepDoms, Expr.instL, VLevel.inst] using hd7)
      (by simpa [flatTableBacking, polyDepDoms, Expr.instL] using hd3)
      hdom1Valid hden1 hfill0 hfn hchild hconv
  exact ⟨hstep.1, hstep.2.1, by simpa [polyDepLvls, VLevel.inst] using hstep.2.2⟩

/-! ### Negative Control 1: `semEqZero` fails `ProjGuardStable` on an actual `FormedTelescope` -/

/-- **Negative Control 1:** In the closed environment `MetatheoryControl.wEnv`,
the 1-binder projection telescope `[c.{u}.1]` is an actual `FormedTelescope` under
`ext = true, pg = .semEqZero`, and `us := [.zero]` is well-scoped at `U' = 0`,
yet `ProjGuardStable .semEqZero [.zero]` is **provably false** (and the
instantiated projection guard fails at `u := 0`). Thus the explicit
`ext = true → ProjGuardStable pg us` premise cannot be dropped under `semEqZero`. -/
theorem negative_semEqZero_guard_fails :
    EnvClosed MetatheoryControl.wEnv (fun _ => False) ∧
    FormedTelescope true .semEqZero MetatheoryControl.wEnv (fun _ => False) 1 .safe []
      [.proj MetatheoryControl.kS 0 (.const MetatheoryControl.kC [.param 0])] [.zero] ∧
    (∀ u ∈ ([VLevel.zero] : List VLevel), u.WF 0) ∧
    ¬ ProjGuardStable .semEqZero [.zero] ∧
    ¬ projFieldAllowed .semEqZero ((VLevel.param 0).inst [.zero]) (.succ .zero) :=
  ⟨MetatheoryControl.wEnv_closed,
   .cons MetatheoryControl.proj_poly .nil,
   by decide,
   MetatheoryControl.projGuardStable_semEqZero_fails,
   MetatheoryControl.proj_inst_guard_fails⟩

/-! ### Negative Control 2: Syntactically-shaped Π-terms with unformed domains -/

/-- A syntactically-shaped Π-term `∀ (_ : bvar 0), Prop` whose codomain is
well-sorted at depth 1, while its domain `bvar 0` is ill-scoped at `Γ = []`. -/
def unformedDomPi : Expr := .forallE (.bvar 0) (.sort .zero)

/-- **Negative Control 2:** For every closed environment and every `(ext, pg, U, safety)`:
1. The codomain `Prop` of `unformedDomPi` is well-sorted under `.cdecl (.bvar 0)`;
2. The domain `.bvar 0` is provably NOT well-sorted at `Γ = []` (for any level `l`);
3. `FormedTelescope` is provably FALSE for `[.bvar 0]` (for any `lvls`);
4. `FormedTelescope` is also provably FALSE for `[.sort .zero, .bvar 1]` (even
   though binder 0 is well-formed, an unformed binder 1 cannot be omitted).

This demonstrates why isolated per-binder formation provenance cannot be omitted
or forged from syntactic Π-shape alone. -/
theorem negative_unformed_domain_fails {ext : Bool} {pg : ProjGuardPolicy}
    {E : Env} {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (closed : EnvClosed E eqs) :
    TypedDefEq ext pg E eqs U safety [.cdecl (.bvar 0)] (.sort .zero) (.sort .zero)
      (.sort (.succ .zero)) ∧
    (∀ l : VLevel, ¬ TypedDefEq ext pg E eqs U safety [] (.bvar 0) (.bvar 0) (.sort l)) ∧
    (∀ lvls : List VLevel, ¬ FormedTelescope ext pg E eqs U safety [] [.bvar 0] lvls) ∧
    (∀ lvls : List VLevel,
      ¬ FormedTelescope ext pg E eqs U safety [] [.sort .zero, .bvar 1] lvls) := by
  refine ⟨.sortDF trivial trivial rfl, ?_, ?_, ?_⟩
  · intro l h
    have hcl := (TypedDefEq.closedN closed h trivial).1
    exact Nat.not_lt_zero 0 hcl
  · intro lvls hformed
    have hcl := hformed.domClosedN_nil closed (k := 0) (by decide)
    exact Nat.not_lt_zero 0 hcl
  · intro lvls hformed
    have hcl := hformed.domClosedN_nil closed (k := 1) (by decide)
    exact Nat.lt_irrefl 1 hcl

end Controls

end Mettapedia.Machines.Places.TelescopeFormation
