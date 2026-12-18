module

public import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
public import Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
public import Mettapedia.Languages.Lean.Spec.TypedDefEq
public import Mettapedia.Languages.Lean.Spec.Literals

/-!
# Soundness and Injectivity of Unary Natural-Number Literal Translation

Formalizes the Package 2c Item 8 translation of `natVal n` into unary constructor form
`Nat.succ^n Nat.zero` under `env.ContainsLits` (checked against an admitted `Nat` inductive block),
requiring no new `LeanLogic` inference rule and no new MM0 axiom:

1. `Spec.ofV (natLitVExpr n) = natLitSpecExpr n`.
2. `natLitSpecExpr_defEq_lit`: under `NatLiteralsReady E safety` (`Nat` inductive plus `Nat.zero`
   and `Nat.succ` with their Prelude types), `.lit (.natVal n)` is definitionally equal to
   `natLitSpecExpr n` at type `Nat` in `Spec.TypedDefEq true pg E eqs U safety Γ`.
3. `natLitVExpr_hasType`: in `Lean4Lean`'s `VEnv`, whenever `Nat.zero : Nat` and
   `Nat.succ : Nat → Nat` are declared, `natLitVExpr n` has type `Nat` in every context.
4. `isNatInductBlock_spec`: whenever `ArenaInductBlock.isNatInductBlock blk = true`, its exported
   `Nat`, `Nat.zero`, and `Nat.succ` entries match Lean Prelude's `Nat` specification.
5. `exprApart_natLitVExpr_injective` and `projExprApart_natLitSpecExpr_injective`: distinct
   natural-number literals `m ≠ n` encode to distinct MM0 `Preterm`s (preventing silent literal
   aliasing or forged literal statements from matching the independent statement or license check).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0.Kernel (Preterm)
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.Lean

/-! ## 1. Agreement between `VExpr` and `Spec.Expr` unary representations -/

theorem natLitNames_eq_spec :
    natLitTypeName = Spec.natName ∧
    natLitZeroName = Spec.natZeroName ∧
    natLitSuccName = Spec.natSuccName :=
  ⟨rfl, rfl, rfl⟩

theorem ofV_natLitVExpr (n : Nat) : Spec.ofV (natLitVExpr n) = natLitSpecExpr n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [natLitVExpr, natLitSpecExpr, Spec.ofV, ih]

/-! ## 2. Minimal Prelude `Nat` readiness and `Spec.TypedDefEq` soundness -/

/-- Environment premise for natural-number literal translation (without requiring `String`/`Char`). -/
structure NatLiteralsReady (E : Spec.Env) (safety : Lean.DefinitionSafety) : Prop where
  nat : E.lookup Spec.natName = some Spec.natInductInfo
  natZero : Spec.DeclaredAs E safety Spec.natZeroName 0 (.const Spec.natName [])
  natSucc : Spec.DeclaredAs E safety Spec.natSuccName 0
    (.forallE (.const Spec.natName []) (.const Spec.natName []))

theorem NatLiteralsReady.mono {E E' : Spec.Env} {safety : Lean.DefinitionSafety}
    (h : NatLiteralsReady E safety)
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci) :
    NatLiteralsReady E' safety where
  nat := hlk h.nat
  natZero := h.natZero.mono hlk
  natSucc := h.natSucc.mono hlk

/-- Under `NatLiteralsReady`, every natural-number literal `.lit (.natVal n)` is definitionally equal
to its unary constructor expansion `natLitSpecExpr n` (`Nat.succ^n Nat.zero`) at type `Nat`,
and `natLitSpecExpr n` is well-typed at `Nat`. -/
theorem natLitSpecExpr_defEq_lit {E : Spec.Env} {safety : Lean.DefinitionSafety}
    {pg : Spec.ProjGuardPolicy} {eqs : Spec.Equation → Prop} {U : Nat} {Γ : List Spec.LocalDecl}
    (hnat : NatLiteralsReady E safety) :
    ∀ n : Nat,
      Spec.TypedDefEq true pg E eqs U safety Γ (.lit (.natVal n)) (natLitSpecExpr n)
        (.const Spec.natName []) ∧
      Spec.TypedDefEq true pg E eqs U safety Γ (natLitSpecExpr n) (natLitSpecExpr n)
        (.const Spec.natName [])
  | 0 => by
      have h0 : Spec.TypedDefEq true pg E eqs U safety Γ
          (natLitSpecExpr 0) (natLitSpecExpr 0) (.const Spec.natName []) :=
        hnat.natZero.typed (by decide)
      have hdef : Spec.TypedDefEq true pg E eqs U safety Γ
          (.lit (.natVal 0)) (natLitSpecExpr 0) (.const Spec.natName []) :=
        Spec.TypedDefEq.natLitDF rfl hnat.nat h0
      exact ⟨hdef, h0⟩
  | k + 1 => by
      obtain ⟨hLitK, hUnK⟩ := natLitSpecExpr_defEq_lit hnat k
      have hSucc : Spec.TypedDefEq true pg E eqs U safety Γ
          (.const Spec.natSuccName []) (.const Spec.natSuccName [])
          (.forallE (.const Spec.natName []) (.const Spec.natName [])) :=
        hnat.natSucc.typed (by decide)
      have hLitKRefl : Spec.TypedDefEq true pg E eqs U safety Γ
          (.lit (.natVal k)) (.lit (.natVal k)) (.const Spec.natName []) :=
        .trans hLitK (.symm hLitK)
      have hCtorRefl : Spec.TypedDefEq true pg E eqs U safety Γ
          (Spec.natLitToConstructor (k + 1)) (Spec.natLitToConstructor (k + 1))
          (.const Spec.natName []) :=
        .appDF hSucc hLitKRefl
      have hStep1 : Spec.TypedDefEq true pg E eqs U safety Γ
          (.lit (.natVal (k + 1))) (Spec.natLitToConstructor (k + 1)) (.const Spec.natName []) :=
        Spec.TypedDefEq.natLitDF rfl hnat.nat hCtorRefl
      have hStep2 : Spec.TypedDefEq true pg E eqs U safety Γ
          (Spec.natLitToConstructor (k + 1)) (natLitSpecExpr (k + 1)) (.const Spec.natName []) :=
        .appDF hSucc hLitK
      have hUnSucc : Spec.TypedDefEq true pg E eqs U safety Γ
          (natLitSpecExpr (k + 1)) (natLitSpecExpr (k + 1)) (.const Spec.natName []) :=
        .appDF hSucc hUnK
      exact ⟨.trans hStep1 hStep2, hUnSucc⟩

/-! ## 3. `Lean4Lean` `VEnv` typing of unary `natLitVExpr` -/

theorem natLitVExpr_hasType {env : VEnv} {U : Nat} {Γ : List VExpr}
    (hZero : env.constants natLitZeroName = some ⟨0, .const natLitTypeName []⟩)
    (hSucc : env.constants natLitSuccName =
      some ⟨0, .forallE (.const natLitTypeName []) (.const natLitTypeName [])⟩) :
    ∀ n : Nat, env.HasType U Γ (natLitVExpr n) (.const natLitTypeName [])
  | 0 => by
      simpa [VEnv.HasType, natLitVExpr, VExpr.instL] using
        (VEnv.IsDefEq.constDF (env := env) (uvars := U) (Γ := Γ)
          (c := natLitZeroName) (ci := ⟨0, .const natLitTypeName []⟩)
          (ls := []) (ls' := []) hZero (by simp) (by simp) rfl .nil)
  | k + 1 => by
      have hk := natLitVExpr_hasType (U := U) (Γ := Γ) hZero hSucc k
      have hs : env.HasType U Γ (.const natLitSuccName [])
          (.forallE (.const natLitTypeName []) (.const natLitTypeName [])) := by
        simpa [VEnv.HasType, VExpr.instL] using
          (VEnv.IsDefEq.constDF (env := env) (uvars := U) (Γ := Γ)
            (c := natLitSuccName)
            (ci := ⟨0, .forallE (.const natLitTypeName []) (.const natLitTypeName [])⟩)
            (ls := []) (ls' := []) hSucc (by simp) (by simp) rfl .nil)
      simpa [VEnv.HasType, natLitVExpr, VExpr.inst] using VEnv.IsDefEq.appDF hs hk

/-! ## 4. Unpacking `ArenaInductBlock.isNatInductBlock` -/

/-- Exact structural consequences of `ArenaInductBlock.isNatInductBlock blk = true`:
the exported type is `Nat : Type 0` (matching `Spec.natInductInfo` metadata) and its two
constructors are `Nat.zero : Nat` and `Nat.succ : Nat → Nat`. -/
theorem isNatInductBlock_spec {blk : ArenaInductBlock} (h : blk.isNatInductBlock = true) :
    ∃ t cZero cSucc r,
      blk.types = [t] ∧ blk.ctors = [cZero, cSucc] ∧ blk.recs = [r] ∧
      t.name = natLitTypeName ∧ t.levelParams = [] ∧ t.type = .sort (.succ .zero) ∧
      t.numParams = 0 ∧ t.numIndices = 0 ∧ t.numNested = 0 ∧
      t.all = [natLitTypeName] ∧ t.ctors = [natLitZeroName, natLitSuccName] ∧
      t.isRec = true ∧ t.isReflexive = false ∧ t.isUnsafe = false ∧
      cZero.name = natLitZeroName ∧ cZero.induct = natLitTypeName ∧
      cZero.levelParams = [] ∧ cZero.cidx = 0 ∧ cZero.numParams = 0 ∧ cZero.numFields = 0 ∧
      cZero.isUnsafe = false ∧ cZero.type = .const natLitTypeName [] ∧
      cSucc.name = natLitSuccName ∧ cSucc.induct = natLitTypeName ∧
      cSucc.levelParams = [] ∧ cSucc.cidx = 1 ∧ cSucc.numParams = 0 ∧ cSucc.numFields = 1 ∧
      cSucc.isUnsafe = false ∧
      cSucc.type = .forallE (.const natLitTypeName []) (.const natLitTypeName []) ∧
      r.name = natLitRecName ∧ r.isUnsafe = false ∧ r.rules.length = 2 := by
  unfold ArenaInductBlock.isNatInductBlock at h
  cases hT : blk.types with
  | nil => simp [hT] at h
  | cons t ts =>
    cases ts with
    | cons _ _ => simp [hT] at h
    | nil =>
      cases hC : blk.ctors with
      | nil => simp [hT, hC] at h
      | cons cZero cs =>
        cases cs with
        | nil => simp [hT, hC] at h
        | cons cSucc cs2 =>
          cases cs2 with
          | cons _ _ => simp [hT, hC] at h
          | nil =>
            cases hR : blk.recs with
            | nil => simp [hT, hC, hR] at h
            | cons r rs =>
              cases rs with
              | cons _ _ => simp [hT, hC, hR] at h
              | nil =>
                simp only [hT, hC, hR, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
                  h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩,
                  h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩ := h
                have htType : t.type = .sort (.succ .zero) := by
                  generalize ht : t.type = e at h3
                  cases e with
                  | sort l =>
                      cases l with
                      | succ l' =>
                          cases l' with
                          | zero => rfl
                          | _ => simp at h3
                      | _ => simp at h3
                  | _ => simp at h3
                have hzType : cZero.type = .const natLitTypeName [] := by
                  generalize hz : cZero.type = e at h19
                  cases e with
                  | const n ls =>
                      cases ls with
                      | nil =>
                          simp at h19
                          rw [h19]
                      | cons _ _ => simp at h19
                  | _ => simp at h19
                have hsType : cSucc.type =
                    .forallE (.const natLitTypeName []) (.const natLitTypeName []) := by
                  generalize hs : cSucc.type = e at h27
                  cases e with
                  | forallE a b =>
                      cases a with
                      | const n1 ls1 =>
                          cases ls1 with
                          | nil =>
                              cases b with
                              | const n2 ls2 =>
                                  cases ls2 with
                                  | nil =>
                                      simp at h27
                                      rw [h27.1, h27.2]
                                  | cons _ _ => simp at h27
                              | _ => simp at h27
                          | cons _ _ => simp at h27
                      | _ => simp at h27
                  | _ => simp at h27
                exact ⟨t, cZero, cSucc, r, rfl, rfl, rfl,
                  h1, h2, htType, h4, h5, h6, h7, h8, h9, h10, h11,
                  h12, h13, h14, h15, h16, h17, h18, hzType,
                  h20, h21, h22, h23, h24, h25, h26, hsType,
                  h28, h29, h30⟩

/-! ## 5. Injectivity of MM0 apart-encoding on unary natural-number literals -/

theorem apartTerm_natLitVExpr (σ : Nat → Preterm) (next : Nat) (n : Nat) :
    (apartTerm σ next (natLitVExpr n)).2 = next := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [natLitVExpr, apartTerm, ih, Nat.max_self]

theorem exprApart_natLitVExpr_injective {m n : Nat}
    (h : exprApart (natLitVExpr m) = exprApart (natLitVExpr n)) : m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ k =>
          simp only [natLitVExpr, exprApart, apartTerm, op, List.foldl] at h
          cases h
  | succ j ih =>
      cases n with
      | zero =>
          simp only [natLitVExpr, exprApart, apartTerm, op, List.foldl] at h
          cases h
      | succ k =>
          simp only [natLitVExpr, exprApart, apartTerm, op, List.foldl] at h
          injection h with _ harg
          exact congrArg Nat.succ (ih harg)

theorem projExprApart_natLitSpecExpr_eq (n : Nat) :
    projExprApart (natLitSpecExpr n) = some (exprApart (natLitVExpr n)) := by
  rw [← ofV_natLitVExpr, projExprApart_ofV]

theorem projExprApart_natLitSpecExpr_injective {m n : Nat}
    (h : projExprApart (natLitSpecExpr m) = projExprApart (natLitSpecExpr n)) : m = n := by
  rw [projExprApart_natLitSpecExpr_eq, projExprApart_natLitSpecExpr_eq] at h
  injection h with h'
  exact exprApart_natLitVExpr_injective h'

/-! ## 6. Concrete bound verification -/

theorem natLitUnaryBound_eq : natLitUnaryBound = 64 := rfl

theorem parseNatValDecimal_examples :
    parseNatValDecimal natLitUnaryBound "0" = some (some 0) ∧
    parseNatValDecimal natLitUnaryBound "3" = some (some 3) ∧
    parseNatValDecimal natLitUnaryBound "64" = some (some 64) ∧
    parseNatValDecimal natLitUnaryBound "65" = some none ∧
    parseNatValDecimal natLitUnaryBound "18446744073709551616" = some none ∧
    parseNatValDecimal natLitUnaryBound "-1" = none ∧
    parseNatValDecimal natLitUnaryBound "" = none := by
  decide

end Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness
