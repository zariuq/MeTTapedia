module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalGeneration
public import Mettapedia.Languages.Lean.Spec.NatShapeLogRel

/-!
# Inversion hypotheses and natural-family conversion inversion

This module records machine-checked separating counterexamples showing why
`TypeGeneration.Inversion` does not follow from `TypeGeneration.Regular` alone
(nor from `Entered .scoped` even on `NaturalEquations.theory`), and hosts the
inversion development for `NaturalEquations.theory` under `Entered .introduced`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.NaturalInversion

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open Revision (Theory)
open TypeGeneration (Path Shape Generated Exposed Regular Inversion)
open ReadbackTerms (Entered)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

/-! ## 1. Machine-checked counterexamples for `TypeGeneration.Inversion` -/

/-- A safe equation equating `Sort u` with `Sort (u + 1)` at type `Sort (u + 1)`. -/
def badSortEq : Equation where
  uvars := 1
  lhs := .sort (.param 0)
  rhs := .sort (.succ (.param 0))
  type := .sort (.succ (.param 0))
  isUnsafe := false

/-- An empty-environment `.v436` theory whose sole computation rule is `badSortEq`. -/
def badSortTheory : Theory :=
  Theory.legacy .semEqZero .empty (· = badSortEq)

private theorem badSortTheory_visible_lookup (c : Name) :
    badSortTheory.visible.lookup c = none := by
  rfl

private theorem badSortTheory_equations_iff (df : Equation) :
    badSortTheory.equations df ↔ df = badSortEq := by
  change (Theory.legacy .semEqZero .empty (· = badSortEq)).equations df ↔ df = badSortEq
  rw [Theory.legacy_equations]

private theorem badSortEq_closed : EnvClosed badSortTheory.visible badSortTheory.equations where
  type_closed := fun h => by rw [badSortTheory_visible_lookup] at h; cases h
  value_closed := fun h => by rw [badSortTheory_visible_lookup] at h; cases h
  eqn_closed := fun h => by
    obtain rfl := (badSortTheory_equations_iff _).mp h
    exact ⟨trivial, trivial, trivial⟩

private theorem badSortTheory_quiet : ProjectionFree.Inactive badSortTheory := by
  intro _ _ _ _ _ _ _ _ _ _ _ h
  rw [badSortTheory_visible_lookup] at h
  cases h

private theorem badSortTheory_products : RevisionProducts.Signature badSortTheory .safe where
  definition := by
    intro _ _ _ h
    rw [badSortTheory_visible_lookup] at h
    cases h
  equation := by
    intro _ h _ _ ls _ hlen
    obtain rfl := (badSortTheory_equations_iff _).mp h
    cases ls with
    | nil => cases hlen
    | cons l rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        constructor <;> intro _ _ eq <;> cases eq

private theorem badSortTheory_types : TypeFormation.Signature badSortTheory .safe where
  products := badSortTheory_products
  constant := by
    intro _ _ h
    rw [badSortTheory_visible_lookup] at h
    cases h
  rule := by
    intro _ h _ U ls hwf hlen
    obtain rfl := (badSortTheory_equations_iff _).mp h
    cases ls with
    | nil => cases hlen
    | cons l rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        have hl : l.WF U := hwf l (List.Mem.head _)
        exact ⟨.succ (.succ l), Revision.Derives.sortDF hl hl rfl⟩

private theorem badSortTheory_extra {U : Nat} {Γ : List LocalDecl} {l : VLevel} (hl : l.WF U) :
    Revision.Derives badSortTheory U .safe Γ (.sort l) (.sort (.succ l)) (.sort (.succ l)) := by
  have h := Revision.Derives.extra (t := badSortTheory) (U := U) (safety := .safe) (Γ := Γ)
    (df := badSortEq) (ls := [l])
    ((badSortTheory_equations_iff badSortEq).mpr rfl)
    (by decide)
    (show (Expr.sort (.param 0)).LevelWF 1 by exact Nat.zero_lt_one)
    (show (Expr.sort (.succ (.param 0))).LevelWF 1 by exact Nat.zero_lt_one)
    (show (Expr.sort (.succ (.param 0))).LevelWF 1 by exact Nat.zero_lt_one)
    (by intro u hu; cases hu with | head => exact hl | tail _ hm => cases hm)
    rfl
  simpa [badSortEq, Expr.instL, VLevel.inst] using h

private theorem badSortTheory_exposed : Exposed badSortTheory .safe where
  definition := by
    intro _ _ _ h
    rw [badSortTheory_visible_lookup] at h
    cases h
  rule := by
    intro _ h _ U ls hwf hlen
    obtain rfl := (badSortTheory_equations_iff _).mp h
    cases ls with
    | nil => cases hlen
    | cons l rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        have hl : l.WF U := hwf l (List.Mem.head _)
        refine ⟨?_, ?_⟩
        · simpa [badSortEq, Expr.instL, VLevel.inst] using
            (Shape.sort (t := badSortTheory) (U := U) (s := .safe) (Γ := []) hl).generated
        · have step : Revision.Derives badSortTheory U .safe [] (.sort (.succ (.succ l)))
              (.sort (.succ l)) (.sort (.succ (.succ l))) :=
            (badSortTheory_extra (U := U) (Γ := []) (l := .succ l) hl).symm
          simpa [badSortEq, Expr.instL, VLevel.inst] using
            (Shape.sort (t := badSortTheory) (U := U) (s := .safe) (Γ := [])
              (show (VLevel.succ l).WF U from hl)).generated.cast step

/-- `badSortTheory` satisfies all four obligations of `TypeGeneration.Regular` under `.safe`. -/
theorem badSortTheory_regular : Regular badSortTheory .safe :=
  ⟨badSortEq_closed, badSortTheory_quiet, badSortTheory_types, badSortTheory_exposed⟩

/-- `Regular t .safe` does not imply `TypeGeneration.Inversion t 0 .safe P`:
even with an empty environment and empty context `[]`, `badSortTheory` equates
`Sort 0` with `Sort 1`. -/
theorem badSortTheory_not_inversion (P : Name → Prop) :
    ¬ Inversion badSortTheory 0 .safe P := by
  intro inv
  have p : Path badSortTheory 0 .safe [] (.sort .zero) (.sort (.succ .zero)) :=
    Path.one (badSortTheory_extra (U := 0) (Γ := []) (l := .zero) trivial)
  have heq : VLevel.zero ≈ VLevel.succ .zero := inv.sorts Entered.initial p
  have hval := congrFun heq []
  simp [VLevel.eval] at hval

/-- A well-scoped local context with ill-typed `let` bindings. -/
def badScopedCtx : List LocalDecl :=
  [.ldecl (.sort .zero) (.sort (.succ .zero)), .ldecl (.sort .zero) (.sort .zero)]

/-- `badScopedCtx` is admissible under `Entered .scoped` for `NaturalEquations.theory`. -/
theorem badScopedCtx_entered :
    Entered .scoped 0 NaturalNames.active NaturalEquations.theory .safe badScopedCtx := by
  refine Entered.external rfl ?_ ?_
  · intro d hd
    cases hd with
    | head => exact ⟨trivial, trivial⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨trivial, trivial⟩
      | tail _ h3 => cases h3
  · exact ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩

/-- Under `Entered .scoped`, even `NaturalEquations.theory` derives a conversion path
between `Sort 0` and `Sort 1` via `bvarZeta` and `proofIrrel`. -/
theorem badScopedCtx_sort_path :
    Path NaturalEquations.theory 0 .safe badScopedCtx (.sort .zero) (.sort (.succ .zero)) := by
  have h0 : Revision.Derives NaturalEquations.theory 0 .safe badScopedCtx
      (.bvar 0) (.sort (.succ .zero)) (.sort .zero) := by
    simpa [badScopedCtx, Expr.lift, Expr.liftN] using
      (Revision.Derives.bvarZeta (t := NaturalEquations.theory) (U := 0) (safety := .safe)
        (Γ := badScopedCtx) LocalValLookup.zero)
  have h1 : Revision.Derives NaturalEquations.theory 0 .safe badScopedCtx
      (.bvar 1) (.sort .zero) (.sort .zero) := by
    simpa [badScopedCtx, Expr.lift, Expr.liftN] using
      (Revision.Derives.bvarZeta (t := NaturalEquations.theory) (U := 0) (safety := .safe)
        (Γ := badScopedCtx) (LocalValLookup.succ LocalValLookup.zero))
  have hs0 : Revision.Derives NaturalEquations.theory 0 .safe badScopedCtx
      (.sort .zero) (.sort .zero) (.sort .zero) :=
    h1.symm.trans h1
  have hs1 : Revision.Derives NaturalEquations.theory 0 .safe badScopedCtx
      (.sort (.succ .zero)) (.sort (.succ .zero)) (.sort .zero) :=
    h0.symm.trans h0
  exact Path.one (Revision.Derives.proofIrrel hs0 hs0 hs1)

/-- Therefore sort inversion fails if `Entered .introduced` is relaxed to `Entered .scoped`,
even for `NaturalEquations.theory`. -/
theorem scoped_sort_inversion_false :
    ¬ (∀ ⦃Γ l m⦄, Entered .scoped 0 NaturalNames.active NaturalEquations.theory .safe Γ →
        Path NaturalEquations.theory 0 .safe Γ (.sort l) (.sort m) → l ≈ m) := by
  intro h
  have heq : VLevel.zero ≈ VLevel.succ .zero := h badScopedCtx_entered badScopedCtx_sort_path
  have hval := congrFun heq []
  simp [VLevel.eval] at hval

/-! ## 2. Unconditional conversion inversion for `NaturalEquations.theory` -/

/-- Every context introduced by the `NaturalNames` rules is a well-formed `NatShapeLattice.NatCtx`. -/
theorem entered_introduced_to_natCtx {U : Nat} {Γ : List LocalDecl}
    (h : Entered .introduced U NaturalNames.active NaturalEquations.theory .safe Γ) :
    NatShapeLattice.NatCtx U Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at h
  induction h with
  | initial => exact .nil
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact .cdecl ih ty
  | inhabited prev typed ih =>
    have hctx := TypeFormation.entered NaturalNames.regular.closed NaturalNames.regular.types (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity NaturalNames.regular.closed NaturalNames.regular.types typed hctx
    exact .cdecl ih hty
  | domain prev fn ih =>
    have hctx := TypeFormation.entered NaturalNames.regular.closed NaturalNames.regular.types (eq ▸ prev)
    obtain ⟨_, hty⟩ := (TypeFormation.product NaturalNames.regular.closed NaturalNames.regular.types hctx
      (TypeFormation.validity NaturalNames.regular.closed NaturalNames.regular.types fn hctx)).1
    exact .cdecl ih hty
  | defined prev typed ih =>
    have hctx := TypeFormation.entered NaturalNames.regular.closed NaturalNames.regular.types (eq ▸ prev)
    obtain ⟨_, hty⟩ := TypeFormation.validity NaturalNames.regular.closed NaturalNames.regular.types typed hctx
    exact .ldecl ih hty typed

private theorem typeGenPath_to_natPath {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    (p : Path NaturalEquations.theory U .safe Γ A B) :
    NatWeakHead.TypePath NatWeakHead.natTheory U .safe Γ A B := by
  induction p with
  | same => exact .same
  | next _ h ih => exact .next ih h

private theorem natPath_to_typeGenPath {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    (p : NatWeakHead.TypePath NatWeakHead.natTheory U .safe Γ A B) :
    Path NaturalEquations.theory U .safe Γ A B := by
  induction p with
  | same => exact .same
  | next _ h ih => exact .next ih h

/-- Unconditional conversion inversion (`sorts` and `products`) for `NaturalEquations.theory`
at every universe depth `U` under `Entered .introduced`. -/
theorem naturalInversion (U : Nat) :
    Inversion NaturalEquations.theory U .safe NaturalNames.active where
  sorts _ _ _ hctx p :=
    NatShapeLogRel.nat_sort_inv (entered_introduced_to_natCtx hctx) (typeGenPath_to_natPath p)
  products _ _ _ _ _ hctx p :=
    natPath_to_typeGenPath
      (NatShapeLogRel.nat_forallE_inv (entered_introduced_to_natCtx hctx) (typeGenPath_to_natPath p)).2

/-- Sorts and products remain disjoint under `NaturalEquations.theory` in every introduced context. -/
theorem natural_sort_forallE_false {U : Nat} {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : Entered .introduced U NaturalNames.active NaturalEquations.theory .safe Γ) :
    ¬ Path NaturalEquations.theory U .safe Γ (.sort l) (.forallE A B) := fun p =>
  NatShapeLogRel.nat_sort_forallE_false (entered_introduced_to_natCtx hctx) (typeGenPath_to_natPath p)

section UnconditionalAdequacy

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open ReadbackScope (Reads)
open OpenContributions (Extension)
open GuardedPremises (Facts)
open Articles (Judged)
open FieldIndices (Scope)
open ThreeFamilies (Base Host)
open Files (Issued)
open UnseenValues (convert)

noncomputable section

/-- Unconditional bidirectional comparison adequacy for `NaturalNames` (discharging the
`TypeGeneration.Inversion` hypothesis of `NaturalNames.comparison`). -/
theorem naturalNames_comparison {U : Nat} {Ω : List (Ty H Empty)}
    {hs : Facts Judged Base Ω} {env : Scope Base Ω} {Γ : List LocalDecl} {x y T : Expr}
    (path : Extension (NaturalNames.vocabulary U) env hs Γ)
    (ctx : Entered .introduced U NaturalNames.active NaturalEquations.theory .safe Γ)
    (F : Host) :
    (∃ a b w, Reads U NaturalNames.active env a x ∧ Reads U NaturalNames.active env b y ∧
      Reads U NaturalNames.active env w T ∧
      ContextualAnswer.Selected F (Issued NaturalEquations.library) ⟨Ω, hs, convert a b w⟩) ↔
      Revision.Derives NaturalEquations.theory U .safe Γ x y T :=
  NaturalNames.comparison path ctx (naturalInversion U) F

/-- Unconditional rejection of universe-omitted `Nat.rec` in `NaturalNames` (discharging the
`TypeGeneration.Inversion` hypothesis of `NaturalNames.reject_missing_level`). -/
theorem naturalNames_reject_missing_level {U : Nat} {Ω : List (Ty H Empty)}
    {hs : Facts Judged Base Ω} {env : Scope Base Ω} {Γ : List LocalDecl} {y T : Expr}
    (path : Extension (NaturalNames.vocabulary U) env hs Γ)
    (ctx : Entered .introduced U NaturalNames.active NaturalEquations.theory .safe Γ)
    (F : Host) :
    ¬ ∃ a b w, Reads U NaturalNames.active env a (.const NaturalNames.recName []) ∧
      Reads U NaturalNames.active env b y ∧ Reads U NaturalNames.active env w T ∧
      ContextualAnswer.Selected F (Issued NaturalEquations.library) ⟨Ω, hs, convert a b w⟩ :=
  NaturalNames.reject_missing_level path ctx (naturalInversion U) F

end

end UnconditionalAdequacy

end Mettapedia.Logic.TierZero.Adequacy.NaturalInversion
