module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleFieldChecks

/-!
# An equivalence with a genuinely dependent natural parameter

For a natural input n let P(n) say that every predicate on natural
numbers implies itself at n. The second proposition is P(n) → P(n).
Both are inhabited, and the backwards map of the equivalence returns
the identity proof at n. Its type changes with the argument.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open TypeGeneration (Proposition)
open EquivalenceRecord (built implies)
open NatLitArith (natE)
open EquivalenceRecord (identity fixedMap)
open Lean4Lean (VLevel)

namespace NaturalEntailment

abbrev predicate := Expr.forallE natE (.sort .zero)
abbrev test (n : Expr) := Expr.app (.bvar 0) n.lift
abbrev assertion (n : Expr) := Expr.forallE predicate (implies (test n) (test n))
abbrev witness (n : Expr) := Expr.lam predicate (identity (test n))
abbrev consequence (n : Expr) := implies (assertion n) (assertion n)
abbrev forward (n : Expr) := fixedMap (assertion n) (identity (assertion n))
abbrev backward (n : Expr) := fixedMap (consequence n) (witness n)
abbrev exampleAt (n : Expr) := built (assertion n) (consequence n) (forward n) (backward n)
abbrev function (i : Nat) := Expr.lam natE (.proj iffName i (exampleAt (.bvar 0)))
abbrev answer := Expr.lam natE (backward (.bvar 0))
abbrev result (n : Expr) := (implies (consequence (.bvar 0)) (assertion (.bvar 0))).inst n

theorem dependent : (assertion (.bvar 0)).hasLooseBVar 0 = true := rfl

variable {t : Theory} {U : Nat} {Γ : List LocalDecl} {v w : Expr}
    (numbers : NumericImport.Installed t)
include numbers

theorem natural : Revision.Derives t U .safe Γ natE natE (.sort (.succ .zero)) :=
  .constDF numbers.family (by decide) trivial (by nofun) (by nofun) rfl .nil

theorem assertion_typed (given : Revision.Derives t U .safe Γ v v natE) :
    Proposition t U .safe Γ (assertion v) ∧
      Revision.Derives t U .safe Γ (witness v) (witness v) (assertion v) := by
  let one : VLevel := .succ .zero
  have pred : Revision.Derives t U .safe Γ predicate predicate (.sort (.imax one one)) :=
    .forallEDF (natural numbers) (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl)
  have variableAt : Revision.Derives t U .safe (.cdecl predicate :: Γ) (.bvar 0) (.bvar 0) predicate :=
    .bvar .zeroC
  have applied : Proposition t U .safe (.cdecl predicate :: Γ) (test v) :=
    .appDF variableAt (given.weak numbers.closed _)
  have body := EquivalenceRecord.implication_type numbers.closed applied applied
  refine ⟨?_,.lamDF pred (.lamDF applied (.bvar .zeroC))⟩
  exact .defeqDF (.sortDF (by exact ⟨⟨trivial,trivial⟩,trivial⟩) trivial
    (VLevel.imax_eq_zero.mpr rfl)) (.forallEDF pred body)

theorem maps (given : Revision.Derives t U .safe Γ v v natE) :
    Proposition t U .safe Γ (assertion v) ∧ Proposition t U .safe Γ (consequence v) ∧
    Revision.Derives t U .safe Γ (forward v) (forward v) (implies (assertion v) (consequence v)) ∧
    Revision.Derives t U .safe Γ (backward v) (backward v) (implies (consequence v) (assertion v)) := by
  obtain ⟨p,hp⟩ := assertion_typed numbers given
  have q := EquivalenceRecord.implication_type numbers.closed p p
  have hq : Revision.Derives t U .safe Γ (identity (assertion v)) (identity (assertion v))
      (consequence v) := .lamDF p (.bvar .zeroC)
  exact ⟨p,q,.lamDF p (hq.weak numbers.closed _),.lamDF q (hp.weak numbers.closed _)⟩

theorem compare (current : t.revision = .v438) (installed : IffInstalled t.visible)
    (grant : t.allow Features.projections iffName)
    (given : Revision.Derives t U .safe Γ v w natE) :
    Revision.Derives t U .safe Γ (.app (function 1) v) (.app answer w) (result v) := by
  have variableAt : Revision.Derives t U .safe (.cdecl natE :: Γ) (.bvar 0) (.bvar 0) natE := .bvar .zeroC
  obtain ⟨p,q,l,r⟩ := maps numbers variableAt
  have projection := (EquivalenceRecord.projections current numbers.closed installed grant p q l r).2.2
  exact .appDF (.lamDF (natural numbers) projection) given

end NaturalEntailment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
