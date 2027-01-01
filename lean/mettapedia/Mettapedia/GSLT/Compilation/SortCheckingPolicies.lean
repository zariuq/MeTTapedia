module

public import Mettapedia.GSLT.Compilation.OpenSortChecking
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.LanguageDef.CostRegionTree

/-! # Expected sorts and the context of a type query

A caller supplying the complete free and bound contexts can check the
expected sort directly. The emitted unification relation existentially
extends the bound context and chooses a free context. Compare the two
algorithms at the same quantifiers.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.SortCheckingPolicies

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation (Derives)
open Mettapedia.GSLT.Compilation.Uniform.TypingClauses
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)

theorem compiled_iff_expected_sort {language : LanguageDef.Source} {R} {program}
    (typed : TypedProgram language R program) (bound : List TypeExpr) (p : Pattern) (T : TypeExpr)
    (object : isObjectPattern p = true) :
    Derives R program typedRelation (.app (contextRow bound) (.app (encode p.eraseBinderMetadata) (typeRow T)))
        (.sym 0) ↔
      ∃ (free : FreeTypeContext) (extra : List TypeExpr),
        checkHasType language free (bound ++ extra) p T = true := by
  rw [typed_eraseBinderMetadata_iff typed]
  exact exists_congr fun _ => exists_congr fun _ => (checkHasType_eq_true_iff object).symm

/-- With no free names to infer and every bound index resolved at its site,
the expected-sort checker decides exactly the compiled type query. This
includes lambda bodies using the supplied binder context. -/
theorem direct_iff_compiled {language : LanguageDef.Source} {R} {program}
    (typed : TypedProgram language R program) (free : FreeTypeContext) (bound : List TypeExpr)
    (p : Pattern) (T : TypeExpr) (object : isObjectPattern p = true)
    (scopeSafe : p.isWellScopedAt bound.length = true) (noFree : p.freeFvarNames = []) :
    checkHasType language free bound p T = true ↔
      Derives R program typedRelation (.app (contextRow bound) (.app (encode p.eraseBinderMetadata) (typeRow T)))
        (.sym 0) := by
  rw [compiled_iff_expected_sort typed bound p T object]
  constructor
  · intro checked
    exact ⟨free, [], by simpa using checked⟩
  · rintro ⟨inferred, extra, checked⟩
    have extended := (checkHasType_eq_true_iff object).mp checked
    apply (checkHasType_eq_true_iff object).mpr
    apply (extended.restrictOuterOfScoped scopeSafe).recontextualizeFree
    intro atom _ member _
    simp [noFree] at member

inductive Strategy where
  | unify | checkWhenScoped | checkOpen

/-- A returned Boolean settles the compiled query. An absent answer leaves
the query with the existing inference engine, including its search policy. -/
def directAnswer? (strategy : Strategy) (language : LanguageDef.Source) (free : FreeTypeContext)
    (bound : List TypeExpr) (p : Pattern) (T : TypeExpr) : Option Bool :=
  match strategy with
  | .unify => none
  | .checkOpen => if isObjectPattern p then some (OpenSortChecking.accepts language bound p T) else none
  | .checkWhenScoped =>
    if isObjectPattern p && p.isWellScopedAt bound.length && p.freeFvarNames.isEmpty then
      some (checkHasType language free bound p T)
    else none

theorem directAnswer?_correct {language : LanguageDef.Source} {R} {program} (typed : TypedProgram language R program)
    {strategy free bound p T decision}
    (settled : directAnswer? strategy language free bound p T = some decision) :
    decision = true ↔
      Derives R program typedRelation (.app (contextRow bound) (.app (encode p.eraseBinderMetadata) (typeRow T)))
        (.sym 0) := by
  cases strategy with
  | unify => cases settled
  | checkOpen =>
    by_cases object : isObjectPattern p = true
    · simp only [directAnswer?, ite_eq_left object, Option.some.injEq] at settled
      rw [← settled]
      exact OpenSortChecking.open_iff_compiled typed bound p T object
    · simp [directAnswer?, object] at settled
  | checkWhenScoped =>
    by_cases valid : (isObjectPattern p && p.isWellScopedAt bound.length && p.freeFvarNames.isEmpty) = true
    · simp only [directAnswer?, ite_eq_left valid, Option.some.injEq] at settled
      rcases Bool.and_eq_true_iff.mp valid with ⟨objectScope, names⟩
      obtain ⟨object, boundScope⟩ := Bool.and_eq_true_iff.mp objectScope
      rw [← settled]
      exact direct_iff_compiled typed free bound p T object boundScope (List.isEmpty_iff.mp names)
    · simp [directAnswer?, valid] at settled

/-- A variable outside a supplied telescope can be typed in an extension. -/
example (L : LanguageDef.Source) (T : TypeExpr) :
    checkHasType L FreeTypeContext.empty [] (.bvar 0) T = false ∧
    checkHasType L FreeTypeContext.empty [T] (.bvar 0) T = true := by
  simp [checkHasType]

end Mettapedia.GSLT.Compilation.SortCheckingPolicies
