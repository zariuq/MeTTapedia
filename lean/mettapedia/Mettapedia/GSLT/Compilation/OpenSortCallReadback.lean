module

public import Mettapedia.GSLT.Compilation.CertifiedCallChecking
public import Mettapedia.GSLT.Compilation.Uniform.RowReadback

/-! # An executable open-sort checker on the compiler's ground calls

The readback understands each type constructor and binder entry emitted by
the uniform typing clauses. The dispatch rechecks the entire encoded
request before deciding; malformed requests can fall back to the clauses.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.OpenSortCallReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open LanguageDef.WellSorted
open Mettapedia.OSLF.MeTTaIL.PatternCode (collectionCode)
open Mettapedia.GSLT.Compilation.Uniform
open TypingClauses CertifiedCallChecking

def readType : Expr → Option TypeExpr
  | .app (.sym 1) (.sym n) => some (.base (RowReadback.label n))
  | .app (.sym 2) (.app (.sym 3) (.app a (.app b (.sym 0)))) => do
    return .arrow (← readType a) (← readType b)
  | .app (.sym 2) (.app (.sym 4) (.app a (.sym 0))) => do
    return .multiBinder (← readType a)
  | .app (.sym 2) (.app (.sym kind) (.app a (.sym 0))) => do
    return .collection (← RowReadback.collection kind) (← readType a)
  | _ => none

theorem readType_row (T : TypeExpr) : readType (typeRow T) = some T := by
  induction T with
  | base name =>
    change readType (.app (.sym 1) (.sym (RootRewritesOnTheStep.labelCode name))) = some (.base name)
    simp [readType]
  | arrow a b ha hb =>
    change readType (.app (.sym 2) (.app (.sym 3) (.app (typeRow a) (.app (typeRow b) (.sym 0))))) = _
    simp [readType,ha,hb]
  | multiBinder a ha =>
    change readType (.app (.sym 2) (.app (.sym 4) (.app (typeRow a) (.sym 0)))) = _
    simp [readType,ha]
  | collection kind a ha =>
    change readType (.app (.sym 2) (.app (.sym (collectionCode kind)) (.app (typeRow a) (.sym 0)))) = _
    cases kind <;> simp [readType, collectionCode, RowReadback.collection,ha]

def readBound : Expr → Option (List TypeExpr)
  | .sym 0 => some []
  | .app first rest => do return (← readType first) :: (← readBound rest)
  | _ => none

theorem readBound_row (bound : List TypeExpr) : readBound (contextRow bound) = some bound := by
  induction bound with
  | nil => rfl
  | cons b rest ih =>
    change readBound (.app (typeRow b) (contextRow rest)) = _
    simp [readBound,readType_row,ih]

def readCall : Expr → Option SortCall
  | .app ctx (.app p t) => do
    return ⟨← readBound ctx, ← RowReadback.readPattern p, ← readType t⟩
  | _ => none

theorem readCall_input (c : SortCall) : readCall c.input = some c := by
  cases c
  simp [readCall, SortCall.input, readBound_row, readType_row, RowReadback.readPattern_encode]

/-- Each object query on the actual ground encoding receives a decision.
The decision incorporates the inferred types of loose indices and free names. -/
theorem handles_object (L : LanguageDef.Source) (c : SortCall) (object : isObjectPattern c.term = true)
    (canonical : c.term.hasCanonicalBinderMetadata = true) :
    openChecker L readCall typedRelation c.input (.sym 0) = some (OpenSortChecking.accepts L c.bound c.term c.expected) := by
  simp [openChecker, readCall_input, object, canonical]

/-- The decoded fast path preserves all answers, including those of
other recursive relations which issue type queries. -/
theorem program_answers {L R program} (compiled : TypedProgram L R program) (r x y) :
    (∃ depth, withChecksAt R program (openChecker L readCall) depth r x y) ↔
      DemandTransformation.Derives R program r x y :=
  openCheck_all_answers compiled readCall r x y

end Mettapedia.GSLT.Compilation.OpenSortCallReadback
