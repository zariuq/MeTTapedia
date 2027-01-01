module

public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Renaming a constructor whose arguments are empty

A parsed name can still stand for a variable or a nullary constructor.
The original signature and the locally bound names decide which it is.
A constructor transported to a name used by a formal is printed as an
explicit application. A collection member shadows its name in its body.

The one-pass edit below is compared with resolving the whole source
first and then transporting explicit operators. The two results agree
exactly when no unbound occurrence is captured by the new spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.NullaryTransport

open Mettapedia.OSLF.MeTTaIL.Syntax

mutual
  def edit (old new : String) (bare : Bool) (bound : List String) : Pattern → Pattern
    | .bvar i => .bvar i
    | .fvar x =>
      if bare && x == old && !bound.contains x then .apply new [] else .fvar x
    | .apply op args =>
      .apply (if op = old then new else op) (edits old new bare bound args)
    | .lambda hint body => .lambda hint (edit old new bare bound body)
    | .multiLambda n hints body => .multiLambda n hints (edit old new bare bound body)
    | .subst body arg => .subst (edit old new bare bound body) (edit old new bare bound arg)
    | .collection kind xs rest => .collection kind (edits old new bare bound xs) rest

  def edits (old new : String) (bare : Bool) (bound : List String) :
      List Pattern → List Pattern
    | [] => []
    | x :: xs => edit old new bare bound x :: edits old new bare bound xs
end

variable {old new : String} {others : List String} (different : old ≠ new) (fresh : new ∉ others)

include different fresh in
theorem transport (bound : List String) (p : Pattern) :
    (edit old new true bound p).resolveNullary (new :: others) bound =
      edit old new false bound (p.resolveNullary (old :: others) bound) ↔
        p.nullaryClean [new] bound = true := by
  induction p using Pattern.rec (motive_2 := fun ps =>
    Pattern.resolveNullaryList (new :: others) bound (edits old new true bound ps) =
      edits old new false bound (Pattern.resolveNullaryList (old :: others) bound ps) ↔
        Pattern.nullaryCleanList [new] bound ps = true) with
  | bvar => simp [edit,Pattern.resolveNullary,Pattern.nullaryClean]
  | fvar x =>
    by_cases same : x = old
    · subst x
      by_cases named : old ∈ bound <;>
        simp [edit,Pattern.resolveNullary,Pattern.resolveNullaryList,Pattern.nullaryClean,
          edits,different,named]
    by_cases target : x = new
    · subst x
      by_cases named : new ∈ bound <;>
        simp [edit,Pattern.resolveNullary,Pattern.nullaryClean,same,named,fresh]
    by_cases hit : x ∈ others <;> by_cases named : x ∈ bound <;>
      simp [edit,Pattern.resolveNullary,Pattern.nullaryClean,edits,hit,named,same,target]
  | apply _ _ ih | lambda _ _ ih | multiLambda _ _ _ ih | collection _ _ _ ih =>
    simp [edit,Pattern.resolveNullary,Pattern.nullaryClean,ih]
  | subst _ _ left right =>
    simp [edit,Pattern.resolveNullary,Pattern.nullaryClean,left,right]
  | nil => simp [edits,Pattern.resolveNullaryList,Pattern.nullaryCleanList]
  | cons _ _ left right =>
    simp [edits,Pattern.resolveNullaryList,Pattern.nullaryCleanList,left,right]

def premise (old new : String) (bare : Bool) (bound : List String) : Premise → Premise
  | .freshness fc => .freshness { fc with term := edit old new bare bound fc.term }
  | .congruence l r => .congruence (edit old new bare bound l) (edit old new bare bound r)
  | .scopedStep step => .scopedStep { step with
      source := edit old new bare bound step.source
      target := edit old new bare bound step.target }
  | .relationQuery name args => .relationQuery name (edits old new bare bound args)
  | .forAll collection param body =>
    .forAll collection param (premise old new bare (param :: bound) body)

include different fresh in
theorem scoped_iff (bound : List String) (p : Premise) :
    (premise old new true bound p).resolveNullary (new :: others) bound =
      premise old new false bound (p.resolveNullary (old :: others) bound) ↔
        p.nullaryClean [new] bound = true := by
  induction p generalizing bound with
  | relationQuery rel args =>
    have eq := transport different fresh bound (.apply rel args)
    simpa [Pattern.resolveNullary,Pattern.nullaryClean,edit,Premise.resolveNullary,
      premise,Premise.nullaryClean] using eq
  | forAll c i body ih =>
    simp [Premise.resolveNullary,premise,Premise.nullaryClean,ih]
  | freshness fc =>
    cases fc
    simp [Premise.resolveNullary,premise,Premise.nullaryClean,transport different fresh]
  | scopedStep step =>
    cases step
    simp [Premise.resolveNullary,premise,Premise.nullaryClean,transport different fresh]
  | congruence =>
    simp [Premise.resolveNullary,premise,Premise.nullaryClean,transport different fresh]

theorem stale :
    (edit "True" "Sun" false [] (.fvar "True")).resolveNullary ["Sun"] [] ≠
      edit "True" "Sun" false [] ((Pattern.fvar "True").resolveNullary ["True"] []) := by
  decide

theorem captured :
    (edit "True" "Sun" true [] (.fvar "Sun")).resolveNullary ["Sun"] [] ≠
      edit "True" "Sun" false [] ((Pattern.fvar "Sun").resolveNullary ["True"] []) := by
  decide

theorem shadow :
    premise "True" "Sun" true []
      (.forAll "xs" "True" (.relationQuery "use" [.fvar "True", .apply "True" []])) =
      .forAll "xs" "True" (.relationQuery "use" [.fvar "True", .apply "Sun" []]) := by
  rfl

end Mettapedia.GSLT.Compilation.BottomUp.NullaryTransport
