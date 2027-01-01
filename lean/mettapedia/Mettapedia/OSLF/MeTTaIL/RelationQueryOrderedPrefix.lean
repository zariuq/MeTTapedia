module

public import Mettapedia.OSLF.MeTTaIL.RelationQueryAdmission


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.RelationQueryAdmission

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Function

/-- A matching bound argument leaves the seed in place. The engine still
merges the tail extension through the empty head extension. -/
theorem matchRelationArgs_bound_cons_eq
    {seed : Bindings} {name : String} {value : Pattern}
    {arguments values : List Pattern}
    (found : seed.lookup name = some value) :
    matchRelationArgs seed (.fvar name :: arguments) (value :: values) =
      (matchRelationArgs seed arguments values).filterMap (mergeBindings []) := by
  simp only [matchRelationArgs, matchRelationArgument, found, ite_true,
    List.flatMap_singleton, show mergeBindings seed [] = some seed by rfl]

/-- Each bound position in a matching prefix applies one empty-head merge.
Keeping that operation records the exact order of each returned extension. -/
theorem matchRelationArgs_bound_prefix_eq
    {seed : Bindings} {names : List String} {values : List Pattern}
    (aligned : List.Forall₂ (fun name value => seed.lookup name = some value) names values)
    (arguments replies : List Pattern) :
    matchRelationArgs seed (names.map Pattern.fvar ++ arguments) (values ++ replies) =
      ((List.filterMap (mergeBindings []))^[names.length])
        (matchRelationArgs seed arguments replies) := by
  induction aligned with
  | nil => rfl
  | cons found tail ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons,
        matchRelationArgs_bound_cons_eq found, ih, Function.iterate_succ_apply']

/-- When empty-head merging fixes the reply extensions, a bound echo prefix
can be discharged without expanding the reply matcher. -/
theorem matchRelationArgs_bound_prefix_eq_of_stable
    {seed : Bindings} {names : List String} {values : List Pattern}
    {arguments replies : List Pattern}
    (aligned : List.Forall₂ (fun name value => seed.lookup name = some value) names values)
    (stable : (matchRelationArgs seed arguments replies).filterMap (mergeBindings []) =
      matchRelationArgs seed arguments replies) :
    matchRelationArgs seed (names.map Pattern.fvar ++ arguments) (values ++ replies) =
      matchRelationArgs seed arguments replies := by
  rw [matchRelationArgs_bound_prefix_eq aligned]
  induction names.length with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', ih, stable]

/-- Read an exact single response to an ordered echo prefix. The supplied row
check accounts for both the builtin and environment tuples. -/
theorem premiseStepWithEnv_relationQuery_bound_reply_eq
    {env : RelationEnv} {lang : LanguageDef.Source} {seed : Bindings} {relation : String}
    {names : List String} {values : List Pattern} {argument reply : Pattern}
    (aligned : List.Forall₂ (fun name value => seed.lookup name = some value) names values)
    (rows :
      let request := values ++ [applyBindings seed argument]
      builtinRelationTuples lang relation request ++ env.tuples relation request =
        [values ++ [reply]])
    (stable : (matchRelationArgs seed [argument] [reply]).filterMap (mergeBindings []) =
      matchRelationArgs seed [argument] [reply]) :
    premiseStepWithEnv env lang seed (.relationQuery relation (names.map Pattern.fvar ++ [argument])) =
      (matchRelationArgs seed [argument] [reply]).filterMap (mergeBindings seed) := by
  change relationQueryStep env lang seed relation _ = _
  simp only [relationQueryStep, List.map_append, List.map_cons, List.map_nil,
    map_applyBindings_boundVariables_eq aligned, rows, List.flatMap_singleton,
    matchRelationArgs_bound_prefix_eq_of_stable aligned stable]

section Controls

private def value (label : String) : Pattern := .apply label []

/-- Two occurrences of a bound prefix variable preserve the single reply extension. -/
example :
    matchRelationArgs [("x", value "x")] [.fvar "x", .fvar "x", .fvar "y"]
      [value "x", value "x", value "y"] = [[("y", value "y")]] := by
  decide +kernel

/-- One echo position changes the ordered readout for a reply with two new bindings. -/
example :
    matchRelationArgs [("x", value "x")] [.fvar "x", .fvar "y", .fvar "z"]
        [value "x", value "y", value "z"] ≠
      matchRelationArgs [("x", value "x")] [.fvar "y", .fvar "z"] [value "y", value "z"] := by
  decide +kernel

/-- A disagreeing bound value blocks the row before its new reply can be merged. -/
example :
    matchRelationArgs [("x", value "x")] [.fvar "x", .fvar "y"]
      [value "other", value "y"] = [] := by
  decide +kernel

end Controls

#print axioms matchRelationArgs_bound_prefix_eq
#print axioms premiseStepWithEnv_relationQuery_bound_reply_eq

end Mettapedia.OSLF.MeTTaIL.RelationQueryAdmission
