module

public import Mettapedia.GSLT.Compilation.Reachability.Coverage
import all Mathlib.Data.List.Sort

/-!
# Drawing from a jar

The jar is a constructor with a bag field. Drawing one of two red
marbles or the blue one is three moves to two different states.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.Marbles

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic

def colour := TypeExpr.base "Colour"

def draw : RewriteRule where
  name := "Draw"
  typeContext := [("c",colour),("more",.bag colour)]
  premises := []
  left := .apply "Jar" [.collection .hashBag [.fvar "c"] (some "more")]
  right := .apply "Drawn" [.fvar "c"]

def language : LanguageDef.Source where
  name := "Marbles"
  types := ["Colour","State"]
  terms := [
    {label := "Red", category := "Colour", params := [], syntaxPattern := [.terminal "red"]},
    {label := "Blue", category := "Colour", params := [], syntaxPattern := [.terminal "blue"]},
    {label := "Jar", category := "State", params := [.simple "xs" (.bag colour)],
     syntaxPattern := [.terminal "{", .nonTerminal "xs", .separator ",", .terminal "}"],
     collectionRepresentation := .wrapped},
    {label := "Drawn", category := "State", params := [.simple "c" colour],
     syntaxPattern := [.terminal "drawn", .nonTerminal "c"]}]
  equations := []
  rewrites := [draw]

def red : Pattern := .apply "Red" []
def blue : Pattern := .apply "Blue" []
def jar (xs : List Pattern) : Pattern := .apply "Jar" [.collection .hashBag xs none]
def drawn (c : Pattern) := Pattern.apply "Drawn" [c]
def input := jar [red,red,blue]

def forms : CanonicalForms RelationEnv.empty language 3 :=
  BagForms.forms rfl rfl (by decide +kernel) 3

def outgoing := CoherentSearch.read forms (forms.canon input)
def run := CoherentSearch.evaluate forms 3 input

theorem sorted : forms.domain input = true := by decide +kernel

/-- A state in a colour position is rejected, even though the outer
value is again a jar. -/
theorem wrong_sort : forms.domain (jar [drawn blue]) = false := by decide +kernel

theorem three_draws : outgoing.targets.length = 3 := by decide +kernel
theorem two_targets : outgoing.targets.dedup.length = 2 := by decide +kernel
theorem exhausted : status run true = .complete := by decide +kernel

/-- A visit for the jar and a visit for each distinct outcome.
Repeated draws have no effect on the required allowance. -/
theorem visits (n : ℕ) :
    status (CoherentSearch.evaluate forms n input) true = .complete ↔ 3 ≤ n := by
  have size : run.found.length = 3 := by decide +kernel
  rw [complete_iff]
  conv_rhs => rw [← size]
  exact BottomUp.ReferenceSearch.Search.sharp (CoherentSearch.valid forms)
    ((complete_iff _ _).mp exhausted) n

theorem threshold (n : ℕ) :
    (referenceStructure RelationEnv.empty language).sat Env.closed (.atLeast n .forward .any .top) input ↔
      n ≤ 2 := by
  refine (CoherentSearch.atLeast_iff forms sorted exhausted n).trans ?_
  rw [← two_targets]
  exact Iff.rfl

theorem both_colours :
    (referenceStructure RelationEnv.empty language).sat Env.closed (normalForm (drawn red)) input ∧
    (referenceStructure RelationEnv.empty language).sat Env.closed (normalForm (drawn blue)) input := by
  constructor
  · exact (CoherentSearch.form_iff forms sorted exhausted (t := drawn red)
      (by decide +kernel)).mp (by decide +kernel)
  · exact (CoherentSearch.form_iff forms sorted exhausted (t := drawn blue)
      (by decide +kernel)).mp (by decide +kernel)

theorem no_draw : (CoherentSearch.read forms (forms.canon (jar []))).targets = [] ∧
    (CoherentSearch.read forms (forms.canon (jar []))).complete = true := by decide +kernel

end Mettapedia.GSLT.Compilation.Reachability.Marbles
