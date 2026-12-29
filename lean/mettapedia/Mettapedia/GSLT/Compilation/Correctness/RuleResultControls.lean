module

public import Mettapedia.GSLT.Compilation.Correctness.RuleResultMovement
public import Mettapedia.GSLT.LanguageDef.CollectionRunControls

/-!
# Discriminating cases for direct result movement

Two people can have the same sort, yet exchanging the people changes
the votes. Even with the very same rule, a premise returning a constant
can invalidate a movement that worked for the identity.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResultDependencies.Examples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open OccurrenceDependencies.Controls
open Mettapedia.GSLT.LanguageDef.CollectionRun.Controls.AppliedBag (fill stored emptyBucket)

def twiceSpec : RuleBindingSpec :=
  { spec with occurrences := spec.occurrences.map fun u =>
      if u.site == .right then {u with arguments := exchanged} else u }

def twice : RewriteRule := {rule with bindings := some twiceSpec}

theorem order_matters :
    eligible rule replies = false ∧
    ruleReduct? rule replies .schematic = some (.multiLambda 2 [] second) ∧
    admittedCalls twice twiceSpec = true ∧ eligible twice replies = true ∧
    ruleReduct? twice replies .schematic = some (.multiLambda 2 [] first) := by decide +kernel

theorem computed_collection :
    eligible fill stored = false ∧
    ruleReduct? fill stored .schematic = some (.lambda none emptyBucket) ∧
    applyBindingsMoved? (Inputs.schematic.sites fill) stored 0 fill.right ≠
      some (.lambda none emptyBucket) := by decide +kernel

def outwardSpec : RuleBindingSpec where
  dependencies := [("x",[person])]
  occurrences := [
    ⟨"x", .left, [0], [.bvar 1]⟩,
    ⟨"x", .right, [0], [.bvar 0]⟩]

def outward : RewriteRule where
  name := "ForgetNearest"
  typeContext := [("x",person)]
  premises := []
  left := .multiLambda 2 [] (.fvar "x")
  right := .lambda none (.fvar "x")
  bindings := some outwardSpec

def assigned (i : ℕ) : Bindings := [("x",.bvar i)]

theorem shortening :
    admittedFor outward outwardSpec = true ∧
    keepsCaptures (Inputs.schematic.sites outward) outward.right = false ∧
    eligible outward (assigned 1) = true ∧
    eligible outward (assigned 0) = true ∧
    ruleReduct? outward (assigned 1) .schematic = some (.lambda none (.bvar 0)) ∧
    ruleReduct? outward (assigned 0) .schematic = none := by decide +kernel

def chooseSpec : RuleBindingSpec where
  dependencies := [("f",[person]), ("choice",[person])]
  occurrences := [
    ⟨"f", .left, [0], [.bvar 0]⟩,
    ⟨"choice", .premise 0 0 1, [0], [.bvar 0]⟩,
    ⟨"f", .right, [0], [.apply Pattern.evalHead [.fvar "choice", .bvar 0]]⟩]

def answer : Pattern := .lambda none (.fvar "choice")
def choose : RewriteRule where
  name := "ApplyReply"
  typeContext := [("f",person), ("choice",person)]
  premises := [.congruence (.apply "poll" []) answer]
  left := .lambda none (.fvar "f")
  right := .lambda none (.fvar "f")
  bindings := some chooseSpec

def initial : Bindings := [("f",.bvar 0)]
def final (v : Pattern) : Bindings := ("choice",v) :: initial
def ann : Pattern := .apply "Ann" []

theorem available :
    admittedCalls choose chooseSpec = true ∧
    computedResult choose chooseSpec = true ∧
    captureDepth "choice" 0 choose.left = none ∧
    captureDepth "choice" 0 (Inputs.schematic.sites choose) = some 1 ∧
    Inputs.schematic.matchLeft choose (.lambda none (.bvar 0)) = [initial] := by decide +kernel

theorem returned :
    Inputs.schematic.outputs (Inputs.schematic.start choose) 0 answer
      (.lambda none (.bvar 0)) (some initial) = [[("choice",.bvar 0)]] ∧
    Inputs.schematic.outputs (Inputs.schematic.start choose) 0 answer
      (.lambda none ann) (some initial) = [[("choice",ann)]] := by decide +kernel

theorem argument_matters :
    eligible choose (final (.bvar 0)) = true ∧
    eligible choose (final ann) = false ∧
    ruleReduct? choose (final (.bvar 0)) .schematic = some (.lambda none (.bvar 0)) ∧
    ruleReduct? choose (final ann) .schematic = some (.lambda none ann) ∧
    applyBindingsMoved? (Inputs.schematic.sites choose) (final ann) 0 choose.right =
      some (.lambda none (.bvar 0)) := by decide +kernel

end Mettapedia.GSLT.Compilation.Correctness.ResultDependencies.Examples
