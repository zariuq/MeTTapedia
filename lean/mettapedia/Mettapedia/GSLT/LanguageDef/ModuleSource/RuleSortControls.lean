module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Batteries.Data.Except

/-!
# Controls: the sorts of rule variables, read off their positions

Elaboration sorts the variables of every rewrite rule by their positions in the final grammar, on its sides and in its
premises (`ModuleSource.inferRuleSorts`, `SchemaSortInference.inferRuleTypeContext`).

* **Positive: an undeclared rule now typed.** `Counting` declares no sort for `n` in
  `Count : (Step (Succ n)) ~> (Done n)`. Elaborated, `n` stands at the parameter of `Succ`, a position of `Nat`
  (`counting_inferred`), and the rule has a typing at `Tick` (`count_typed`). As written, over its own empty context,
  it has none at any scope and sort (`written_count_untyped`): by principality, a typing would agree with the inferred
  context on `n`.
* **Negative: ill-sorted rules refused at elaboration.** In `Flip : (Neg x) ~> (Inj x)`, `x` stands at a position of
  `Int` and at one of `Nat`; the module is refused (`flipped_refused`), and the rule as written has no typing at its
  candidate sort with any context (`written_flip_untyped`, the refusal theorem). A declared sort is checked the same
  way: `n:Int` declared at the parameter of `Succ`, of `Nat`, is refused (`misdeclared_refused`).
* **A variable sorted only through a premise.** In `Settle : if x ~> y then (Start x) ~> (Stop x)`, `y` is no variable
  of either side (`settle_sides`). The premise relates two terms of one sort, which its source `x`, at the parameter of
  `Start`, determines: `y` is at `Nat` (`premiseSorts_inferred`), and the rule and its premise are typed
  (`settle_typed`).
-/


@[expose] public section

set_option autoImplicit false

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module Counting {
  Theory Counter() {
    Types { Nat; Tick; }
    Terms {
      Zero . |- "0" : Nat;
      Succ . n:Nat |- "S" n : Nat;
      Step . n:Nat |- "step" n : Tick;
      Done . n:Nat |- "done" n : Tick;
    }
    Rewrites {
      Count . |- (Step (Succ n)) ~> (Done n);
    }
  }
  theory Counter()
}

Module FlippedSorts {
  Theory Integers() {
    Types { Nat; Int; }
    Terms {
      Inj . n:Nat |- "i" n : Int;
      Neg . i:Int |- "-" i : Int;
    }
    Rewrites {
      Flip . |- (Neg x) ~> (Inj x);
    }
  }
  theory Integers()
}

Module MisdeclaredSorts {
  Theory Naturals() {
    Types { Nat; Int; }
    Terms {
      Zero . |- "0" : Nat;
      Succ . n:Nat |- "S" n : Nat;
    }
    Rewrites {
      Pred . n:Int |- (Succ n) ~> n;
    }
  }
  theory Naturals()
}

Module PremiseSorts {
  Theory Machine() {
    Types { Nat; Run; }
    Terms {
      Zero . |- "0" : Nat;
      Succ . n:Nat |- "S" n : Nat;
      Start . n:Nat |- "start" n : Run;
      Stop . n:Nat |- "stop" n : Run;
    }
    Rewrites {
      Pred . |- (Succ n) ~> n;
      Settle : if x ~> y then (Start x) ~> (Stop x);
    }
  }
  theory Machine()
}

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (SortInferenceError)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling (writtenLanguage)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def natSort : TypeExpr := .base "Nat"
def intSort : TypeExpr := .base "Int"
def tickSort : TypeExpr := .base "Tick"
def runSort : TypeExpr := .base "Run"

/-- The refusal of an elaboration by the sorts of a rule, if it is one. -/
def ruleRefusal : Except Error LanguageDef.Source → Option (String × SortInferenceError)
  | .error (.ruleSort rule reason) => some (rule, reason)
  | _ => none

/-! ## An undeclared rule, now typed -/

/-- `Counting`, elaborated. -/
def counting : LanguageDef.Source := module_language_view% Counting.language.toOption

theorem counting_loaded : Counting.language.toOption = some counting := by decide +kernel

theorem counting_valid : counting.validate = [] := by decide_cbv

theorem counting_choice : CollectionChoiceDeterministic counting :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

/-- **Positive: `n` at the sort of its positions.** -/
theorem counting_inferred : counting.rewrites.map (·.typeContext) = [[("n", natSort)]] := by decide +kernel

/-- `Count`, elaborated. -/
def count : RewriteRule := counting.rewrites.head (by decide +kernel)

/-- **Positive: the elaborated rule is typed**, at `Tick`. -/
theorem count_typed : RuleTyping counting count BinderScope.empty tickSort :=
  ruleTyping_of_check (by decide +kernel)

/-- `Count` as written: no declarations. -/
def writtenCount : RewriteRule := { count with typeContext := [] }

/-- The inference reads the written rule as elaboration does. -/
theorem writtenCount_inferred : inferRuleTypeContext counting [] writtenCount = .ok [("n", natSort)] := by
  decide +kernel

/-- **Negative, before: the rule as written has no typing**, at any scope and sort: over its own context `n` has no
sort, and every typing agrees with the inferred context on `n` (`inferRuleTypeContext_principal`). -/
theorem written_count_untyped (scope : BinderScope) (type : TypeExpr) :
    ¬ RuleTyping counting writtenCount scope type := by
  intro typed
  have agree := inferRuleTypeContext_principal (rule := writtenCount) (signatures := []) (by decide +kernel)
    (by decide +kernel) counting_valid counting_choice writtenCount_inferred (context := [])
    (fun _ _ lookup => lookup) (mem_ruleCandidates ⟨_, _, rfl⟩ typed) typed (fun _ member => nomatch member)
    "n" (by decide +kernel)
  simp [FreeTypeContext.ofList] at agree

/-! ## Ill-sorted rules, refused -/

/-- **Negative: a variable at positions of two sorts.** `x` stands at the parameter of `Neg`, of `Int`, and at that of
`Inj`, of `Nat`. -/
theorem flipped_refused :
    ruleRefusal FlippedSorts.language = some ("Flip", .illSorted "x" intSort natSort) := by
  decide +kernel

/-- `FlippedSorts` as written. -/
def flipped : LanguageDef.Source := module_language_view% (writtenLanguage FlippedSorts.library FlippedSorts.module)

theorem flipped_loaded : writtenLanguage FlippedSorts.library FlippedSorts.module = some flipped := by
  decide +kernel

/-- `Flip` as written. -/
def flip : RewriteRule := flipped.rewrites.head (by decide +kernel)

theorem flip_refused : inferRuleTypeContext flipped [] flip = .error (.illSorted "x" intSort natSort) := by
  decide +kernel

/-- **Negative: the refused rule has no typing at its candidate sort**, at any scope and with any context
(`inferRuleTypeContext_untyped`). -/
theorem written_flip_untyped (context : List (String × TypeExpr)) (scope : BinderScope) :
    ¬ RuleTyping flipped { flip with typeContext := context } scope intSort := fun typed =>
  inferRuleTypeContext_untyped (rule := flip) (signatures := []) (by decide +kernel) (by decide +kernel)
    (by decide_cbv) (collectionChoiceDeterministic_of_check (by decide +kernel)) flip_refused
    (fun _ _ ambiguous => nomatch ambiguous) (context := context)
    (fun _ _ lookup => by simp [flip, flipped, FreeTypeContext.empty] at lookup)
    (by decide +kernel) ⟨typed, fun _ member => nomatch member⟩

/-- **Negative: a declared sort checked against the positions.** `n` is declared `Int` and stands at the parameter of
`Succ`, of `Nat`. -/
theorem misdeclared_refused :
    ruleRefusal MisdeclaredSorts.language = some ("Pred", .illSorted "n" intSort natSort) := by
  decide +kernel

/-! ## A variable sorted only through a premise -/

/-- `PremiseSorts`, elaborated. -/
def premiseSorts : LanguageDef.Source := module_language_view% PremiseSorts.language.toOption

theorem premiseSorts_loaded : PremiseSorts.language.toOption = some premiseSorts := by decide +kernel

/-- `Settle`, elaborated. -/
def settle : RewriteRule := premiseSorts.rewrites[1]'(by decide +kernel)

/-- `y` is no variable of either side of `Settle`. -/
theorem settle_sides : "y" ∉ settle.left.freeFvarNames ++ settle.right.freeFvarNames := by decide +kernel

/-- **Positive: the premise sorts `y`**, at the sort of its source `x`. -/
theorem premiseSorts_inferred :
    premiseSorts.rewrites.map (·.typeContext) = [[("n", natSort)], [("x", natSort), ("y", natSort)]] := by
  decide +kernel

/-- **Positive: the rule and its premise are typed**, the rule at `Run`, the premise a step at `Nat`. -/
theorem settle_typed :
    RuleTyping premiseSorts settle BinderScope.empty runSort ∧
      ∀ premise ∈ settle.premises,
        PremiseTyping premiseSorts [] BinderScope.empty (instanceContext settle) [] premise :=
  ⟨ruleTyping_of_check (by decide +kernel), fun premise member =>
    premiseTyping_of_check (type := natSort) (List.all_eq_true.mp (by decide +kernel) premise member)⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.counting_inferred
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.count_typed
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.written_count_untyped
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.flipped_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.written_flip_untyped
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.misdeclared_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.settle_sides
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.premiseSorts_inferred
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls.settle_typed
