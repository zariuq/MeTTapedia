module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.OSLF.MeTTaIL.Match
import all Mettapedia.OSLF.MeTTaIL.Match
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls
import all Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Std.Data.DHashMap.Internal.Raw
import all Std.Data.HashMap.Basic
/-!
# Controls: collection literals through the reader, the printer and elaboration

Shared collection literals retain kind, order, rests and typed rule contexts through the module reader and printer.
`#module_roundtrip` compares module data, the text's syntax, so a module round-trips whether or not it elaborates.

* **Positive: literals of every kind, with rests.** `CollectionLiterals` writes bags, vectors and sets with an element
  and a rest, vectors and sets of a rest alone, and a set of a rest inside a quantified freshness test. It reads back
  unchanged, elaborates (`read_kinds`, `read_rests`, `guard_read`), and its guarded rule is a step at one sort, `Batch`,
  every variable of which its left side binds (`guard_typed`, `guard_core`).
* **Negative: a sort-changing step refused.** `SortChangingGuard` writes the guard as a step from a vector `xs` to a
  set `ys`. A rewrite relates two terms of one sort, so its right side stands at the sort of its left: `ys` stands at
  a position of `Vec(Item)` and is declared `HashSet(Item)`, and elaboration refuses the rule
  (`sortChanging_refused`). The rule as written has no typing at any sort (`written_guard_untyped`): subject reduction
  excludes it. Nor has it a core: the core reduction refuses it at its sorts, naming `ys`
  (`written_guard_coreless`). Its text still round-trips.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralControls

open Mettapedia.OSLF.MeTTaIL Syntax Match
open ModuleSource.Commands
open scoped ModuleSource.Commands
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling (writtenLanguage)
open Mettapedia.GSLT.LanguageDef.ModuleSource.RuleSortControls (ruleRefusal)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

Module CollectionLiterals {
  Theory Collections() {
    Types { Item; Batch; }
    Terms {
      Batch . items:Vec(Item), seen:HashSet(Item) |- "batch" items seen : Batch;
    }
    Rewrites {
      Bag . x:Item, tail:HashBag(Item) |- {x, ...tail} ~> {x, ...tail};
      Vector . x:Item, tail:Vec(Item) |- [x, ...tail] ~> [x, ...tail];
      Set . x:Item, tail:HashSet(Item) |- #{x, ...tail} ~> #{x, ...tail};
      VectorRest . tail:Vec(Item) |- [...tail] ~> [];
      SetRest . tail:HashSet(Item) |- #{...tail} ~> #{};
      Guard . xs:Vec(Item), tail:HashSet(Item) | forAll(xs, x, x # #{...tail})
        |- (Batch xs tail) ~> (Batch xs tail);
    }
    Equations {
      SetEquality . xs:HashSet(Item), ys:HashSet(Item) |- xs = ys;
    }
  }
  theory Collections()
}

#module_roundtrip CollectionLiterals

Module SortChangingGuard {
  Theory Collections() {
    Types { Item; }
    Rewrites {
      Guard . xs:Vec(Item), ys:HashSet(Item) | forAll(xs, x, x # #{...tail})
        |- xs ~> ys;
    }
  }
  theory Collections()
}

#module_roundtrip SortChangingGuard

Module CollectionWrappers {
  Theory Data() {
    Types { Item; BoxData; BagData; }
    Terms {
      Box . items:Vec(Item) |- "box" items : BoxData ![wrapped];
      Bag . items:HashBag(Item) |- "bag" items : BagData;
      Fold . items:Vec(Item), seed:Item |- "fold" items seed : Item ![fold] ![wrapped];
    }
  }
  theory Data()
}

#module_roundtrip CollectionWrappers

def wrapperLanguage : LanguageDef.Source := CollectionWrappers.language.toOption.get (by decide +kernel)

theorem wrapper_is_authored :
    wrapperLanguage.terms.map (fun row => (row.collectionRepresentation, row.evalPolicy?)) =
      [(.wrapped,none),(.bare,none),(.wrapped,some .fold)] := by decide +kernel

theorem wrapper_typing_separates :
    let free := fun identifier => if identifier == "a" then some (TypeExpr.base "Item") else none
    WellSorted.checkHasType wrapperLanguage free []
        (.apply "Box" [.collection .vec [.fvar "a"] none]) (.base "BoxData") = true ∧
      WellSorted.checkHasType wrapperLanguage free []
        (.collection .vec [.fvar "a"] none) (.base "BoxData") = false ∧
      WellSorted.checkHasType wrapperLanguage free []
        (.collection .hashBag [.fvar "a"] none) (.base "BagData") = true ∧
      WellSorted.checkHasType wrapperLanguage free []
        (.apply "Bag" [.collection .hashBag [.fvar "a"] none]) (.base "BagData") = false := by
  decide +kernel

def itemSort : TypeExpr := .base "Item"
def batchSort : TypeExpr := .base "Batch"
def vectorSort : TypeExpr := .collection .vec itemSort
def setSort : TypeExpr := .collection .hashSet itemSort

/-! ## Literals of every kind -/

/-- `CollectionLiterals`, elaborated. -/
def language : LanguageDef.Source := module_language_view% CollectionLiterals.language.toOption

theorem language_loaded : CollectionLiterals.language.toOption = some language := by decide +kernel

theorem read_kinds : (language.rewrites.take 3).map (·.left) =
    [.collection .hashBag [.fvar "x"] (some "tail"),
     .collection .vec [.fvar "x"] (some "tail"),
     .collection .hashSet [.fvar "x"] (some "tail")] := by decide +kernel

theorem read_rests : ((language.rewrites.drop 3).take 2).map (·.left) =
    [.collection .vec [] (some "tail"), .collection .hashSet [] (some "tail")] := by
  decide +kernel

/-- `Guard`, elaborated. -/
def guard : RewriteRule := language.rewrites[5]'(by decide +kernel)

/-- **A set of a rest inside a quantified freshness test**, read as written. -/
theorem guard_read :
    guard.premises = [.forAll "xs" "x" (.freshness ⟨"x", .collection .hashSet [] (some "tail")⟩)] ∧
      guard.typeContext = [("xs", vectorSort), ("tail", setSort)] := by
  decide +kernel

/-- **Positive: the guarded rule is a step at one sort**, `Batch`, its premise typed over its variables. -/
theorem guard_typed :
    RuleTyping language guard BinderScope.empty batchSort ∧
      ∀ premise ∈ guard.premises,
        PremiseTyping language [] BinderScope.empty (instanceContext guard) [] premise :=
  ⟨ruleTyping_of_check (by decide +kernel), fun premise member =>
    premiseTyping_of_check (type := batchSort) (List.all_eq_true.mp (by decide +kernel) premise member)⟩

/-- **Positive: the left side of the guarded rule binds its variables**, those of its premise among them: the rule
has a core. -/
theorem guard_core :
    (CoreReduction.reduceRewrite (CoreReduction.canonicalGrammar language) guard).toOption.isSome = true := by
  decide_cbv

theorem vector_order_matters :
    matchPattern (.collection .vec [.apply "A" [], .apply "B" []] none)
      (.collection .vec [.apply "B" [], .apply "A" []] none) = [] := by decide +kernel

theorem set_is_not_bag :
    matchPattern (.collection .hashSet [.fvar "x"] (some "tail"))
      (.collection .hashBag [.apply "A" []] none) = [] := by decide +kernel

theorem printed_freshness_retains_set :
    Printer.premise (.freshness ⟨"x", .collection .hashSet [] (some "tail")⟩) =
      "x # #{...tail}" := by
  simp only [Printer.premise, Printer.premiseIn, Printer.patternIn, Printer.renderPattern]
  rfl

/-! ## A sort-changing step, refused -/

/-- **Negative: a step from a vector to a set.** The right side `ys` stands at the sort of the left, `Vec(Item)`, and
is declared `HashSet(Item)`. -/
theorem sortChanging_refused :
    ruleRefusal SortChangingGuard.language = some ("Guard", .illSorted "ys" setSort vectorSort) := by
  decide +kernel

/-- `SortChangingGuard` as written. -/
def sortChanging : LanguageDef.Source :=
  module_language_view% (writtenLanguage SortChangingGuard.library SortChangingGuard.module)

theorem sortChanging_loaded :
    writtenLanguage SortChangingGuard.library SortChangingGuard.module = some sortChanging := by
  decide +kernel

/-- Its `Guard`, as written. -/
def sortChangingGuard : RewriteRule := sortChanging.rewrites.head (by decide +kernel)

/-- **Negative: the sort-changing step has no typing**, at any scope and sort: a typing types the left side `xs`, a
vector, and the right side `ys`, a set, at its one sort. -/
theorem written_guard_untyped (scope : BinderScope) (type : TypeExpr) :
    ¬ RuleTyping sortChanging sortChangingGuard scope type := by
  intro typed
  have left : ScopedHasType sortChanging (captureContext scope (instanceContext sortChangingGuard)) []
      (.fvar "xs") type := typed.left
  have right : ScopedHasType sortChanging
      (ruleUseContext sortChangingGuard.left scope (instanceContext sortChangingGuard)) [] (.fvar "ys") type :=
    typed.right
  have xs : FreeTypeContext.ofList (instanceContext sortChangingGuard) "xs" = some vectorSort := by decide +kernel
  have ys : FreeTypeContext.ofList (instanceContext sortChangingGuard) "ys" = some setSort := by decide +kernel
  cases left with
  | fvar atLeft =>
    cases right with
    | fvar atRight =>
      simp only [captureContext, ruleUseContext, xs, ys, vectorSort, setSort] at atLeft atRight
      split at atLeft <;> split at atRight <;> first | contradiction | (cases atLeft; cases atRight)

/-- **Negative: the sort-changing step has no core**: the core reduction checks the rule's sorts first, and `ys`
stands at a vector and is declared a set. -/
theorem written_guard_coreless :
    CoreReduction.reduceRewrite (CoreReduction.canonicalGrammar sortChanging) sortChangingGuard =
      .error (.unsorted "Guard" (.illSorted "ys" setSort vectorSort)) := by
  decide_cbv

#print axioms read_kinds
#print axioms read_rests
#print axioms guard_read
#print axioms guard_typed
#print axioms guard_core
#print axioms vector_order_matters
#print axioms set_is_not_bag
#print axioms printed_freshness_retains_set
#print axioms sortChanging_refused
#print axioms written_guard_untyped
#print axioms written_guard_coreless
#print axioms wrapper_is_authored
#print axioms wrapper_typing_separates

end Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralControls
