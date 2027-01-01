module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import all Batteries.Data.Except
@[expose] public section

/-!
# Controls: the sorts of equation variables, read off their positions

Elaboration sorts the variables of every equation by their positions in the final grammar
(`ModuleSource.inferEquationSorts`, `SchemaSortInference.inferEquationTypeContext`).

* **Positive.** `PositionSorts` declares no sort for any variable; `i` stands at the parameter of `Neg`, a position
  of `Int`, and `n` at the parameter of `Succ`, a position of `Nat` (`positionSorts_inferred`).
* **Negative: ill-sorted.** In `(Neg x) == (Inj x)`, `x` stands at a position of `Int` and at one of `Nat`; the module
  is refused (`mixedSorts_refused`). A declared sort is checked the same way: `x:Nat` declared at a position of
  `Int` is refused (`declaredSorts_refused`).
* **Negative: undetermined.** In `x == x` no position determines the sort of `x`; the module is refused
  (`freeVariable_refused`).
* **Collections.** In `Soups`, the bag constructor `Par` is bare. `(Par {P, (Nil)}) == P` sorts `P` by `Par`'s
  parameter `HashBag(Proc)`, and the bare literal `{P, Q} == {Q, P}` by the bare constructor of its kind, whose
  parameter gives the element sort `Proc` (`soups_inferred`). As a collection type, that literal is typed Curry-style
  at every element sort: with `P, Q : HashBag(Proc)` it is typed at `HashBag(HashBag(Proc))`, at another context than
  the inferred one (`soupSwap_curry`), and that sort is no candidate (`soupSwap_candidates`). Two bare constructors of
  one kind at different categories give two readings of a bare literal, which inference refuses
  (`twoSoups_ambiguous`).
-/

set_option autoImplicit false

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

Module PositionSorts {
  Theory Integers() {
    Types { Nat; Int; }
    Terms {
      Zero . |- "0" : Nat;
      Succ . n:Nat |- "S" n : Nat;
      Inj . n:Nat |- "i" n : Int;
      Neg . i:Int |- "-" i : Int;
    }
    Equations {
      (Neg (Neg i)) == i;
      (Inj (Succ n)) == (Neg (Neg (Inj (Succ n))));
    }
  }
  theory Integers()
}

Module MixedSorts {
  Theory Integers() {
    Types { Nat; Int; }
    Terms {
      Inj . n:Nat |- "i" n : Int;
      Neg . i:Int |- "-" i : Int;
    }
    Equations {
      (Neg x) == (Inj x);
    }
  }
  theory Integers()
}

Module DeclaredSorts {
  Theory Integers() {
    Types { Nat; Int; }
    Terms {
      Inj . n:Nat |- "i" n : Int;
      Neg . i:Int |- "-" i : Int;
    }
    Equations {
      "Twice" . x:Nat |- "Neg"("Neg"(x)) = x;
    }
  }
  theory Integers()
}

Module FreeVariable {
  Theory Anything() {
    Types { Thing; }
    Terms {
      Unit . |- "u" : Thing;
    }
    Equations {
      x == x;
    }
  }
  theory Anything()
}

Module Soups {
  Theory Soup() {
    Types { Proc; }
    Terms {
      Nil . |- "0" : Proc;
      Par . ps:HashBag(Proc) |- "{" ps.*sep("|") "}" : Proc;
    }
    Equations {
      (Par {P, (Nil)}) == P;
      {P, Q} == {Q, P};
    }
  }
  theory Soup()
}

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)
open Mettapedia.GSLT.LanguageDef.EquationSortInference
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def natSort : TypeExpr := .base "Nat"
def intSort : TypeExpr := .base "Int"
def procSort : TypeExpr := .base "Proc"

/-! ## Variables sorted by their positions -/

/-- `PositionSorts`, elaborated. -/
def positionSorts : LanguageDef.Source := module_language_view% PositionSorts.language.toOption

theorem positionSorts_loaded : PositionSorts.language.toOption = some positionSorts := by decide +kernel

/-- **Positive: each variable at the sort of its positions.** -/
theorem positionSorts_inferred :
    positionSorts.equations.map (·.typeContext) = [[("i", intSort)], [("n", natSort)]] := by decide +kernel

/-! ## Variables at no unique sort -/

/-- The refusal of an elaboration by the sorts of an equation, if it is one. -/
def sortRefusal : Except Error LanguageDef.Source → Option SortInferenceError
  | .error (.equationSort _ reason) => some reason
  | _ => none

/-- **Negative: a variable at positions of two sorts.** `x` stands at the parameter of `Neg`, of `Int`, and at that of
`Inj`, of `Nat`. -/
theorem mixedSorts_refused : sortRefusal MixedSorts.language = some (.illSorted "x" intSort natSort) := by
  decide +kernel

/-- **Negative: a declared sort checked against the positions.** `x` is declared `Nat` and stands at the parameter of
`Neg`, of `Int`. -/
theorem declaredSorts_refused : sortRefusal DeclaredSorts.language = some (.illSorted "x" natSort intSort) := by
  decide +kernel

/-- **Negative: a variable at no position that determines its sort.** -/
theorem freeVariable_refused : sortRefusal FreeVariable.language = some (.undetermined "x") := by decide +kernel

/-! ## Collections -/

/-- `Soups`, elaborated. -/
def soups : LanguageDef.Source := module_language_view% Soups.language.toOption

theorem soups_loaded : Soups.language.toOption = some soups := by decide +kernel

/-- **Positive: collection positions sort by the authored constructor.** `P` in `(Par {P, (Nil)})` by `Par`'s
parameter, `P` and `Q` in the bare `{P, Q}` by the bare constructor of its kind. -/
theorem soups_inferred :
    soups.equations.map (·.typeContext) = [[("P", procSort)], [("P", procSort), ("Q", procSort)]] := by
  decide +kernel

/-- The bare commutation `{P, Q} == {Q, P}` of `Soups`, as written: no declarations. -/
def soupSwap : Equation := { soups.equations[1]'(by decide +kernel) with typeContext := [] }

/-- **The bare literal is read at the authored constructor**: its candidates are the category of `Par`, as written,
and with the inferred sorts also the collection type of `Proc`. -/
theorem soupSwap_candidates :
    candidates soups soupSwap = [procSort] ∧
      candidates soups { soupSwap with typeContext := [("P", procSort), ("Q", procSort)] } =
        [procSort, .collection .hashBag procSort] := by
  decide +kernel

/-- **Negative, Curry-style: as a collection type, the literal is typed at every element sort.** With `P, Q` at
`HashBag(Proc)` the equation is typed at `HashBag(HashBag(Proc))`, as it is at `Proc` with the inferred sorts; the
two contexts differ, so no context is principal over every sort of a bare literal. -/
theorem soupSwap_curry :
    EquationTyping soups { soupSwap with typeContext := [("P", procSort), ("Q", procSort)] } BinderScope.empty
        procSort ∧
      EquationTyping soups
        { soupSwap with typeContext := [("P", .collection .hashBag procSort), ("Q", .collection .hashBag procSort)] }
        BinderScope.empty (.collection .hashBag (.collection .hashBag procSort)) ∧
      .collection .hashBag (.collection .hashBag procSort) ∉
        candidates soups { soupSwap with typeContext := [("P", procSort), ("Q", procSort)] } :=
  ⟨equationTyping_of_check (by decide +kernel), equationTyping_of_check (by decide +kernel), by decide +kernel⟩

/-- Two bags, of processes and of names, both bare. -/
def twoSoups : LanguageDef.Source :=
  { LanguageDef.Source.empty "twoSoups" with
    «types» := ["Proc", "Name"],
    «terms» := [
      { label := "Par", category := "Proc", params := [.simple "ps" (.collection .hashBag procSort)],
        syntaxPattern := [] },
      { label := "Names", category := "Name", params := [.simple "ns" (.collection .hashBag (.base "Name"))],
        syntaxPattern := [] }],
    «equations» := [soupSwap] }

/-- **Negative: two readings.** The bare `{P, Q} == {Q, P}` reads at the category of either bare bag, with different
sorts; inference refuses it. -/
theorem twoSoups_ambiguous :
    Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferEquationTypeContext twoSoups [] soupSwap =
      .error (.ambiguous [("P", procSort), ("Q", procSort)] [("P", .base "Name"), ("Q", .base "Name")]) := by
  decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.positionSorts_inferred
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.mixedSorts_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.declaredSorts_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.freeVariable_refused
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.soups_inferred
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.soupSwap_candidates
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.soupSwap_curry
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.EquationSortControls.twoSoups_ambiguous

end
