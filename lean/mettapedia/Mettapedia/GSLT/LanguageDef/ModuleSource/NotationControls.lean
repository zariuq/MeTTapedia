module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentNotation
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentNotation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.PriorityLines
public import Mettapedia.GSLT.LanguageDef.PriorityOrder.Layer
public import Mettapedia.GSLT.LanguageDef.PriorityOrder.Printing

/-!
# Pages which order their operators

Two pages have the same numbers with the same sum and product. One says that products are tighter,
the other that sums are. They have one language, but `1 + 1 * 1` is a sum on one page and a product
on the other. So neither the language of a page nor its core says how the notation is grouped
(`grouping_not_determined`, `grouping_not_determined_by_core`).

The other pages show what happens to lines under replacements and joins, and which lines are refused.
The last section reads the spelling of a judgment, which is the other kind of notation that a page
declares.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.NotationControls

open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL Commands
open Mettapedia.GSLT.Core.NonFactorization
open PriorityOrder (Token read taker)
open Mettapedia.OSLF.MeTTaIL (CoreLanguageDef)

/-! ## One language with two orders -/

namespace TighterProducts

Module Arithmetic {
  Theory Numbers() {
    Types { Number; }
    Terms {
      One . |- "1" : Number;
      Add . a : Number, b : Number |- a "+" b : Number;
      Mul . a : Number, b : Number |- a "*" b : Number;
      priorities left Mul > left Add;
    }
  }
  theory Numbers()
}
#module_roundtrip Arithmetic

end TighterProducts

namespace TighterSums

Module Arithmetic {
  Theory Numbers() {
    Types { Number; }
    Terms {
      One . |- "1" : Number;
      Add . a : Number, b : Number |- a "+" b : Number;
      Mul . a : Number, b : Number |- a "*" b : Number;
      priorities left Add > left Mul;
    }
  }
  theory Numbers()
}
#module_roundtrip Arithmetic

end TighterSums

/-- The lines of a page, none if it is refused. -/
def linesOf (m : ModuleData) : PriorityOrder.Declaration String := (elaboratePriorities [] m).toOption.getD []

theorem products_lines : linesOf TighterProducts.Arithmetic.module =
    [[⟨some .left, ["Mul"]⟩, ⟨some .left, ["Add"]⟩]] := by decide +kernel

theorem sums_lines : linesOf TighterSums.Arithmetic.module =
    [[⟨some .left, ["Add"]⟩, ⟨some .left, ["Mul"]⟩]] := by decide +kernel

/-- Without their lines the two pages are the same. -/
theorem same_otherwise : TighterProducts.Arithmetic.module.withoutPriorities =
    TighterSums.Arithmetic.module.withoutPriorities := rfl

/-- **The two pages have one language.** -/
theorem same_language : elaborate [] TighterProducts.Arithmetic.module = elaborate [] TighterSums.Arithmetic.module := by
  have read (m : ModuleData) (ok : (elaborateWithLogic [] m).toOption.isSome = true) :
      ∃ total, elaborateWithLogic [] m = .ok total := by
    cases h : elaborateWithLogic [] m with
    | ok total => exact ⟨total, rfl⟩
    | error e => simp [h, Except.toOption] at ok
  obtain ⟨left, products⟩ := read TighterProducts.Arithmetic.module (by decide +kernel)
  obtain ⟨right, sums⟩ := read TighterSums.Arithmetic.module (by decide +kernel)
  rw [elaborate, elaborate, products, sums, elaborate_eq_of_withoutPriorities rfl same_otherwise products sums]

/-- The text `1 + 1 * 1`. -/
def text : List (Token String String) :=
  [.atom "One", .bin "Add", .atom "One", .bin "Mul", .atom "One"]

theorem products_first : read (taker (linesOf TighterProducts.Arithmetic.module)) text =
    some (.bin (.atom "One") "Add" (.bin (.atom "One") "Mul" (.atom "One"))) := by
  rw [products_lines]
  decide

theorem sums_first : read (taker (linesOf TighterSums.Arithmetic.module)) text =
    some (.bin (.bin (.atom "One") "Add" (.atom "One")) "Mul" (.atom "One")) := by
  rw [sums_lines]
  decide

/-- **How a page groups its notation is no function of its language.** -/
theorem grouping_not_determined :
    ¬ Factors (fun m : ModuleData => elaborate [] m) (fun m => read (taker (linesOf m)) text) :=
  NonTrivialFiber.not_factors
    { left := TighterProducts.Arithmetic.module
      right := TighterSums.Arithmetic.module
      sameShadow := same_language
      differentValue := by
        rw [products_first, sums_first]
        decide }

/-- The core of the two pages. -/
def core : CoreLanguageDef :=
  CoreLanguageDef.ofResolved (TighterProducts.Arithmetic.language.toOption.get (by decide +kernel))
    (by decide +kernel)

theorem core_reads : (elaborate [] TighterSums.Arithmetic.module).toOption = some core.language := by
  decide +kernel

theorem products_admitted : PriorityOrder.Admitted core.language (linesOf TighterProducts.Arithmetic.module) := by
  decide +kernel

theorem sums_admitted : PriorityOrder.Admitted core.language (linesOf TighterSums.Arithmetic.module) := by
  decide +kernel

/-- The lines of the two pages are two declarations over their core. They read `1 + 1 * 1` differently. -/
def twoOrders : NonTrivialFiber PriorityOrder.layer.toCoGSLTLayer.toExtensionLayer.erase
    (fun attached => read (taker attached.2.1) text) where
  left := ⟨core, linesOf TighterProducts.Arithmetic.module, products_admitted⟩
  right := ⟨core, linesOf TighterSums.Arithmetic.module, sums_admitted⟩
  sameShadow := (rfl : core = core)
  differentValue := by
    rw [products_first, sums_first]
    decide

/-- **Nor is it a function of the core.** -/
theorem grouping_not_determined_by_core :
    ¬ Factors PriorityOrder.layer.toCoGSLTLayer.toExtensionLayer.erase
      (fun attached => read (taker attached.2.1) text) :=
  twoOrders.not_factors

/-- The two declarations have no union. -/
theorem no_union : (PriorityOrder.layer.monoid core).op twoOrders.left.2 twoOrders.right.2 = none :=
  PriorityOrder.union_eq_none_iff.mpr (by decide +kernel)

/-- Each page prints the product of a sum in its own way, with brackets only where they are needed. -/
theorem printed_differently :
    let product : PriorityOrder.Tree String String :=
      .bin (.bin (.atom "One") "Add" (.atom "One")) "Mul" (.atom "One")
    (PriorityOrder.print (taker (linesOf TighterProducts.Arithmetic.module)) product).text =
        [.opening, .atom "One", .bin "Add", .atom "One", .closing, .bin "Mul", .atom "One"] ∧
      (PriorityOrder.print (taker (linesOf TighterSums.Arithmetic.module)) product).text = text := by
  rw [products_lines, sums_lines]
  decide

/-! ## Lines and the other declarations of a page -/

/-! A line names a constructor and not its label: it follows the constructor through a replacement. -/

Module Renamed {
  Theory Numbers() {
    Types { Number; }
    Terms {
      One . |- "1" : Number;
      Add . a : Number, b : Number |- a "+" b : Number;
      Mul . a : Number, b : Number |- a "*" b : Number;
      priorities left Mul > left Add;
    }
  }
  Theory Written() { Numbers() Replacements { Add => Plus . a : Number, b : Number |- a "plus" b : Number; } }
  theory Written()
}

theorem follows_replacement : linesOf Renamed.module = [[⟨some .left, ["Mul"]⟩, ⟨some .left, ["Plus"]⟩]] := by
  decide +kernel

/-! The words of a line are names everywhere else. This page has three operators with such names, and
two lines about them. -/

Module Words {
  Theory Numbers() {
    Types { Number; }
    Terms {
      left . a : Number, b : Number |- a "l" b : Number;
      right . a : Number, b : Number |- a "r" b : Number;
      priorities . a : Number, b : Number |- a "p" b : Number;
      priorities right right > left left;
      priorities left > priorities;
    }
  }
  theory Numbers()
}
#module_roundtrip Words

theorem words_are_names : linesOf Words.module =
    [[⟨some .right, ["right"]⟩, ⟨some .left, ["left"]⟩], [⟨none, ["left"]⟩, ⟨none, ["priorities"]⟩]] ∧
      taker (linesOf Words.module) "right" "priorities" = some .first := by decide +kernel

/-! The first line puts sums and differences at one level. So the second line cannot order them. -/

Module OneLevel {
  Theory Numbers() {
    Types { Number; }
    Terms {
      Add . a : Number, b : Number |- a "+" b : Number;
      Sub . a : Number, b : Number |- a "-" b : Number;
      priorities left Add, Sub;
      priorities Add > Sub;
    }
  }
  theory Numbers()
}

/-- The refusal of a page for the order that its lines give. -/
def faultOf (m : ModuleData) : Option (PriorityOrder.Fault String) :=
  match elaborate [] m with
  | .error (.priorityFault reason) => some reason
  | _ => none

theorem one_level_is_no_order : faultOf OneLevel.module = some (.cycle ["Sub", "Add"]) := by decide +kernel

/-! The two arms of a join order different operators of their common part. The join has both lines. -/

Module Joined {
  Theory Numbers() {
    Types { Number; }
    Terms {
      Add . a : Number, b : Number |- a "+" b : Number;
      Mul . a : Number, b : Number |- a "*" b : Number;
      Pow . a : Number, b : Number |- a "^" b : Number;
    }
  }
  Theory Sums(n : Numbers) { n Terms { priorities left Mul > left Add; } }
  Theory Powers(n : Numbers) { n Terms { priorities right Pow > Mul; } }
  Theory Both() { let n = Numbers() in Sums(n) \/ Powers(n) }
  theory Both()
}

/-- Only the join orders powers and sums. -/
theorem join_closes_the_order :
    linesOf Joined.module = [[⟨some .left, ["Mul"]⟩, ⟨some .left, ["Add"]⟩],
        [⟨some .right, ["Pow"]⟩, ⟨none, ["Mul"]⟩]] ∧
      taker (linesOf Joined.module) "Pow" "Add" = some .first := by decide +kernel

/-! The arms of this join contradict each other, although each of them has an order. -/

Module Contradicting {
  Theory Numbers() {
    Types { Number; }
    Terms {
      Add . a : Number, b : Number |- a "+" b : Number;
      Mul . a : Number, b : Number |- a "*" b : Number;
    }
  }
  Theory Products(n : Numbers) { n Terms { priorities Mul > Add; } }
  Theory Sums(n : Numbers) { n Terms { priorities Add > Mul; } }
  Theory First() { Products(Numbers()) }
  Theory Second() { Sums(Numbers()) }
  Theory Both() { let n = Numbers() in Products(n) \/ Sums(n) }
  theory Both()
}

theorem contradiction_refused : faultOf Contradicting.module = some (.cycle ["Mul", "Add"]) ∧
    (elaborateTheory [] Contradicting.module ["First"]).toOption.isSome = true ∧
    (elaborateTheory [] Contradicting.module ["Second"]).toOption.isSome = true := by decide +kernel

/-! Operators of one level cannot repeat from two sides, also if two lines say so. -/

Module TwoSides {
  Theory Numbers() {
    Types { Number; }
    Terms {
      Add . a : Number, b : Number |- a "+" b : Number;
      Sub . a : Number, b : Number |- a "-" b : Number;
      priorities left Add, Sub;
      priorities right Sub;
    }
  }
  theory Numbers()
}

theorem two_sides_refused : faultOf TwoSides.module = some (.twoSides ["Add", "Sub"]) := by decide +kernel

/-! A line can name only a constructor that the theory has. -/

Module Unknown {
  Theory Numbers() {
    Types { Number; }
    Terms {
      Add . a : Number, b : Number |- a "+" b : Number;
      priorities left Mul > left Add;
    }
  }
  theory Numbers()
}

theorem unknown_refused : (match elaborate [] Unknown.module with
    | .error (.priorityUnknown label) => some label
    | _ => none) = some "Mul" := by decide +kernel

/-! ## Reading the lines -/

open Lean Elab Command in
run_cmd
  activateScoped `Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
  let env ← getEnv
  let reads (body : String) := (Commands.readFormat env `moduleBlock body "<lines>").isOk
  for line in ["priorities left Mul > left Add ;", "priorities \"Mul\", Div > Add ;", "priorities left ;",
      "priorities left left, right > right right ;"] do
    unless reads ("Terms { " ++ line ++ " }") do throwError "refused {line}"
  for line in ["priorities ;", "priorities both Mul > Add ;", "preferences Mul > Add ;", "priorities Mul > ;",
      "priorities left Mul, > Add ;"] do
    if reads ("Terms { " ++ line ++ " }") then throwError "accepted {line}"
  if reads "Replacements { priorities left Mul > left Add ; }" then throwError "accepted a line in a replacement"

open Compilation.Correctness.ModuleGrammar in
/-- The lines of a page as the reader of the grammar gives them. -/
def readByGrammar (text : String) : Option (PriorityOrder.Declaration String) := do
  let R ← Notation.moduleReader
  let [(_, files)] ← R.packed ⟨[], text⟩ 1024 some | none
  let document ← (LbnfDecode.decodeDocument files.main).toOption
  (elaboratePriorities [] document.presentation).toOption

/-- A page with the operators `Add` and `left` and one more row in its Terms block. -/
def page (row : String) : String :=
  "Module Page { Theory Numbers() { Types { Number; } Terms {
    Add . a : Number, b : Number |- a \"+\" b : Number;
    left . a : Number, b : Number |- a \"*\" b : Number;
    " ++ row ++ " } } theory Numbers() }"

#guard readByGrammar (page "priorities left \"left\" > left Add;") == some [[⟨some .left, ["left"]⟩, ⟨some .left, ["Add"]⟩]]
-- Without an operator behind it, `left` is the operator.
#guard readByGrammar (page "priorities left > right Add;") == some [[⟨none, ["left"]⟩, ⟨some .right, ["Add"]⟩]]
#guard readByGrammar (page "") == some []
#guard readByGrammar (page "preferences left > Add;") == none
#guard readByGrammar (page "priorities both left > left Add;") == none
#guard readByGrammar (page "priorities left left > left Sub;") == none

/-! ## The spelling of a judgment -/

section Judgments

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Judgments.Notation (Form Item declaration makeNode makeList)

/-- A word as the grammar reads it. -/
def word (text : String) : Atom :=
  let characters := text.toList.foldr (fun c rest =>
    .expression [.symbol "bnf-v1:text-cons", .grounded (.int c.toNat), rest]) (.symbol "bnf-v1:text-nil")
  let nil := Atom.symbol "LNil"
  .expression [.symbol "LbnfAstTokenV1", .grounded (.string "Ident"), nil, characters, nil, nil, nil]

def spelling (items : List Atom) : Atom :=
  let span := Atom.symbol "LNil"
  makeNode "JudgmentNotation" "INotation" span [word "typed", makeList "[JudgmentItem]" span items]

def one (label : String) (parts : List Atom := []) : Atom :=
  makeNode "JudgmentItem" label (.symbol "LNil") parts

/-- `typed ::= _ "⊢" _ ":" _;` -/
def typing : Atom :=
  spelling [one "JPlace", one "JWord" [one "JLiteral" [word "⊢"]], one "JPlace", one "JColon", one "JPlace"]

theorem typing_read : (declaration typing).toOption = some (some (word "typed",
    ⟨[.place, .word "⊢", .place, .word ":", .place]⟩)) := by decide +kernel

/-- An infix spelling with a type is one of these forms, so it is the same notation of a judgment. -/
theorem typing_is_ascribed : (⟨[.place, .word "⊢", .place, .word ":", .place]⟩ : Form) = .ascribed "⊢" := rfl

/-- A mark that is neither a place nor a word is refused. -/
theorem mark_refused : (declaration (spelling [one "JPlace", one "JApply"])).toOption = none := by
  decide +kernel

end Judgments

end Mettapedia.GSLT.LanguageDef.ModuleSource.NotationControls
