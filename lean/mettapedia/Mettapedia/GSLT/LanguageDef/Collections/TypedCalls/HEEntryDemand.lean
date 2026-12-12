module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReturns
import all Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReturns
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
/-!
# Entry demand versus return demand in HE

A held expression does not enter dispatch. Range transparency is a law
of a selected invocation and its return continuation, not a reason to
replace arbitrary expected types at expression entry.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEEntryDemand

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.CompletedDelivery (arrowType)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- At either expression-holding demand, no declaration, equation or
grounded operation is consulted. -/
theorem metatype_keeps_expression (space : Space) (operations : GroundedDispatch)
    (head : Atom) (args : List Atom) (expected : Atom)
    (hold : expected = Atom.atomType ∨ expected = Atom.expressionType)
    (bindings : Bindings) (fuel : Nat) (live : List Atom) :
    evalAtom space operations (.expression (head :: args)) expected bindings (fuel + 1) live =
      [(.expression (head :: args), bindings)] := by
  rcases hold with rfl | rfl <;> rw [evalAtom] <;>
    simp [getMetaType, Atom.expressionType]

namespace Examples

open HEReturns.Controls (answersAt castSpace num str)
open Mettapedia.GSLT.LanguageDef.Collections.HECorrespondence.Interpreter (apply symbol)

def call : Atom := apply "g" [num 1]

/-- `g` has only an Undefined range. An ordinary invocation answers `"s"`;
requesting the expression itself answers `(g 1)` instead. -/
theorem a_transparent_range_cannot_remove_entry_demand :
    getAtomTypes castSpace (symbol "g") = [arrowType [symbol "Number"] Atom.undefinedType] ∧
      answersAt castSpace call Atom.undefinedType 16 = [str "s"] ∧
      answersAt castSpace call Atom.atomType 16 = [call] ∧
      answersAt castSpace call Atom.expressionType 16 = [call] := by
  decide +kernel

/-- Discarding the expected type of the selected polymorphic branch would
turn this `BadType` report into an ordinary string. -/
theorem dropping_the_polymorphic_demand_loses_the_type_error :
    let program := HEReturns.Controls.ifSpace
    let conditional := apply "w" [num 1]
    answersAt program conditional (symbol "Number") 16 =
      [mkError (str "s") (.badType (symbol "Number") (symbol "String"))] ∧
    answersAt program conditional Atom.undefinedType 16 = [str "s"] := by
  decide +kernel

end Examples

#print axioms metatype_keeps_expression
#print axioms Examples.a_transparent_range_cannot_remove_entry_demand
#print axioms Examples.dropping_the_polymorphic_demand_loses_the_type_error

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEEntryDemand
