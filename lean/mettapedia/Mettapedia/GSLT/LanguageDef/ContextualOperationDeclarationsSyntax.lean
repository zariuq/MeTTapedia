module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax

/-! # The rows of an `Operations` block

An `Operations` block of the `.module` format declares operations over a group of
inductive families. A row names the operation, its arguments and its result sort,
in the term and binder syntax of the `Inductives` block. An argument declares the
local telescope of its body: `body : [i : Fin n] Nat` has the local `i : Fin n` and
the body sort `Nat`, and an argument without locals is an ordinary binder. Both
readers of the format produce these records; reading resolves no name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations

open ModuleSource.InductiveSyntax

structure Argument where
  name : String
  locals : List Binder
  result : Term
  deriving DecidableEq, Repr

structure Operation where
  name : String
  arguments : List Argument
  result : Term
  deriving DecidableEq, Repr

/-- An argument as the block writes it: `body : [i : Fin n] Nat`, or `n : Nat` without locals. -/
def Argument.print (argument : Argument) : String :=
  match argument.locals with
  | [] => argument.name ++ " : " ++ argument.result.print
  | locals => argument.name ++ " : [" ++ ", ".intercalate (locals.map Binder.print) ++ "] " ++
      argument.result.print

/-- A row as the block writes it: `Tabulate (n : Nat, body : [i : Fin n] Nat) : Vec Nat n;`. -/
def Operation.print (operation : Operation) : String :=
  operation.name ++ " (" ++ ", ".intercalate (operation.arguments.map Argument.print) ++ ") : " ++
    operation.result.print ++ ";"

end Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations
