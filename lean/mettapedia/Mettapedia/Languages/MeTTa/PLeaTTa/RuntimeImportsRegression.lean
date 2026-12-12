module

public import Mettapedia.Languages.MeTTa.PLeaTTa.RuntimeImports

public meta import Mettapedia.Languages.MeTTa.PLeaTTa.RuntimeImports
import all Mettapedia.Languages.MeTTa.PLeaTTa.RuntimeImports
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
@[expose] public section

namespace Mettapedia.Languages.MeTTa.PLeaTTa.RuntimeImportsRegression

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)

private def bang (items : List Atom) : Atom :=
  .expr [.sym "!", .expr items]

#guard (unsupportedRuntimeDirective?
  (bang [.sym "import_prolog_function", .sym "get_time"])).isNone

#guard (unsupportedRuntimeDirective?
  (bang [.sym "import_prolog_function", .sym "not_registered"])).isNone

#guard (unsupportedRuntimeDirective?
  (bang [.sym "import_prolog_function"])).isSome

#guard (unsupportedRuntimeDirective?
  (bang [.sym "import_prolog_functions_from_file", .sym "skills.pl",
    .expr [.sym "shell", .sym "first_char", .sym "gc"]])).isNone

#guard (unsupportedRuntimeDirective?
  (bang [.sym "import!", .sym "&persistent",
    .expr [.sym "persistentPath"]])).isSome

#guard (unsupportedRuntimeDirective?
  (bang [.sym "export!", .sym "&persistent",
    .expr [.sym "persistentPath"]])).isSome

#guard (unsupportedRuntimeDirective?
  (bang [.sym "import!", .sym "&self", .gnd (.str "module.metta")])).isNone

#guard (unsupportedRuntimeDirective?
  (bang [.sym "py-call", .expr [.sym "math.sqrt", .gnd (.int 4)]])).isNone

#guard (unsupportedRuntimeDirective?
  (.expr [.sym "=", .expr [.sym "sleep", .var "seconds"],
    .expr [.sym "progn",
      .expr [.sym "translatePredicate",
        .expr [.sym "sleep", .var "seconds"]],
      .sym "True"]])).isNone

#guard (unsupportedRuntimeDirective?
  (bang [.sym "translatePredicate",
    .expr [.sym "sleep", .gnd (.int 1)]])).isSome

#guard (compileProgramSequentialForms (fun _ => false)
    [.importBegin, .importEnd true]).toOption.map (fun result => result.2) ==
  some [.importBegin, .importEnd true]

#guard importedPrologHostBacked "shell"
#guard importedPrologHostBacked "read_line_to_string"
#guard !importedPrologHostBacked "first_char"
#guard !importedPrologHostBacked "gc"

#guard match compileProgramSequentialForms (fun _ => false)
    [.prologRegister ["host_double"] true,
     .atom (bang [.sym "host_double", .gnd (.int 21)]) true] with
  | .ok (_, [.prologRegister ["host_double"] true,
      .query [Goal.bin "translatePredicate" [_] _] _ true]) => true
  | _ => false

end Mettapedia.Languages.MeTTa.PLeaTTa.RuntimeImportsRegression

end
