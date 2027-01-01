module

public import Mettapedia.GSLT.LanguageDef.TptpOfficialGroundResolutionVerifier

public meta import Mettapedia.GSLT.LanguageDef.TptpOfficialGroundResolutionVerifier
import all Mettapedia.GSLT.LanguageDef.TptpOfficialGroundResolutionVerifier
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

namespace Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.TptpOfficialGroundResolutionVerifier

protected def quote (value : String) : String :=
  "\"" ++ (value.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
open Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary (quote)

protected def carrierFor? (language : LanguageDef.Source) (expected : TypeExpr) :
    Option CarrierKind := do
  let .base sort := expected | none
  let declaration <- language.types.find? (fun declaration => declaration.name == sort)
  some declaration.carrier
open Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary (carrierFor?)

mutual
  /-- Render a checked first-order carrier term while preserving the difference
  between nullary constructors and builtin values.  `Pattern` deliberately
  represents both with `apply _ []`; the expected sort from the supplied
  `LanguageDef.Source` is therefore essential to faithful MeTTa serialization. -/
  protected def renderTyped? (language : LanguageDef.Source) :
      Pattern -> TypeExpr -> Option String
    | .apply head [], expected =>
        match carrierFor? language expected with
        | some .builtinString => some (quote head)
        | some .builtinInt => if head.toInt?.isSome then some head else none
        | some .builtinBool =>
            if head == "True" || head == "False" then some head else none
        | _ =>
            match expected with
            | .base category =>
                if language.terms.any fun rule =>
                    rule.label == head && rule.category == category &&
                      rule.params.isEmpty
                then some s!"({head})"
                else none
            | _ => none
    | .apply head arguments, expected => do
        let .base category := expected | none
        let rule <- language.terms.find? fun rule =>
          rule.label == head && rule.category == category &&
            rule.params.length == arguments.length
        let rendered <- Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary.renderArguments? language arguments rule.params
        some ("(" ++ head ++ " " ++ String.intercalate " " rendered ++ ")")
    | _, _ => none

  protected def renderArguments? (language : LanguageDef.Source) :
      List Pattern -> List TermParam -> Option (List String)
    | [], [] => some []
    | argument :: arguments, parameter :: parameters => do
        let expected <- parameterType? parameter
        let first <- Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary.renderTyped? language argument expected
        let rest <- Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary.renderArguments? language arguments parameters
        some (first :: rest)
    | _, _ => none
end
open Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary (renderTyped?)

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [path] =>
      match renderTyped? TptpOfficialSemanticCarrier.language Canary.valid
          (.base "TptpSemantic:derivation") with
      | some rendered =>
          IO.FS.writeFile path (rendered ++ "\n")
          pure 0
      | none =>
          IO.eprintln "the official ground-resolution canary is not serializable"
          pure 1
  | _ =>
      IO.eprintln
        "usage: export-tptp-official-ground-resolution-canary <output>"
      pure 2

end Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary

def main (arguments : List String) : IO UInt32 :=
  Mettapedia.OSLF.Tools.ExportTptpOfficialGroundResolutionCanary.main arguments

end
