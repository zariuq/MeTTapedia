module

public import Mettapedia.GSLT.LanguageDef.TptpOfficialIncludeEnvironmentLookupLanguageDef

import all Mettapedia.GSLT.LanguageDef.TptpOfficialIncludeEnvironmentLookupLanguageDef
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

/-!
# Export the official TPTP include-environment lookup LanguageDef.Source

This tool writes the validated premise-bearing document and parent-relative
binding lookup language through the canonical five-field wire. Unsupported
declarations fail closed instead of being silently omitted.
-/

namespace Mettapedia.OSLF.Tools.ExportTptpOfficialIncludeEnvironmentLookupLanguageDef

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef

def runCli (arguments : List String) : IO UInt32 := do
  match arguments with
  | [output] =>
      match CanonicalWire.renderLanguage?
          TptpOfficialIncludeEnvironmentLookupLanguageDef.language with
      | some wire =>
          IO.FS.writeFile output wire
          pure 0
      | none =>
          IO.eprintln
            "canonical wire does not support every include-environment lookup row"
          pure 1
  | _ =>
      IO.eprintln
        "usage: ExportTptpOfficialIncludeEnvironmentLookupLanguageDef <output-file>"
      pure 2

end Mettapedia.OSLF.Tools.ExportTptpOfficialIncludeEnvironmentLookupLanguageDef

def main (arguments : List String) : IO UInt32 :=
  Mettapedia.OSLF.Tools.ExportTptpOfficialIncludeEnvironmentLookupLanguageDef.runCli
    arguments

end
