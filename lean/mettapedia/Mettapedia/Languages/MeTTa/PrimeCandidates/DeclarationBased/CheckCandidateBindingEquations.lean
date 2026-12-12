module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.AuthoredBindingEquationServices

import all Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.AuthoredBindingEquationServices
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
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
# Executable source-faithful authored binding-equation requests

A profile file fixes a namespace and the complete language name, type and
constructor inventory. The profile authorizes the binding signature and its
derived collection laws; arbitrary source equations and rewrites are outside
this file format. Requests carry their own exact metadata and native fields,
which must match that fixed profile. Both files use the shared `0`, `1`, `e`,
`a`, `p` alphabet with no whitespace. Successful responses retain the complete
request and checked service result.
-/

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CheckCandidateBindingEquations

open Mettapedia.OSLF.Binding.WireCodec
open AuthoredBindingEquationServices

def checkFile (profileFile requestFile : System.FilePath)
    (replyFile : Option System.FilePath) : IO UInt32 := do
  match Binary.Text.parse (← IO.FS.readFile profileFile) with
  | none => IO.eprintln "invalid profile alphabet"; return 2
  | some profileWord =>
    match Binary.canonicalDecodeWith External.profileCodec profileWord with
    | none => IO.eprintln "invalid profile"; return 2
    | some (scope, header) =>
      match Binary.Text.parse (← IO.FS.readFile requestFile) with
      | none => IO.eprintln "invalid request alphabet"; return 2
      | some requestWord =>
        match External.run scope (External.profileLanguage header) requestWord with
        | none => IO.println "refused"; return 1
        | some reply =>
          if let some destination := replyFile then
            IO.FS.writeFile destination (Binary.Text.render reply)
          IO.println "accepted"
          return 0

def run (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["check", profile, request] => checkFile profile request none
  | ["run", profile, request, reply] => checkFile profile request (some reply)
  | _ =>
    IO.println "candidateBindingEquations check <profile> <request> | run <profile> <request> <reply>"
    return 2

end Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CheckCandidateBindingEquations

def main (arguments : List String) : IO UInt32 :=
  Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CheckCandidateBindingEquations.run arguments

end
