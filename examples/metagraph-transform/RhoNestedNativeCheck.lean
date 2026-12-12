import Lean.Data.Json
import Mettapedia.GSLT.Readers.Rho.Record
import Mettapedia.OSLF.MeTTaIL.ModelWeight
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.BagMemberCommunication
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Engine

/-! # Closed rho observations for the native comparison

The executable rho engine and direct bag search must give the same
canonical residual for each occurrence, with multiplicity. Only the
value classes cross the native LTS boundary; that interface does not
expose a word of participants.
-/

set_option autoImplicit false

namespace RhoNestedNativeCheck

open Lean
open Mettapedia.GSLT.Readers.Rho.Record (RName RProc RProcs)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open BagMemberCommunication
open Canonical (bagContents)
open LexCanonical (lexCanon sortLex)

private def procs : List RProc → RProcs
  | [] => .nil
  | x::xs => .cons x (procs xs)

-- Only the established mrho printer writes tokens. This adapter assigns
-- printable names to the binding indices of the test processes.
mutual
  private def name : Nat → List String → Pattern → Option RName
    | 0, _, _ => none
    | k+1, bound, p =>
      match p with
      | .bvar i => bound[i]?.map RName.var
      | .apply "NQuote" [body] => (proc k bound body).map RName.quote
      | _ => none

  private def proc : Nat → List String → Pattern → Option RProc
    | 0, _, _ => none
    | k+1, bound, p => do
      match p with
      | .apply "PZero" [] => some .nil
      | .apply "POutput" [channel,value] =>
        return .send (← name k bound channel) (← proc k bound value)
      | .apply "PInput" [channel,.lambda _ body] =>
        let fresh := "b" ++ toString bound.length
        return .recv (← name k bound channel) fresh (← proc k (fresh::bound) body)
      | .apply "PDrop" [argument] => return .drop (← name k bound argument)
      | .collection .hashBag children none =>
        return .par (procs (← children.mapM (proc k bound)))
      | _ => none
end

private def printProc (p : Pattern) : IO String :=
  match proc (Mettapedia.OSLF.MeTTaIL.Wrappers.weight p + 1) [] p with
  | some value => pure (String.intercalate " " value.toks)
  | none => throw (IO.userError "cannot print a closed strict-core process")

private def zero : Pattern := .apply "PZero" []
private def quote : Pattern → Pattern := fun p => .apply "NQuote" [p]
private def drop : Pattern → Pattern := fun n => .apply "PDrop" [n]
private def c := quote zero
private def value := output c zero
private def gate := quote value
private def marker := output (quote (output gate zero)) zero
private def send := output c value
private def recv := input c (drop (.bvar 0))
private def waiting := input gate (par [send,recv])
private def underBinder :=
  input c (input gate (par [drop (.bvar 1),output gate (drop (.bvar 0))]))

private def examples : List (String × List Pattern × Nat) :=
  [⟨"equal-sends", [send,recv,send,marker], 2⟩,
   ⟨"different-payloads", [send,recv,output c zero,marker], 2⟩,
   ⟨"competing-receivers", [send,recv,input c zero,output c zero], 4⟩,
   ⟨"beneath-next-binder", [send,underBinder,output gate zero,marker], 1⟩,
   ⟨"waiting-body", [waiting,output c zero,marker], 0⟩,
   ⟨"quoted-redex", [output (quote (par [send,recv])) zero,marker], 0⟩,
   ⟨"equivalent-channel", [send, input (quote (par [zero,zero])) (drop (.bvar 0)), marker], 1⟩]

private def layouts (xs : List Pattern) : List Pattern :=
  [par xs, par xs.reverse, par [par (xs.take 2), par (xs.drop 2), zero]]

private def direct (p : Pattern) : List Pattern :=
  (outcomes (bagContents [lexCanon p])).map (lexCanon ∘ par)

private def engine (p : Pattern) : List Pattern :=
  (Engine.findAllComm (bagContents [lexCanon p])).map lexCanon

private def checkWord (label : String) (p : Pattern) : IO (List Pattern) := do
  let word := direct p
  unless sortLex word == sortLex (engine p) do
    throw (IO.userError s!"{label}: direct bag and rho engine successor words disagree")
  pure word

private def observe (label : String) (p : Pattern) (witnesses : Nat) :
    IO (Pattern × List Pattern × List Pattern) := do
  let first ← checkWord label p
  unless first.length == witnesses do
    throw (IO.userError s!"{label}: expected {witnesses} direct pairs, found {first.length}")
  let afterOne := if first.isEmpty then [lexCanon p] else first.eraseDups
  let afterTwo ← afterOne.flatMapM fun q => do
    let tail ← checkWord (label ++ " second") q
    pure (if tail.isEmpty then [q] else tail.eraseDups)
  pure (lexCanon p, sortLex first.eraseDups, sortLex afterTwo.eraseDups)

private def emit (label : String) (members : List Pattern) (witnesses : Nat) : IO Unit := do
  let sources := layouts members
  let (quiet,first,second) ← observe label (par members) witnesses
  for (p,index) in sources.tail.zipIdx do
    let seen ← observe s!"{label}/{index + 1}" p witnesses
    unless seen == (quiet,first,second) do
      throw (IO.userError s!"{label}: layout changed the Lean observation")
  IO.println (Json.mkObj [
    ("name", toJson label), ("layouts", toJson (← sources.mapM printProc)),
    ("quiet", toJson (← printProc quiet)), ("pairCount", toJson witnesses),
    ("one", toJson (← first.mapM printProc)), ("two", toJson (← second.mapM printProc))]).compress

def main : IO Unit := do
  for (label, members, count) in examples do
    emit label members count

end RhoNestedNativeCheck

def main : IO Unit := RhoNestedNativeCheck.main
