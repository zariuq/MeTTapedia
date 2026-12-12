module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeQueries
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeQueries
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeLibrary
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeLibrary
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls

import all Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeQueries
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeLibrary
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls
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

/-! Separating source runs for the live type service and its pure boundary. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.SourceSignature (atom call list integer var predicate)
open IntrinsicTypeFacts (TypeTerm named undefinedType)
open IndependentTypeOutput (row)
open MainlineSourceTypeQueries (guard Issue Operation)
open MainlineOpenTypeGuard (Offers)
open MainlineRetainedGraph (World)
open MainlineGraphReduceControls (memory)
open MainlineGraphSourceControls (sourceWorld)

def rule (name : String) (arguments : List SourceSignature.Term) (body : SourceSignature.Goal := .succeed) :
    SourceSignature.Clause := ⟨predicate name arguments, body, .ordinary, none⟩

def declaration (subject type : SourceSignature.Term) : SourceSignature.Clause := rule "&self" [atom ":", subject, type]
def arrow (fields : List SourceSignature.Term) : SourceSignature.Term := list (atom "->" :: fields)
def app (name : String) (children : List TypeTerm) : TypeTerm := row (named name :: children)
def num (value : Int) : TypeTerm := .const (.number (toString value))

def world (program : SourceSignature.Program) : World := ⟨sourceWorld program (memory #[]), 0⟩

def standard (program : SourceSignature.Program) (op : Operation) (subject requested : TypeTerm) (budget : Nat := 6000) :
    Option (Offers Issue) :=
  match MainlineSourceTypeLibrary.load with
  | .error _ => none
  | .ok library => some (guard budget op id (world (library ++ program)) [] subject requested)

def recursiveBindingsAreReadFromBothPorts : Bool :=
  let t := var "T" 0
  let pickNumber := list [atom "pick", integer 7]
  let library := [declaration (atom "g") (arrow [t, t, t]),
    declaration pickNumber (atom "Number"),
    declaration (list [atom "pick", SourceSignature.string "bee"]) (atom "String"),
    declaration (list [atom "g", pickNumber, integer 9]) (atom "Bonus")]
  let expression := app "g" [app "pick" [.var 0], num 9]
  match standard library .type expression (.var 2) with
  | some observed => decide (observed.answers.map (fun bindings => (bindings 0, bindings 2)) =
      [(num 7, named "Number"), (num 7, named "Bonus")] ∧ observed.terminalFault.isNone = true)
  | none => false
#guard recursiveBindingsAreReadFromBothPorts

def freshOutputIsJoinedAfterArgumentChecking : Bool :=
  let library := [declaration (atom "f") (arrow [atom "Number", atom "Tag"])]
  match standard library .type (app "f" [.var 0]) (.var 0) with
  | some observed => decide (observed.answers.map (· 0) = [named "Tag"] ∧ observed.terminalFault.isNone = true)
  | none => false
#guard freshOutputIsJoinedAfterArgumentChecking

def failedRangeDoesNotAuthorizeTheStructuralList : Bool :=
  let library := [declaration (atom "f") (arrow [atom "Number", atom "Tag"])]
  let structural := row [app "->" [named "Number", named "Tag"], named "Number"]
  match standard library .type (app "f" [num 7]) structural with
  | some observed => decide (observed.answers.isEmpty = true ∧ observed.terminalFault.isNone = true)
  | none => false
#guard failedRangeDoesNotAuthorizeTheStructuralList

def recursiveSkipDoesNotTreatUnderscoreAsUndefined : Bool :=
  let library := [declaration (atom "skip") (arrow [atom "%Undefined%", atom "Tag"]),
    declaration (atom "check") (arrow [atom "_", atom "Tag"])]
  match standard library .type (app "skip" [num 7]) (named "Tag"), standard library .type (app "check" [num 7]) (named "Tag") with
  | some skipped, some checked => decide (skipped.answers.length = 1 ∧ checked.answers.isEmpty = true ∧
      skipped.terminalFault.isNone = true ∧ checked.terminalFault.isNone = true)
  | _, _ => false
#guard recursiveSkipDoesNotTreatUnderscoreAsUndefined

def requestedUndefinedNeedsRealAbsenceOrAWitness : Bool :=
  match standard [] .type (named "no-declaration") undefinedType,
      standard [] .type (num 7) undefinedType,
      standard [declaration (atom "has-undefined") (atom "%Undefined%")] .type (named "has-undefined") undefinedType with
  | some absent, some number, some explicit =>
    decide (absent.answers.length = 1 ∧ number.answers.isEmpty = true ∧ explicit.answers.length = 1 ∧
      absent.terminalFault.isNone = true ∧ number.terminalFault.isNone = true ∧ explicit.terminalFault.isNone = true)
  | _, _, _ => false
#guard requestedUndefinedNeedsRealAbsenceOrAWitness

def registeredSymbolHasSeparateFreshAndBoundMetatypeReads : Bool :=
  let registered := [rule "fun" [atom "widget"]]
  match standard registered .metatype (named "widget") (.var 0), standard registered .metatype (named "widget") (named "Symbol") with
  | some inferred, some bound => decide (inferred.answers.map (· 0) = [named "Grounded"] ∧ bound.answers.length = 1 ∧
      inferred.terminalFault.isNone = true ∧ bound.terminalFault.isNone = true)
  | _, _ => false
#guard registeredSymbolHasSeparateFreshAndBoundMetatypeReads

def productiveFreeArrowDoesNotClaimExhaustion : Bool :=
  let library := [declaration (atom "unbounded") (var "Scheme" 0)]
  match standard library .type (app "unbounded" [num 3]) (named "Tag") 800 with
  | some observed =>
    match observed.terminalFault with
    | some .window => !observed.answers.isEmpty
    | _ => false
  | none => false
#guard productiveFreeArrowDoesNotClaimExhaustion

def theReadOnlyBoundaryDoesNotExecuteAWrite : Bool :=
  let writes := rule "get-type" [atom "token", atom "Tag"] (call "assertz" [atom "leaked"])
  let observed := guard 128 .type id (world [writes]) [] (named "token") (named "Tag")
  match observed.terminalFault with
  | some (.forbiddenRequest (.assertz _)) => observed.answers.isEmpty
  | _ => false
#guard theReadOnlyBoundaryDoesNotExecuteAWrite

def aGroundGuardCanStopBeforeTheLaterForbiddenBranch : Bool :=
  let good := rule "get-type" [atom "token", atom "Tag"]
  let writes := rule "get-type" [atom "token", atom "Tag"] (call "assertz" [atom "unreached"])
  let reached := world [good, writes]
  let complete := guard 128 .type id reached [] (named "token") (named "Tag")
  let needed := MainlineOpenTypeGuard.valueMatches (guard 128 .type id) (guard 128 .metatype id)
    reached [] (named "token") (.checked (named "Tag"))
  match complete.terminalFault with
  | some (.forbiddenRequest (.assertz _)) =>
    decide (complete.answers.length = 1 ∧ needed.answers.length = 1 ∧ needed.terminalFault.isNone = true)
  | _ => false
#guard aGroundGuardCanStopBeforeTheLaterForbiddenBranch

def outputIsNotSilentlyDiscarded : Bool :=
  let announces := rule "get-type" [atom "token", atom "Tag"] (call "format" [atom "not a pure read", SourceSignature.nil])
  let observed := guard 128 .type id (world [announces]) [] (named "token") (named "Tag")
  match observed.terminalFault with
  | some (.output "not a pure read") => observed.answers.isEmpty
  | _ => false
#guard outputIsNotSilentlyDiscarded

def aGlobalReadCannotBindAHiddenCallerCell : Bool :=
  let shared := memory #[.var (.at 0 ⟨"Standing", 0⟩) none]
  let reads := rule "get-type" [atom "token", atom "Tag"] (call "nb_getval" [atom "held", atom "changes-held-value"])
  let entry : World := ⟨{sourceWorld [reads] shared with globals := [(.atom "held", 0)]}, 1⟩
  let observed := guard 128 .type id entry [] (named "token") (named "Tag")
  match observed.terminalFault with
  | some .callerCellsChanged => observed.answers.isEmpty
  | _ => false
#guard aGlobalReadCannotBindAHiddenCallerCell

def aClosedGlobalReadCanRefineTheRequestedType : Bool :=
  let stored := memory #[.const (.atom "Tag")]
  let result := var "Wanted" 0
  let reads := rule "get-type" [atom "token", result] (call "nb_getval" [atom "held", result])
  let entry : World := ⟨{sourceWorld [reads] stored with globals := [(.atom "held", 0)]}, 1⟩
  let observed := guard 128 .type id entry [] (named "token") (.var 2)
  decide (observed.answers.map (· 2) = [named "Tag"] ∧ observed.terminalFault.isNone = true)
#guard aClosedGlobalReadCanRefineTheRequestedType

def anOpenGlobalIsNotAFreshLocalAnswer : Bool :=
  let stored := memory #[.var (.at 0 ⟨"Standing", 0⟩) none]
  let result := var "Wanted" 0
  let reads := rule "get-type" [atom "token", result] (call "nb_getval" [atom "held", result])
  let entry : World := ⟨{sourceWorld [reads] stored with globals := [(.atom "held", 0)]}, 1⟩
  let observed := guard 128 .type id entry [] (named "token") (.var 2)
  match observed.terminalFault with
  | some (.escapedSourceVariable identity) => decide (identity.scope = 0 ∧ observed.answers.isEmpty = true)
  | _ => false
#guard anOpenGlobalIsNotAFreshLocalAnswer

def rationalQueryReplyIsNotFiniteRefusal : Bool :=
  let output := var "Output" 0
  let loops := rule "get-type" [atom "token", output] (.unify output (list [atom "loop", output]))
  let observed := guard 160 .type id (world [loops]) [] (named "token") (.var 2)
  match observed.terminalFault with
  | some (.observation (.readback .notFinite)) => observed.answers.isEmpty
  | _ => false
#guard rationalQueryReplyIsNotFiniteRefusal

def absentTypeEntryIsNotMetatypeFallback : Bool :=
  let wouldSucceed := rule "get-metatype" [atom "token", atom "Tag"]
  let observed := MainlineOpenTypeGuard.valueMatches (guard 40 .type id) (guard 40 .metatype id)
    (world [wouldSucceed]) [] (named "token") (.checked (named "Tag"))
  match observed.terminalFault with
  | some (.unavailable "get-type") => observed.answers.isEmpty
  | _ => false
#guard absentTypeEntryIsNotMetatypeFallback

def stoppedActualTypeQueryDoesNotTryTheMetatype : Bool :=
  let subject := var "Subject" 0
  let wanted := var "Wanted" 1
  let loops := rule "get-type" [subject, wanted] (call "get-type" [subject, wanted])
  let wouldSucceed := rule "get-metatype" [atom "token", atom "Tag"]
  let observed := MainlineOpenTypeGuard.valueMatches (guard 40 .type id) (guard 40 .metatype id)
    (world [loops, wouldSucceed]) [] (named "token") (.checked (named "Tag"))
  match observed.terminalFault with
  | some .window => observed.answers.isEmpty
  | _ => false
#guard stoppedActualTypeQueryDoesNotTryTheMetatype

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeControls

end
