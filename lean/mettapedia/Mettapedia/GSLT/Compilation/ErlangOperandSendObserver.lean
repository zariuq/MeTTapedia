module

public import Mettapedia.GSLT.Compilation.ErlangOperandMachine

/-! # A request observer for Core Erlang operand order

A process step is a silent step of the observer. A send appends its
message to the reverse-chronological log and resumes the process with
that message. An optional self handler supplies a declared PID without
adding to the send log. Unhandled requests stay suspended.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ErlangOperandSendObserver
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.ErlangOperandMachine
open Mettapedia.GSLT.LanguageDef.ModuleFormat

def trace (messages process : Pattern) := Pattern.apply "ErTraceSends" [messages,process]

def initial (process : Pattern) := trace valueList.empty process

def install (language : LanguageDef.Source) (self? : Option Nat) : LanguageDef.Source := Id.run do
  let v := Pattern.fvar
  let n := Pattern.apply
  let xs := v "messages"
  let msg := v "message"
  let k := v "continuation"
  let constructor : GrammarRule := {
    label := "ErTraceSends"
    category := "ErObservedRun"
    params := [.simple "messages" (.base "ErValues"),.simple "process" (.base "ErMachineConfig")]
    syntaxPattern := [] }
  let follow : RewriteRule := {
    name := "TraceOperandStep"
    typeContext := []
    premises := [.congruence (v "process") (v "next")]
    left := trace xs (v "process")
    right := trace xs (v "next") }
  let request := n "ErActorRequest" [n "ErSend" [],valueList.encode [n "ErPid" [v "receiver"],msg],k]
  let ack := ErlangCompilation.rule "TraceSendAcknowledged" (trace xs request)
    (trace (valueList.push msg xs) (returned (valueList.encode [msg]) k))
  let identity := self?.toList.map fun pid =>
    ErlangCompilation.rule "TraceSelfAnswered" (trace xs (n "ErActorRequest" [n "ErSelf" [],valueList.empty,k]))
      (trace xs (returned (valueList.encode [n "ErPid" [ErlangCompilation.word pid]]) k))
  return {language with
    «types» := language.types ++ [.plain "ErObservedRun"]
    terms := language.terms ++ [constructor]
    «rewrites» := language.rewrites ++ [follow,ack] ++ identity}

end Mettapedia.GSLT.Compilation.ErlangOperandSendObserver
