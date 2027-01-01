module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangMailbox
public import Mettapedia.Languages.Erlang.ReceiveTimeout

/-! A receive with a time limit in the Erlang operational IR. The mailbox
machine looks at the messages; `recv-wait-timeout` is what it does at the end
of a scan. The first wait of a receive sets the timer to the limit, and a later
one leaves it as it is. A message that has come gives the process another look.
When the time is over the wait may end the receive, whether or not unread
messages are there: then every message stays, in the order of arrival. A
result has no timer, so the next receive begins without one.

Time is an operation of its own, asked for from outside like the delivery of a
message. When a process runs and which of the two comes first belong to the
configuration's scheduler, not to these rules. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat

namespace ErlangReceiveTimeoutAuthoring
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_tree "../../../../../../metta/gslt/module/ErlangReceiveTimeout.module" as ReceiveTimeout
#module_roundtrip ErlangReceiveTimeout
end ErlangReceiveTimeoutAuthoring

namespace ErlangReceiveTimeout

open Mettapedia.OSLF.MeTTaIL Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def language? : Option LanguageDef.Source := ErlangReceiveTimeoutAuthoring.ReceiveTimeout.language.toOption
def language : LanguageDef.Source := module_language_view% language?
theorem language_exact : language? = some language := by decide +kernel

def count : Nat → Pattern
  | 0 => ErlangMailbox.node "ErZero"
  | n + 1 => ErlangMailbox.node "ErSucc" [count n]

/-- No timer, or the time that is left. -/
def timer : Option Nat → Pattern
  | none => ErlangMailbox.node "ErTimerOff"
  | some left => ErlangMailbox.node "ErTimerLeft" [count left]

section Terms

open ErlangMailbox (node mailbox)
open Mettapedia.Languages.Erlang (Mailbox)

variable {α : Type*} (encode : α → Pattern)

/-- What a receive does at the end of a scan. -/
def wait (limit : Nat) (left : Option Nat) (box : Mailbox α) : Pattern :=
  node "ErWaitTimeout" [count limit, timer left, mailbox encode box]

/-- Unread messages are there: the process scans on. -/
def ready (left : Option Nat) (box : Mailbox α) : Pattern := node "ErTimedReady" [timer left, mailbox encode box]

/-- Nothing is unread and time is left: the process sleeps. -/
def waiting (left : Option Nat) (box : Mailbox α) : Pattern := node "ErTimedWaiting" [timer left, mailbox encode box]

/-- The receive has timed out. -/
def timedOut (box : Mailbox α) : Pattern := node "ErTimedOut" [mailbox encode box]

/-- One unit of time passes, and has passed. -/
def tick (left : Option Nat) : Pattern := node "ErTick" [timer left]
def ticked (left : Option Nat) : Pattern := node "ErTicked" [timer left]

end Terms

def provider : GeneralPremise.ProviderSnapshot := {signatures := [], rows := []}
def permissions : GeneralExecutionAdmission.Permissions :=
  {sites := .rootOnly, includeDerivedEquations := false}
def plan : GeneralExecutionAdmission.Plan :=
  GeneralExecutionAdmission.compile ⟨language, [], provider⟩ permissions

#guard language.validate.isEmpty
#guard language.rewrites.length == 24
#guard language.equations.isEmpty
#guard plan.obligations.isEmpty

end ErlangReceiveTimeout
end Mettapedia.GSLT.LanguageDef.ModuleFormat
