module

import Mettapedia.GSLT.Compilation.Hosting.Soup.BagAddresses
meta import Mettapedia.GSLT.Compilation.Hosting.Soup.BagAddresses

/-!
# Occurrence-sensitive runs of checked mrho terms

Each test starts with written tokens and a candidate grammar tree. The
first number in a communication selects the receiver and the second
number selects the sender.
-/

namespace Mettapedia.Validation.MeTTaIL.RhoCommunications

open Mettapedia.GSLT.Readers.Rho.Record
open Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

def duplicate : RProc :=
  .par (.cons (.recv at0 "x" (.drop (.var "x")))
    (.cons (.send at0 .nil) (.cons (.send at0 .nil) .nil)))

def tryReplay (p : RProc) (es : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  ((beginItem p.toks (.node "item_proc" [p.tree])).bind fun s => replay s es).map
    fun t => t.val.communications

def output0 := RProc.send at0 .nil
def pipeline := RProc.par (.cons (.recv at0 "x" (.drop (.var "x")))
  (.cons (.send at0 output0) (.cons (.recv at0 "y" .nil) .nil)))
def alternate := RProc.par (.cons (.recv (.quote (.drop at0)) "x" (.drop (.var "x")))
  (.cons output0 .nil))
def unequal := RProc.par (.cons (.recv (.quote output0) "x" (.drop (.var "x")))
  (.cons output0 .nil))

def observe (p : RProc) (es : List (ℕ × ℕ)) :=
  ((beginItem p.toks (.node "item_proc" [p.tree])).bind fun s => replay s es).map
    fun t => (t.val.state.present.sort (· ≤ ·)).map fun o => read (t.val.value o)

def sameChannel := RProc.par (.cons (.recv at0 "x" (.send (.var "x") (.drop (.var "x"))))
  (.cons (.send at0 output0) .nil))

def shadow := RProc.par (.cons (.recv at0 "x" (.recv at0 "x" (.drop (.var "x"))))
  (.cons (.send at0 output0) (.cons output0 .nil)))

def outer := RProc.par (.cons (.recv at0 "x" (.recv at0 "y" (.drop (.var "x"))))
  (.cons (.send at0 output0) (.cons output0 .nil)))

-- The same message has two occurrences. Both choices leave a single
-- inactive output. The consumed receiver cannot serve a second time.
#guard tryReplay coreComm [] == some [(3,1)]
#guard tryReplay duplicate [] == some [(1,3),(1,5)]
#guard observe duplicate [(1,3)] == some [output0.resolve []]
#guard observe duplicate [(1,5)] == some [output0.resolve []]
#guard (tryReplay duplicate [(1,3),(1,5)]).isNone
#guard (tryReplay duplicate [(3,1)]).isNone
#guard (tryReplay duplicate [(1,1)]).isNone

-- Both uses of the received value agree. Only one order makes another
-- communication possible. A literal drop stays inert.
#guard observe sameChannel [(1,3)] == some [(RProc.send (.quote output0) output0).resolve []]
#guard tryReplay pipeline [] == some [(1,3),(5,3)]
#guard tryReplay pipeline [(1,3)] == some [(5,6)]
#guard tryReplay pipeline [(5,3)] == some []
#guard observe pipeline [(1,3),(5,6)] == some []
#guard observe (.drop (.quote output0)) [] == some [(RProc.drop (.quote output0)).resolve []]

-- Quotation seals, nested binders shadow, and equality of channels can
-- use the quote-drop equation without activating a literal drop.
#guard (tryReplay (.recv at0 "x" (.send (.quote (.drop (.var "x"))) .nil)) []).isNone
#guard observe shadow [(1,3),(6,5)] == some []
#guard observe outer [(1,3),(6,5)] == some [output0.resolve []]
#guard tryReplay alternate [] == some [(1,3)]
#guard tryReplay unequal [] == some []
#guard (beginItem coreComm.toks (.node "item_proc" [duplicate.tree])).isNone

open Mettapedia.GSLT.Compilation.Hosting.Soup.BagAddresses

-- The two physical choices have four framed addresses. At the root
-- the second digit is relative to the bag after selecting the receiver.
-- At the tight cut the second member is forced, so it has no digit.
def framedExample : Bool :=
  match beginItem duplicate.toks (.node "item_proc" [duplicate.tree]) with
  | none => false
  | some x =>
    let rows := framed x
    let expected : Finset Address :=
      {⟨none,[0,0]⟩,⟨none,[0,1]⟩,⟨some [1,3],[0]⟩,⟨some [1,5],[0]⟩}
    decide (rows = expected) &&
      (commitAt x ⟨some [1,5],[0]⟩).isSome &&
      (commitAt x ⟨some [1,5],[0,0]⟩).isNone &&
      (commitAt x ⟨some [1,3,5],[0,0]⟩).isNone &&
      (commitAt x ⟨some [1,1],[0]⟩).isNone &&
      (commitAt x ⟨some [3,1],[0]⟩).isNone &&
      (commitAt x ⟨some [1,9],[0]⟩).isNone &&
      (commitAt x ⟨none,[1,0]⟩).isNone

#guard framedExample

-- Three active ports and two other occurrences. The chosen order
-- here differs from the order on identifiers.
#guard (addresses {2,3,4,8,11} [11,3,2]).card == 4
#guard decode {2,3,4,8,11} 3 ⟨some [2,3,11],[2,1]⟩ == some [11,3,2]
#guard decode {2,3,4,8,11} 3 ⟨some [2,3,11],[2,2]⟩ == none

-- An outer pair selected from three positions consumes two digits.
-- Inside the first member a second bag requires one further digit.
private def nested (pool ds : List ℕ) := do
  let (outerPorts,rest) ← consume 2 pool ds
  let innerPorts ← select 2 [0,1] rest
  return (outerPorts,innerPorts)

#guard nested [0,1,2] [0,0,0] == some ([0,1],[0,1])
#guard nested [0,1] [0,0] == some ([0,1],[0,1])
#guard nested [0,1,2] [0,0,1] == some ([0,1],[1,0])
#guard nested [0,1,2] [0,0] == none
#guard nested [0,1] [0,0,0] == none

end Mettapedia.Validation.MeTTaIL.RhoCommunications
