import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Runtime
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.BagMemberCommunication

/-! # Direct ρ reactions versus replay on the compiled soup

The heating schedules below select occurrences of the actual compiled rules.
Each returned snapshot is the result of a checked Transform firing. The
comparison on the other side uses direct bag-member selection and performs
no heating. Both keep multiplicity until we compare value classes. -/

set_option autoImplicit false

namespace RhoCompiledTraceCheck

open Mettapedia.OSLF.Binding (weaken)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open BagMemberCommunication (par)
open LexCanonical (lexCanon sortLex)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
open Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay

private def bag (ts : List Proc) : Proc := bagT (ts.foldr pconsT pnilT)
private def payload : Proc := outputT nameZero zeroT
private def gate := quoteT payload
private def marker : Proc := outputT (quoteT (outputT gate zeroT)) zeroT
private def receive : Proc := inputT nameZero twinVar
private def send : Proc := outputT nameZero payload
private def wait : Proc := inputT gate (weaken (weaken (bag [receive,send])))
private def quote : Proc := outputT (quoteT (bag [receive,send])) zeroT

private structure Cursor where
  snapshot : Snapshot
  next : Nat

private def Cursor.init (p : Proc) : Cursor := ⟨Snapshot.initial p, 1⟩

private def Cursor.live (c : Cursor) : List (Nat × Proc) :=
  (List.range c.next).filterMap fun o => (c.snapshot.lookup o).map ((o, ·))

private def Cursor.process (c : Cursor) : Pattern := par (c.live.map (read ∘ Prod.snd))
private def Cursor.ids (c : Cursor) : List Nat := c.live.map Prod.fst

private structure Event where
  kind : Kind
  taken : List Nat
  made : List Nat
  deriving DecidableEq, Repr

private def Cursor.apply (c : Cursor) (e : Edit) : Option (Event × Cursor) :=
  (e.check c.snapshot).map fun step =>
    let p := step.proposal
    let next := p.made.foldl (fun n o => max n (o+1)) c.next
    (⟨p.kind,p.taken,p.made⟩, ⟨step.publication.result,next⟩)

private def Cursor.admin (c : Cursor) (reverse : Bool) : Option (Event × Cursor) :=
  let ids := if reverse then c.ids.reverse else c.ids
  ids.findSome? fun o =>
    c.apply (.heat o c.next (c.next+1)) <|> c.apply (.clearBag o) <|> c.apply (.clearUnit o)

private def must (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def heatFully (label : String) (reverse : Bool) (source : Pattern) :
    Nat → Cursor → Except String (List Event × Cursor)
  | fuel, c =>
    if c.ids.length != c.snapshot.state.present.card then .error s!"{label}: missing physical occurrence"
    else match c.admin reverse, fuel with
      | none, 0 =>
        if c.live.all (fun (_,p) => spine p == 0) then .ok ([],c)
        else .error s!"{label}: heating stopped before reaching primes"
      | none, _+1 => .error s!"{label}: heating stopped early"
      | some _, 0 => .error s!"{label}: more heating than the spine accounts for"
      | some (event,next), fuel+1 =>
        if event.kind == .comm || lexCanon next.process != source then .error s!"{label}: non-silent heating"
        else if event.taken.any (fun o => (next.snapshot.lookup o).isSome) then
          .error s!"{label}: retired occurrence is live"
        else (heatFully label reverse source fuel next).map fun (trace,ready) => (event::trace,ready)

private def direct (p : Pattern) : List Pattern :=
  (BagMemberCommunication.outcomes (Canonical.bagContents [lexCanon p])).map (lexCanon ∘ par)

private def Cursor.communications (c : Cursor) : List (Event × Cursor) :=
  c.ids.flatMap fun i => c.ids.filterMap fun j => c.apply (.comm i j c.next)

private def examples : List (String × Proc × Nat) :=
  [⟨"duplicates", bag [bag [receive,send], zeroT, bag [send,marker]], 2⟩,
   ⟨"next-binder", bag [bag [inputT nameZero Runtime.nestedBody,send], outputT gate zeroT,marker], 1⟩,
   ⟨"waiting", bag [bag [wait], outputT nameZero zeroT,zeroT], 0⟩,
   ⟨"quotation", bag [bag [quote], marker,zeroT], 0⟩,
   ⟨"equivalent-channel", bag [inputT nameDropZero twinVar, bag [send,marker]], 1⟩,
   ⟨"different-channel", bag [inputT gate twinVar, bag [send,marker]], 0⟩]

private def checkExample (label : String) (p : Proc) (count : Nat) : IO Unit := do
  must (decide (Closed p)) s!"{label}: outside the closed source domain"
  let expected := sortLex (direct (read p))
  must (expected.length == count) s!"{label}: unexpected direct participant count"
  let entry := Cursor.init p
  must (entry.communications.isEmpty) s!"{label}: matched through a bag without heating"
  must ((entry.apply (.heat 0 1 1)).isNone && (entry.apply (.heat 0 0 1)).isNone)
    s!"{label}: published a repeated or occupied identity"
  let mut traces := []
  for backwards in [false,true] do
    match heatFully label backwards (lexCanon (read p)) (spine p) entry with
    | .error msg => throw (IO.userError msg)
    | .ok (trace,ready) =>
      traces := trace :: traces
      let answers := ready.communications
      must (answers.length == count && decide (answers.map (·.1.taken)).Nodup)
        s!"{label}: lost or duplicated a participant pair"
      must (sortLex (answers.map fun (_,r) => lexCanon r.process) == expected)
        s!"{label}: compiled result disagrees with direct reaction"
      for (event,after) in answers do
        let [i,j] := event.taken | throw (IO.userError s!"{label}: wrong communication footprint")
        must (event.kind == .comm && event.made == [ready.next] &&
          after.ids.length + 1 == ready.ids.length &&
          (after.apply (.comm i j after.next)).isNone) s!"{label}: wrong retirement or birth"
        if label == "next-binder" then
          match heatFully label backwards (lexCanon after.process) ((after.live.map (spine ∘ Prod.snd)).sum) after with
          | .error msg => throw (IO.userError msg)
          | .ok (_,ready₂) =>
            must (sortLex (ready₂.communications.map fun (_,r) => lexCanon r.process) ==
              sortLex (direct after.process) && ready₂.communications.length == 1)
              "next-binder: second communication used the wrong variable"
      must (ready.ids.all fun o => (ready.apply (.heat o ready.next (ready.next+1))).isNone)
        s!"{label}: heating confused a prime with an equal singleton bag"
  if label == "duplicates" then
    must (traces[0]? != traces[1]?) "the two heating orders were not exercised"
  IO.println s!"{label}: {spine p} silent firings per schedule; {count} participant pairs"

private def locate (c : Cursor) (p : Proc) : IO Nat :=
  match c.live.filter (fun (_,q) => read q == read p) with
  | [(o,_)] => pure o
  | _ => throw (IO.userError "expected exactly one occurrence of the designated participant")

private def performBoth (c : Cursor) (one two : Edit) : Option Cursor := do
  let (_,t) ← c.apply one
  (t.apply two).map Prod.snd

private def early : IO Unit := do
  let p := bag [receive,send,bag [marker,zeroT]]
  let entry := Cursor.init p
  let some (_,one) := entry.apply (.heat 0 1 2) | throw (IO.userError "early: first heat refused")
  let some (_,two) := one.apply (.heat 2 3 4) | throw (IO.userError "early: second heat refused")
  let some (event,next) := two.apply (.comm 1 3 5) | throw (IO.userError "early: ready pair refused")
  must (event.taken == [1,3] && (two.admin false).isSome && (next.admin false).isSome &&
    (next.snapshot.lookup 4).map read == (two.snapshot.lookup 4).map read &&
    (two.snapshot.lookup 4).isSome) "early: communication changed an unheated peer"
  must (direct (read p) == [lexCanon next.process] &&
    lexCanon one.process != lexCanon next.process) "early: value or one-step cutoff disagrees"
  IO.println "early: selected communication left the unheated remainder in place"

private def round : IO Unit := do
  let discard : Proc := inputT nameZero zeroT
  let emptySend : Proc := outputT nameZero zeroT
  let p := bag [bag [receive,send],marker,bag [discard,emptySend]]
  let .ok (_,ready) := heatFully "round" false (lexCanon (read p)) (spine p) (.init p)
    | throw (IO.userError "round: cannot heat the selected process")
  let i ← locate ready receive
  let j ← locate ready send
  let k ← locate ready discard
  let l ← locate ready emptySend
  let m ← locate ready marker
  let a := Edit.comm i j ready.next
  let b := Edit.comm k l (ready.next+1)
  let some left := performBoth ready a b | throw (IO.userError "round: first order refused")
  let some right := performBoth ready b a | throw (IO.userError "round: second order refused")
  let some forwarded := BagMemberCommunication.firePair [read send,read receive]
    | throw (IO.userError "round: direct forwarding refused")
  let some discarded := BagMemberCommunication.firePair [read emptySend,read discard]
    | throw (IO.userError "round: direct discard refused")
  let picture := fun (c : Cursor) => c.live.map fun (o,t) => (o,read t)
  must (picture left == picture right &&
    picture left == [(m,read marker),(ready.next,forwarded),(ready.next+1,discarded)])
    "independent partners did not preserve the same residue and identifiers"
  let some crossed := performBoth ready (.comm i l ready.next) (.comm k j (ready.next+1))
    | throw (IO.userError "round: crossed partners refused")
  must (lexCanon left.process == lexCanon (read (bag [marker,payload])) &&
    lexCanon crossed.process == lexCanon (read marker) &&
    lexCanon left.process != lexCanon crossed.process) "re-pairing incorrectly treated as interchange"
  IO.println "round: swapping fixed partners preserves results and residue; re-pairing changes the result"

def main : IO Unit := do
  for (label,p,count) in examples do
    checkExample label p count
  early
  round

end RhoCompiledTraceCheck

def main : IO Unit := RhoCompiledTraceCheck.main
