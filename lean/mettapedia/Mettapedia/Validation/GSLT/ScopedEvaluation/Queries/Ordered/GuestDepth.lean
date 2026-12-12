module

public import Mettapedia.Tools.Formats.GSLT.GuestReplies
public import Mettapedia.GSLT.Compilation.EvaluationLocalMeteredEnumeration
public import Mettapedia.Data.List.OptionMapMReflection
import all Mettapedia.Tools.Formats.GSLT.GuestReplies

/-! # Checking a native guest wave

The source wave follows the selected constructor word at a finite guest
allowance. The wire exposes each paid contraction and the next redex of
a guest cut. A cut at a root identifies the redex without choosing among
its unpaid candidates. Closed packets must supply every projected reply.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth

open Mettapedia.Tools.Formats.GSLT

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map lowerBVars? lowerBVars?_liftBVars)
open Control.LocalStrategy (Config Path)
open Control.LocalStrategy.Budget (Run)
open EvaluationLocalMeteredCalls (Outcome enumerate refocused_branching_iff cut_iff_longer_path)
open EvaluationLocalWords (Program)
open EvaluationLocalWords.Beta (Names)

def Permitted (p : Program) (fuel : Nat) (mode : String) (start : Pattern) (reply : Reply) : Prop :=
  ∃ (outcome : Outcome Pattern Witness),
    Run p.interface fuel (.search (.eval (kind := mode) start .nil)) outcome.1 outcome.2 ∧
      project p fuel outcome = some reply

protected def reference (p : Program) (fuel : Nat) (mode : String) (start : Pattern) :
    EvaluationLocalMeteredCalls.Wave p.interface fuel mode start (p.interface.word mode start) :=
  let language := p.interface
  enumerate language sizeOf (EvaluationLocalWords.Readback.field_smaller p)
    fuel mode start (language.word mode start)
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (reference)

protected theorem permitted_iff {p : Program} {fuel : Nat} {mode : String} {start : Pattern}
    {expected : List Reply} (found : (reference p fuel mode start).replies.mapM (project p fuel) = some expected)
    (reply : Reply) : reply ∈ expected ↔ Permitted p fuel mode start reply := by
  rw [Mettapedia.Data.List.mem_option_mapM found]
  simp only [Permitted, (reference p fuel mode start).exact, refocused_branching_iff]
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth (permitted_iff)

structure Checked (p : Program) (fuel : Nat) (mode : String) (start : Pattern) (limit : Nat) where
  packet : Packet
  workFits : packet.work ≤ limit
  workCut : packet.closed = false → packet.work = limit
  distinct : packet.replies.Nodup
  sound : ∀ reply ∈ packet.replies, Permitted p fuel mode start reply
  total : ∀ outcome : Outcome Pattern Witness,
    Run p.interface fuel (.search (.eval (kind := mode) start .nil)) outcome.1 outcome.2 →
      ∃ reply, project p fuel outcome = some reply
  complete : packet.closed = true → ∀ reply, Permitted p fuel mode start reply → reply ∈ packet.replies

theorem Checked.reply_iff {p fuel mode start limit} (checked : Checked p fuel mode start limit)
    (closed : checked.packet.closed = true) (reply : Reply) :
    reply ∈ checked.packet.replies ↔ Permitted p fuel mode start reply :=
  ⟨checked.sound reply, checked.complete closed reply⟩

/-- Complete checks agree on occurrences even when native discovery
order or the work allowance differs. -/
theorem Checked.perm_of_closed {p fuel mode start first second}
    (left : Checked p fuel mode start first) (right : Checked p fuel mode start second)
    (leftClosed : left.packet.closed = true) (rightClosed : right.packet.closed = true) :
    left.packet.replies.Perm right.packet.replies :=
  (List.perm_ext_iff_of_nodup left.distinct right.distinct).mpr fun reply =>
    (left.reply_iff leftClosed reply).trans (right.reply_iff rightClosed reply).symm

/-- A completed wave records a guest cut exactly when a source path can
take a further contraction after spending the guest allowance. -/
theorem Checked.guest_cut_iff {p fuel mode start limit} (checked : Checked p fuel mode start limit)
    (closed : checked.packet.closed = true) :
    (∃ reply ∈ checked.packet.replies, reply.pending = true) ↔
      ∃ (history : List Witness) (target : Config Pattern String String Witness mode),
        fuel < history.length ∧ Path p.interface (.search (.eval (kind := mode) start .nil)) history target := by
  rw [← cut_iff_longer_path p.interface fuel mode start]
  constructor
  · rintro ⟨reply,present,pending⟩
    obtain ⟨outcome,ran,written⟩ := checked.sound reply present
    obtain ⟨redex,candidate,cut⟩ := (projected_cut written).mp pending
    rw [cut] at ran
    exact ⟨outcome.1,redex,candidate,refocused_branching_iff.mpr ran⟩
  · rintro ⟨history,redex,candidate,path⟩
    let outcome : Outcome Pattern Witness := (history,.pending redex candidate)
    have ran : Run p.interface fuel (.search (.eval (kind := mode) start .nil)) outcome.1 outcome.2 :=
      refocused_branching_iff.mp path
    obtain ⟨reply,written⟩ := checked.total outcome ran
    exact ⟨reply,checked.complete closed reply ⟨outcome,ran,written⟩,
      (projected_cut written).mpr ⟨redex,candidate,rfl⟩⟩

/-- Certify the guest observations from an independently enumerated wave.
Equality is on proof-bearing projected replies. At an unpaid root the
projection keeps the redex and erases the unchosen candidate. -/
def verifyPacket (p : Program) (fuel : Nat) (mode : String) (start : Pattern) (limit : Nat) (packet : Packet) :
    Except String {checked : Checked p fuel mode start limit // checked.packet = packet} := do
  unless (p.catalogue.lookup mode).isSome do throw s!"unknown selected strategy {mode}"
  if workFits : packet.work ≤ limit then
    if workCut : packet.closed = false → packet.work = limit then
      if distinct : packet.replies.Nodup then
        match projected : (reference p fuel mode start).replies.mapM (project p fuel) with
        | none => throw "the source history falls outside the private proof codec"
        | some expected =>
          if supported : ∀ reply ∈ packet.replies, reply ∈ expected then
            if covered : packet.closed = true → ∀ reply ∈ expected, reply ∈ packet.replies then
              return ⟨⟨packet, workFits, workCut, distinct,
                fun reply seen => (permitted_iff projected reply).mp (supported reply seen),
                fun outcome ran => List.exists_mapM_eq_some_iff.mp ⟨expected,projected⟩ outcome
                  ((reference p fuel mode start).exact _ |>.mpr (refocused_branching_iff.mpr ran)),
                fun closed reply allowed => covered closed reply ((permitted_iff projected reply).mpr allowed)⟩, rfl⟩
            else throw "closed private wave omits a source reply"
          else throw "private wave published a reply absent from the source"
      else throw "private wave repeated a projected occurrence"
    else throw "pending private wave reports an inconsistent work cut"
  else throw "private wave exceeds its declared native allowance"

def verify (p : Program) (fuel : Nat) (mode : String) (start : Pattern) (limit : Nat) (wire : Json) :
    Except String (Checked p fuel mode start limit) := do
  return (← verifyPacket p fuel mode start limit (← readWire p wire)).val

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.GuestDepth
