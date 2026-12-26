module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.GoldOSLF
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.GoldOSLF

/-! The authored operations of a receive with a time limit are asked about
through the operational OSLF front door. Whether a wait may end the receive is
the independent model's answer (`Example.mayTimeOut_later`,
`Example.mayTimeOut_first`): `Awake` for a process that has slept, `first` for
the wait that starts the timer. The wrong outcomes lose a message or start the
clock again. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout.Controls

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.Languages.Erlang
open ErlangMailbox (atom)

def reached (target source : Pattern) : Option Bool :=
  GoldOSLF.verdict (GoldOSLF.ask language provider 2 20 (GoldOSLF.reaches target) source)

/-- A wait: `skipped` was looked at and refused, `front` and then `rear` are unread. After a scan to the end
`front` is empty and `rear` has come since. -/
structure Example where
  name : String
  limit : Nat
  left : Option Nat
  skipped : List String
  front : List String
  rear : List String

namespace Example

variable (sample : Example)

def unread : List String := sample.front ++ sample.rear
def box : Mailbox String := ⟨sample.skipped.reverse, sample.front, sample.rear.reverse⟩
def source : Pattern := wait atom sample.limit sample.left sample.box

/-- The time that is left once this wait has run. -/
def now : Nat := sample.left.getD sample.limit

/-- The time may end the receive when it is over and the clock was running, or when a first wait finds
nothing unread and the limit is zero. -/
def mayTimeOut : Bool := sample.now = 0 && (sample.left.isSome || sample.unread.isEmpty)
def mayLook : Bool := !sample.unread.isEmpty
def maySleep : Bool := sample.unread.isEmpty && sample.now != 0

/-- After a timeout every message is there in the order of arrival. -/
def after : Mailbox String := ⟨[], sample.skipped ++ sample.front, sample.rear.reverse⟩

def verdicts : List (Option Bool × Bool) := [
  (reached (timedOut atom sample.after) sample.source, sample.mayTimeOut),
  (reached (ready atom sample.left sample.box) sample.source, sample.mayLook),
  (reached (waiting atom (some sample.now) sample.box) sample.source, sample.maySleep),
  -- never: a timeout that loses what was skipped or what is unread, or a clock that begins again or stops
  (reached (timedOut atom ⟨[], sample.front, sample.rear.reverse⟩) sample.source,
    sample.mayTimeOut && sample.skipped.isEmpty),
  (reached (timedOut atom ⟨[], sample.skipped, []⟩) sample.source, sample.mayTimeOut && sample.unread.isEmpty),
  (reached (waiting atom (some (sample.now + 1)) sample.box) sample.source, false),
  (reached (ready atom none sample.box) sample.source, sample.mayLook && sample.left.isNone)]

/-- After the first wait: exactly the timeouts that the model permits to a process that runs again. -/
theorem mayTimeOut_later {n : Nat} (running : sample.left = some n) (select : String → Option String) :
    sample.mayTimeOut = true ↔ ReceiveTimeout.Awake select ⟨sample.skipped ++ sample.unread, n⟩
      (.timedOut (sample.skipped ++ sample.unread)) := by
  simp [mayTimeOut, now, running, ReceiveTimeout.decides_timedOut]

/-- At the first wait, with nothing unread and every message refused: exactly the model's first look. -/
theorem mayTimeOut_first (start : sample.left = none) (nothing : sample.unread = []) :
    sample.mayTimeOut = true ↔ ReceiveTimeout.first (fun _ => (none : Option String)) sample.limit sample.skipped =
      .inl (.timedOut sample.skipped) := by
  have refused : Mailbox.selectFirst (fun _ => (none : Option String)) sample.skipped = none :=
    (Mailbox.selectFirst_none_iff _ _).mpr fun _ _ => rfl
  cases limit : sample.limit <;> simp [mayTimeOut, now, start, nothing, ReceiveTimeout.first, refused, limit]

end Example

def examples : List Example := [
  ⟨"zero-first-wait", 0, none, ["a", "b"], [], []⟩,
  ⟨"zero-first-wait-unread", 0, none, ["a"], [], ["b"]⟩,
  ⟨"first-wait-starts-the-clock", 2, none, ["a"], [], []⟩,
  ⟨"first-wait-unread", 2, none, ["a"], [], ["b", "c"]⟩,
  ⟨"later-wait-keeps-the-clock", 2, some 1, ["a"], [], []⟩,
  ⟨"message-before-the-end", 2, some 1, ["a"], [], ["b"]⟩,
  ⟨"message-in-front-before-the-end", 2, some 1, ["a"], ["b"], ["c"]⟩,
  ⟨"time-over-nothing-unread", 2, some 0, ["a", "b"], [], []⟩,
  ⟨"time-over-and-a-message", 2, some 0, ["a", "b"], [], ["c", "d"]⟩,
  ⟨"time-over-and-a-message-in-front", 2, some 0, ["a"], ["b"], ["c"]⟩]

def verdicts : List (String × List (Option Bool × Bool)) :=
  examples.map fun sample => (sample.name, sample.verdicts)

#eval verdicts
#guard verdicts.length == 10
#guard verdicts.all fun entry => entry.2.all fun verdict => verdict.1 == some verdict.2

def tickVerdicts : List (Option Bool × Bool) := [
  (reached (ticked (some 1)) (tick (some 2)), true), (reached (ticked (some 2)) (tick (some 2)), false),
  (reached (ticked (some 0)) (tick (some 2)), false), (reached (ticked (some 0)) (tick (some 0)), true),
  (reached (ticked none) (tick none), true)]
#guard tickVerdicts.all fun verdict => verdict.1 == some verdict.2

/-- A process that sleeps has no step of its own, and neither has a receive that has timed out. -/
def stillVerdicts : List (Option Bool) :=
  [waiting atom (some 1) ⟨["a"], [], []⟩, timedOut atom ⟨[], ["a"], []⟩,
    ready atom (some 1) ⟨["a"], ["b"], []⟩].map fun source =>
    GoldOSLF.verdict (GoldOSLF.ask language provider 2 4 (.possibly .any .top) source)
#guard stillVerdicts.all (· == some false)

/- With no search rounds the question stays open; it is not refuted. -/
def exhausted : Option Bool := GoldOSLF.verdict
  (GoldOSLF.ask language provider 2 0 (GoldOSLF.reaches (timedOut atom ⟨[], ["a"], []⟩))
    (wait atom 0 none ⟨["a"], [], []⟩))
#guard exhausted == none

end Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout.Controls
