module

public import Mettapedia.Tools.Formats.GSLT.GuestReplies
public import Mathlib.Data.List.Infix
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.Publication
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.Publication
import all Mettapedia.Tools.Formats.GSLT.GuestReplies

/-! # Incremental publication from a retained ordered query

A closed depth determines an ordered prefix of source occurrences. A
publication carries an interval of that prefix, whose start is the number
of occurrences already delivered. An interrupted table contributes no
new entries. Its actual work still belongs to the scheduling observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Resumption

open Lean (Json)
open EvaluationLocalWords (Program)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.AuthoredEvaluation (AnswerDemand)
open GuestDepth (Answer)


/-- Finishing additional depths preserves every earlier answer, including
the order and multiplicity that a finite quota has already exposed. -/
theorem expected_prefix {p : Program} {mode : String} {start : Pattern}
    (earlier later : Option (Publication.Checkpoint p mode start)) (demand : AnswerDemand)
    (advanced : Publication.nextDepth earlier ≤ Publication.nextDepth later) :
    (Publication.expected earlier demand).answers <+: (Publication.expected later demand).answers := by
  cases earlier with
  | none =>
    cases demand with
    | all => simp [Publication.expected, AnswerDemand.observe]
    | take quota => simp [Publication.expected, AnswerDemand.observe_take_answers]
  | some early =>
    cases later with
    | none => simp [Publication.nextDepth] at advanced
    | some late =>
      have depth : early.1 ≤ late.1 := by simpa [Publication.nextDepth] using advanced
      have embedded := early.2.extends late.2 depth
      cases demand with
      | all => simpa [Publication.expected, AnswerDemand.observe] using embedded
      | take quota =>
        simpa [Publication.expected, AnswerDemand.observe_take_answers] using embedded.take quota

structure Verified {p : Program} {mode : String} {start : Pattern} {demand : AnswerDemand} {limit : Nat}
    (source : Publication.Checked p mode start demand limit) (prior : List Answer) (interval : Interval) : Type where
  pending : source.report.status = .pending
  depth : Publication.nextDepth source.checkpoint = interval.depth + 1
  work : source.work = interval.work
  starts : interval.offset = prior.length
  nonempty : interval.answers ≠ []
  exact : prior ++ interval.answers = source.report.answers

/-- Check an interval against an independently checked native checkpoint.
Using the latest complete depth avoids assigning publication authority to
the partial results of the interrupted table. -/
def verifyInterval {p : Program} {mode : String} {start : Pattern} {demand : AnswerDemand} {limit : Nat}
    (source : Publication.Checked p mode start demand limit) (prior : List Answer) (wire : Json) :
    Except String (Σ interval : Interval, Verified source prior interval) := do
  let interval ← readInterval p wire
  if pending : source.report.status = .pending then
    if depth : Publication.nextDepth source.checkpoint = interval.depth + 1 then
      if work : source.work = interval.work then
        if starts : interval.offset = prior.length then
          if nonempty : interval.answers ≠ [] then
            if exact : prior ++ interval.answers = source.report.answers then
              return ⟨interval,⟨pending,depth,work,starts,nonempty,exact⟩⟩
            else throw "publication is not the next source interval"
          else throw "empty publication"
        else throw "publication offset repeats or skips an occurrence"
      else throw "publication work differs from the checked cut"
    else throw "publication depth differs from the last completed depth"
  else throw "a retained interval requires a pending ordered observation"

theorem Verified.sound_all {p : Program} {mode : String} {start : Pattern} {limit : Nat}
    {source : Publication.Checked p mode start .all limit} {prior : List Answer} {interval : Interval}
    (read : Verified source prior interval) {answer : Answer} (present : answer ∈ interval.answers) :
    Publication.Returns p mode start answer := by
  apply source.all_sound
  rw [← read.exact]
  exact List.mem_append.mpr (.inr present)

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Resumption
