module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullApplicability

/-!
# Pull-based HE casts

A cast takes the first compatible **type occurrence**, and all its matching
frames. A reached subtype limit ends the cast with that diagnostic. Only
exhausting the type iterator without either event publishes the preceding
bad-type occurrences. Unavailable reads and exhausted inspection fuel are
not completed casts.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines
open Spec.Eval Spec.Eval.Completed
open HEOrderedApplicability (Inferred isTypeSearchLimit)
open HEPullApplicability (Ports)
open TypeReadSupply (Supply)

inductive Commitment (Presentation : Type := Frame) where
  | matched (actual : Atom) (first : Presentation) (remaining : List Presentation)
  | limit (diagnostic : Atom)

abbrev Decision (Presentation : Type := Frame) := DepthFirstQuery.Decision Atom (Commitment Presentation)
abbrev PlanResult (Presentation : Type := Frame) := DepthFirstQuery.Result Atom (Commitment Presentation)

inductive Task (TypeCursor MatchCursor : Type) (Presentation : Type := Frame) where
  | types (cursor : TypeCursor)
  | matches (actual : Atom) (laterTypes : TypeCursor) (cursor : MatchCursor) (reversed : List Presentation)
  | mismatch (actual : Atom)

variable {TypeCursor MatchCursor Key Reply Presentation : Type}

abbrev Inspection (TypeCursor MatchCursor Key Reply : Type) (Presentation : Type := Frame) :=
  DepthFirstQuery.Inspector (Task TypeCursor MatchCursor Presentation) Atom (Commitment Presentation) Key Reply Supply

def finishMatches (actual : Atom) (laterTypes : TypeCursor) (reversed : List Presentation) :
    DepthFirstQuery.Expansion (Task TypeCursor MatchCursor Presentation) Atom (Commitment Presentation) :=
  match reversed.reverse with
  | [] => .children [.mismatch actual, .types laterTypes]
  | first :: remaining => .accepted (.matched actual first remaining)

def inspect (ports : Ports TypeCursor MatchCursor Key Reply Presentation) (before : Presentation) (expected : Atom) :
    Inspection TypeCursor MatchCursor Key Reply Presentation := fun thread task =>
  match task with
  | .mismatch actual => .pure (.rejected actual, thread)
  | .types cursor =>
    bind (ports.pullType thread cursor) fun
      | (.endOfStream, reached) => .pure (.children [], reached)
      | (.unavailable, reached) => .pure (.unavailable, reached)
      | (.item (.failure _ diagnostic) later, reached) =>
        .pure ((if isTypeSearchLimit diagnostic then .accepted (.limit diagnostic)
          else .children [.types later]), reached)
      | (.item (.type actual) later, reached) =>
        map (fun
          | (none, next) => (.unavailable, next)
          | (some opened, next) => (.children [.matches actual later opened []], next))
          (ports.beginMatches reached before expected actual)
  | .matches actual later cursor reversed =>
    map (fun
      | (.endOfStream, reached) => (finishMatches actual later reversed, reached)
      | (.unavailable, reached) => (.unavailable, reached)
      | (.item frame more, reached) => (.children [.matches actual later more (frame :: reversed)], reached))
      (ports.pullMatch thread cursor)

def plan (ports : Ports TypeCursor MatchCursor Key Reply Presentation) (before : Presentation) (value expected : Atom)
    (fuel : Nat) (thread : Supply) : Program Key Reply (PlanResult Presentation × Supply) :=
  bind (ports.beginTypes thread before value expected) fun
    | (none, reached) => .pure (.unavailable, reached)
    | (some cursor, reached) => DepthFirstQuery.seek (inspect ports before expected) fuel reached [.types cursor]

def Selection (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (value expected : Atom) (thread : Supply) (decision : Decision Presentation) (final : Supply) : Prop :=
  ∃ cursor reached, (run store (ports.beginTypes thread before value expected)).answer = (some cursor, reached) ∧
    DepthFirstQuery.First (fun names task => (run store (inspect ports before expected names task)).answer)
      reached [.types cursor] decision final

theorem Selection.unique {store : Key → Reply} {ports : Ports TypeCursor MatchCursor Key Reply Presentation}
    {before value expected thread decision decision' final final'}
    (first : Selection store ports before value expected thread decision final)
    (second : Selection store ports before value expected thread decision' final') :
    decision = decision' ∧ final = final' := by
  obtain ⟨_, _, readFirst, searchedFirst⟩ := first
  obtain ⟨_, _, readSecond, searchedSecond⟩ := second
  have read := readFirst.symm.trans readSecond
  simp only [Prod.mk.injEq, Option.some.injEq] at read
  obtain ⟨rfl, rfl⟩ := read
  exact searchedFirst.unique searchedSecond

/-- Actual execution and its finite source observations agree in both
directions. The evidence does not require any unvisited type suffix. -/
theorem plan_exact (store : Key → Reply) (ports : Ports TypeCursor MatchCursor Key Reply Presentation)
    (before : Presentation) (value expected : Atom) (thread final : Supply) (decision : Decision Presentation) :
    (∃ fuel, (run store (plan ports before value expected fuel thread)).answer = (.decided decision, final)) ↔
    Selection store ports before value expected thread decision final := by
  constructor
  · rintro ⟨fuel, observed⟩
    simp only [plan, run_bind] at observed
    cases read : (run store (ports.beginTypes thread before value expected)).answer with
    | mk opened reached =>
      cases opened with
      | none => simp [read, run] at observed
      | some cursor =>
        exact ⟨cursor, reached, read, DepthFirstQuery.reflect store _ fuel reached _
          (by simpa only [read] using observed)⟩
  · rintro ⟨cursor, reached, read, walked⟩
    obtain ⟨fuel, computed⟩ := DepthFirstQuery.realize store _ walked
    exact ⟨fuel, by simpa only [plan, run_bind, read] using computed⟩

/-- A successful cast keeps the original annotated value. Diagnostics use
the exact incoming frame, and repeated bad types are not deduplicated. -/
def reports (value : Entry.Value) (expected : Atom) (before : Frame) : Decision → List Result
  | .selected (.matched _ first remaining) => (first :: remaining).map (value, ·)
  | .selected (.limit diagnostic) => [castResult value diagnostic before]
  | .exhausted actuals => actuals.map fun actual => castResult value (mkError value.erase (.badType expected actual)) before

#print axioms Selection.unique
#print axioms plan_exact

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCast
