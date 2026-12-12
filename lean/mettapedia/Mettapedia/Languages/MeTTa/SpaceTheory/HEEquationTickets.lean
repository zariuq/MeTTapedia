module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedLookupPort

/-! A captured equation frontier justifies its later suffixes. The
evidence is keyed by the original annotated request and the raw work
occurrences. Neither presentation equivalence nor a lookup in the reached
world is used to recover it. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationTickets

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval
open Spec.Eval.Steps (EquationWork UnifyCandidateRel)
open HEInvocationEntry (Input Mode Request)
open HECheckedLookupPort (Batch)
open HEFocused (Focus Parent)
open RecursiveTasks.Contextual (Task Continuation)
open ContextualData (valueData frameData equationWorkData valueData_injective frameData_injective equationWorkData_injective)

abbrev Evidence (input : Input) (work : List EquationWork) : Prop :=
  ∀ job ∈ work, UnifyCandidateRel input.value.erase (Entry.Value.ofAtom job.pattern).erase
    input.frame.bindings job.bindings

structure Ticket where
  input : Input
  work : List EquationWork
  evidence : Evidence input work

def capture {space : Space} {input : Input} {mode : Mode} (batch : Batch space input mode) : Ticket :=
  ⟨input, batch.val, fun _ present => CheckedAnnotatedUnification.frontier_candidate batch.property present⟩

protected def key (input : Input) : Atom × Atom := (valueData input.value, frameData input.frame)
open Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationTickets (key)

private theorem key_equal {first second : Input} (same : key first = key second) :
    first.value = second.value ∧ first.frame = second.frame :=
  ⟨valueData_injective (congrArg Prod.fst same), frameData_injective (congrArg Prod.snd same)⟩

protected local instance : DecidableEq EquationWork :=
  fun first second => decidable_of_iff (equationWorkData first = equationWorkData second)
    ⟨fun same => equationWorkData_injective same, congrArg equationWorkData⟩

abbrev Book := List Ticket

def Ticket.matches (saved : Ticket) (input : Input) (work : List EquationWork) : Prop :=
  key input = key saved.input ∧ work <:+ saved.work

protected instance (saved : Ticket) (input : Input) (work : List EquationWork) :
    Decidable (saved.matches input work) := by unfold Ticket.matches; infer_instance

theorem Ticket.authority {saved : Ticket} {input : Input} {work : List EquationWork}
    (matching : saved.matches input work) : Evidence input work := by
  obtain ⟨sameValue, sameFrame⟩ := key_equal matching.1
  intro job pending
  rw [sameValue, sameFrame]
  exact saved.evidence job (matching.2.subset pending)

/-- An empty retry has no captured premise to justify. A nonempty retry
must be an actual suffix of a matching stored frontier. -/
def recover (book : Book) (input : Input) (work : List EquationWork) :
    Option (PLift (Evidence input work)) :=
  match work with
  | [] => some ⟨fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | first :: rest => book.findSome? fun saved =>
      if found : saved.matches input (first :: rest) then some ⟨saved.authority found⟩ else none

theorem recover_nonempty_iff (book : Book) (input : Input) (first : EquationWork) (rest : List EquationWork) :
    (recover book input (first :: rest)).isSome = true ↔ ∃ saved ∈ book, saved.matches input (first :: rest) := by
  induction book with
  | nil => simp [recover]
  | cons saved older ih =>
    by_cases found : saved.matches input (first :: rest)
    · exact ⟨fun _ => ⟨saved, List.mem_cons_self, found⟩, fun _ => by simp [recover, found]⟩
    · rw [recover, List.findSome?_cons, dif_neg found]
      change (recover older input (first :: rest)).isSome = true ↔ _
      simp [ih, List.mem_cons, found]

theorem recover_captured {space : Space} {input : Input} {mode : Mode}
    (batch : Batch space input mode) (book : Book) {work : List EquationWork} (suffix : work <:+ batch.val) :
    (recover (capture batch :: book) input work).isSome = true := by
  cases work with
  | nil => rfl
  | cons first rest => exact (recover_nonempty_iff _ _ _ _).mpr ⟨capture batch, List.mem_cons_self, rfl, suffix⟩

theorem recover_of_suffix {old new : Book} (preserved : old ⊆ new) {input : Input}
    {first rest : List EquationWork} (kept : rest <:+ first)
    (available : (recover old input first).isSome = true) :
    (recover new input rest).isSome = true := by
  cases rest with
  | nil => rfl
  | cons head tail =>
    cases first with
    | nil => have no := kept.length_le; simp at no
    | cons original remaining =>
      obtain ⟨ticket, stored, matchesOld⟩ := (recover_nonempty_iff ..).mp available
      exact (recover_nonempty_iff ..).mpr ⟨ticket, preserved stored, matchesOld.1, kept.trans matchesOld.2⟩

abbrev Retry := Input × List EquationWork

def awaiting (task : Task) : List Retry :=
  match Request.recognize task with
  | some (.retained input _ (first :: rest)) => [(input, first :: rest)]
  | _ => []

def savedTasks (stack : List Continuation) : List Retry :=
  stack.flatMap fun continuation => match continuation with
    | .append task => awaiting task
    | _ => []

/-- Only an active retry or a saved continuation that resumes one can
make a nonempty retry request. Suspended parents are included. -/
def retained {Context World : Type} (focused : Focus Context World) : List Retry :=
  (match focused.leaf with | .work task => awaiting task | .returning _ => []) ++
    savedTasks focused.stack ++ focused.parents.flatMap (fun parent => savedTasks parent.stack)

theorem retained_active {Context World : Type} {state : Focus Context World} {input : Input} {expected : Option Atom}
    {first : EquationWork} {rest : List EquationWork}
    (active : state.leaf = .work (Request.retained input expected (first :: rest)).task) :
    (input, first :: rest) ∈ retained state := by
  simp [retained, active, awaiting]

def sweep (book : Book) (retained : List Retry) : Book :=
  book.filter fun ticket => retained.any (fun (input, work) => decide (ticket.matches input work))

theorem sweep_preserves (book : Book) (queries : List Retry) {input : Input}
    {work : List EquationWork} (live : (input, work) ∈ queries) :
    recover (sweep book queries) input work = recover book input work := by
  cases work with
  | nil => rfl
  | cons first rest =>
    have enough : (recover (sweep book queries) input (first :: rest)).isSome = true ↔
        (recover book input (first :: rest)).isSome = true := by
      rw [recover_nonempty_iff, recover_nonempty_iff]
      constructor
      · rintro ⟨ticket, kept, valid⟩
        exact ⟨ticket, (List.mem_filter.mp kept).1, valid⟩
      · rintro ⟨ticket, present, valid⟩
        have keeps : queries.any (fun (q, work) => decide (ticket.matches q work)) = true :=
          List.any_eq_true.mpr ⟨(input, first :: rest), live, decide_eq_true valid⟩
        exact ⟨ticket, List.mem_filter.mpr ⟨present, keeps⟩, valid⟩
    cases left : recover (sweep book queries) input (first :: rest) with
    | none =>
      cases right : recover book input (first :: rest) <;> simp_all
    | some found =>
      cases right : recover book input (first :: rest) with
      | none => simp_all
      | some original =>
        have same : found = original := by cases found; cases original; rfl
        rw [same]

@[simp] theorem sweep_closed (book : Book) : sweep book [] = [] := by simp [sweep]

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationTickets
