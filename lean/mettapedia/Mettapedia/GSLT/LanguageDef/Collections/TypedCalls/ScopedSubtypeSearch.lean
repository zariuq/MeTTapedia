module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReads
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Demanded subtype search

The ordered round semantics groups discoveries against a fixed prefix.
A reached round reads every parent on that frontier before presenting
its new types. A consumer can stop within a presented batch without
starting another round. The semantic depth limit is tested after probing
the next round: a stable frontier at the limit is complete, not an error.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open RetainedTypePayloads (ExternalView)
open TypeReadSupply (Supply remember)
open SubtypeClosureRounds (Comparisons)

abbrev Key := Supply × Atom
abbrev Reply := List Atom × Supply

def sourceRead (external : ExternalView) (rows : List Atom) (fresh : String) : Key → Reply :=
  fun (supply, input) => ScopedSubtypeReads.query external rows fresh input supply

def discover (comparison : Comparisons) (before : SubtypeClosureRounds.State) :
    List (SubtypeClosureRounds.Entry × Nat) → Supply →
      Program Key Reply (List SubtypeClosureRounds.Entry × Supply)
  | [], supply => .pure ([], supply)
  | (entry, index) :: rest, supply =>
    if entry.error then discover comparison before rest supply else
      .read (supply, entry.type_) fun answer =>
        let accepted := (answer.1.filter (SubtypeClosureRounds.accept comparison before index)).map
          (fun type_ => (⟨type_, some index, false⟩ : SubtypeClosureRounds.Entry))
        map (fun later => (accepted ++ later.1, later.2)) (discover comparison before rest answer.2)

theorem discover_exact (external : ExternalView) (rows : List Atom) (fresh : String)
    (alpha : Atom → Atom → Bool) (before : SubtypeClosureRounds.State)
    (frontier : List (SubtypeClosureRounds.Entry × Nat)) (supply : Supply) :
    (run (sourceRead external rows fresh) (discover (.structural alpha) before frontier supply)).answer =
      ScopedSubtypeReads.discoveries external rows fresh alpha before frontier supply := by
  induction frontier generalizing supply with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨entry, index⟩
    simp only [discover, ScopedSubtypeReads.discoveries]
    split
    · exact ih supply
    · simp only [run, run_map, sourceRead, ih]

def frontier (before : SubtypeClosureRounds.State) : List (SubtypeClosureRounds.Entry × Nat) :=
  before.known.zipIdx.drop before.frontier

theorem discover_reads (store : Key → Reply) (comparison : Comparisons) (before : SubtypeClosureRounds.State)
    (pending : List (SubtypeClosureRounds.Entry × Nat)) (supply : Supply) :
    (run store (discover comparison before pending supply)).reads.map (Prod.snd ∘ Prod.fst) =
      (pending.filter fun pair => !pair.1.error).map (fun pair => pair.1.type_) := by
  induction pending generalizing supply with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨entry, index⟩
    cases error : entry.error <;> simp [discover, error, run, run_map, ih]

def afterRound (before : SubtypeClosureRounds.State) (found : List SubtypeClosureRounds.Entry) :
    SubtypeClosureRounds.State :=
  ⟨before.known ++ found, before.known.length⟩

theorem round_exact (external : ExternalView) (rows : List Atom) (fresh : String)
    (alpha : Atom → Atom → Bool) (before : SubtypeClosureRounds.State) (supply : Supply) :
    let result := (run (sourceRead external rows fresh) (discover (.structural alpha) before (frontier before) supply)).answer
    (if result.1.isEmpty then none else some (afterRound before result.1), result.2) =
      ScopedSubtypeReads.round external rows fresh alpha before supply := by
  simp only [discover_exact, frontier, afterRound, ScopedSubtypeReads.round]

structure Cursor where
  discovered : SubtypeClosureRounds.State
  pending : List Atom
  supply : Supply
  depth : Nat
  deriving DecidableEq

def start (seeds : List Atom) (supply : Supply) : Cursor :=
  ⟨SubtypeClosureRounds.start seeds, seeds, remember supply seeds, 0⟩

def Cursor.types (cursor : Cursor) : List Atom :=
  cursor.discovered.known.map SubtypeClosureRounds.Entry.type_

@[simp] theorem start_types (seeds : List Atom) (supply : Supply) : (start seeds supply).types = seeds := by
  simp [start, Cursor.types, SubtypeClosureRounds.start, List.map_map, Function.comp_def]

inductive Stop (Witness : Type) where
  | selected (witness : Witness)
  | complete
  | limit (depth : Nat)
  | paused
  deriving DecidableEq

structure Result (Witness : Type) where
  stop : Stop Witness
  cursor : Cursor
  deriving DecidableEq

def Stop.winner? {Witness : Type} : Stop Witness → Option Witness
  | .selected witness => some witness
  | _ => none

/-- The external probe allowance makes finite observations of an unbounded
search possible. Running out of probes is a suspension, never a source
error. Zero semantic limit means no limit on the number of new rounds. -/
def drive {Witness : Type} (comparison : Comparisons) (limit : Nat)
    (accept : Atom → Option Witness) : Nat → Cursor → Program Key Reply (Result Witness)
  | probes, cursor =>
    match cursor.pending.findSome? accept with
    | some witness => .pure ⟨.selected witness, cursor⟩
    | none =>
      match probes with
      | 0 => .pure ⟨.paused, { cursor with pending := [] }⟩
      | remaining + 1 =>
        bind (discover comparison cursor.discovered (frontier cursor.discovered) cursor.supply) fun response =>
          match response.1 with
          | [] => .pure ⟨.complete, { cursor with pending := [], supply := response.2 }⟩
          | first :: rest =>
            if 0 < limit ∧ cursor.depth = limit then
              .pure ⟨.limit limit, { cursor with pending := [], supply := response.2 }⟩
            else
              let batch := first :: rest
              drive comparison limit accept remaining
                ⟨afterRound cursor.discovered batch, batch.map SubtypeClosureRounds.Entry.type_,
                  response.2, cursor.depth + 1⟩

theorem selected_in_batch_reads_nothing {Witness : Type} (store : Key → Reply)
    (comparison : Comparisons) (limit probes : Nat) (accept : Atom → Option Witness)
    (cursor : Cursor) (witness : Witness) (found : cursor.pending.findSome? accept = some witness) :
    run store (drive comparison limit accept probes cursor) = ⟨⟨.selected witness, cursor⟩, []⟩ := by
  cases probes <;> simp [drive, found, run]

/-- Pull exactly one occurrence from the same round search. If the batch
is empty, a single frontier probe either terminates the iterator or
presents a nonempty new batch. The saved batch loses just its first
occurrence; a later pull cannot replay or deduplicate it. -/
def pull (comparison : Comparisons) (limit : Nat) (cursor : Cursor) :
    Program Key Reply (Result Atom) :=
  map (fun result => match result.stop with
    | .selected _ => { result with cursor := { result.cursor with pending := result.cursor.pending.tail } }
    | _ => result)
    (drive comparison limit some 1 cursor)

theorem pull_pending (store : Key → Reply) (comparison : Comparisons) (limit : Nat)
    (cursor : Cursor) (first : Atom) (later : List Atom) (present : cursor.pending = first :: later) :
    run store (pull comparison limit cursor) =
      ⟨⟨.selected first, {cursor with pending := later}⟩, []⟩ := by
  have head : cursor.pending.findSome? some = some first := by simp [present]
  simp only [pull, run_map, selected_in_batch_reads_nothing store comparison limit 1 some cursor first head, present,
    List.tail_cons]

theorem pull_never_pauses (store : Key → Reply) (comparison : Comparisons) (limit : Nat) (cursor : Cursor) :
    (run store (pull comparison limit cursor)).answer.stop ≠ .paused := by
  simp only [pull, run_map, drive]
  cases batch : cursor.pending with
  | cons first rest => simp [batch, run]
  | nil =>
    simp only [List.findSome?_nil, run_bind]
    generalize (run store (discover comparison cursor.discovered
      (frontier cursor.discovered) cursor.supply)).answer = response
    obtain ⟨entries, reached⟩ := response
    cases entries with
    | nil => simp [run]
    | cons first rest =>
      by_cases limited : 0 < limit ∧ cursor.depth = limit <;>
        simp [limited, run]

theorem bounded_is_not_paused {Witness : Type} (store : Key → Reply)
    (comparison : Comparisons) (limit : Nat) (accept : Atom → Option Witness)
    (positive : 0 < limit) (probes : Nat) (cursor : Cursor)
    (within : cursor.depth ≤ limit) (enough : limit - cursor.depth < probes) :
    (run store (drive comparison limit accept probes cursor)).answer.stop ≠ .paused := by
  induction probes generalizing cursor with
  | zero => omega
  | succ probes ih =>
    simp only [drive]
    cases inBatch : cursor.pending.findSome? accept with
    | some witness => simp [run]
    | none =>
      simp only [run_bind]
      generalize observed : (run store (discover comparison cursor.discovered
        (frontier cursor.discovered) cursor.supply)).answer = response
      rcases response with ⟨found, advanced⟩
      cases found with
      | nil => simp [run]
      | cons first rest =>
        by_cases last : cursor.depth = limit
        · simp [positive, last, run]
        · simp only [positive, last, and_false, ↓reduceIte]
          exact ih _ (by dsimp; omega) (by dsimp; omega)

/-- At the same probe allowance, demanding a witness visits a prefix of
the reads of a complete attempt, including any empty parent reads. -/
theorem witness_reads_prefix {Witness : Type} (store : Key → Reply)
    (comparison : Comparisons) (limit : Nat) (accept : Atom → Option Witness)
    (probes : Nat) (cursor : Cursor) :
    (run store (drive comparison limit accept probes cursor)).reads <+:
      (run store (drive comparison limit (fun _ => (none : Option Unit)) probes cursor)).reads := by
  have noSelect (batch : List Atom) : batch.findSome? (fun _ => (none : Option Unit)) = none := by
    induction batch with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction probes generalizing cursor with
  | zero =>
    simp only [drive, noSelect]
    cases cursor.pending.findSome? accept <;> simp [run]
  | succ probes ih =>
    simp only [drive, noSelect]
    cases cursor.pending.findSome? accept with
    | some witness => exact List.nil_prefix
    | none =>
      simp only [run_bind]
      generalize (run store (discover comparison cursor.discovered
        (frontier cursor.discovered) cursor.supply)).answer = response
      rcases response with ⟨found, advanced⟩
      cases found with
      | nil => simp [run]
      | cons first rest =>
        by_cases last : 0 < limit ∧ cursor.depth = limit
        · simp [last, run]
        · simp only [ite_eq_right last]
          obtain ⟨suffix, whole⟩ := ih
              ⟨afterRound cursor.discovered (first :: rest), (first :: rest).map SubtypeClosureRounds.Entry.type_,
                advanced, cursor.depth + 1⟩
          exact ⟨suffix, by rw [List.append_assoc, whole]⟩

/-- The selected witness is first in the actually discovered ordered
family. A completed, bounded-out or suspended search found none in that
family. The latter two outcomes do not certify a negative type judgment. -/
theorem first_discovered_witness {Witness : Type} (store : Key → Reply)
    (comparison : Comparisons) (limit : Nat) (accept : Atom → Option Witness)
    (probes : Nat) (cursor : Cursor)
    (agreement : cursor.types.findSome? accept = cursor.pending.findSome? accept) :
    let result := (run store (drive comparison limit accept probes cursor)).answer
    result.stop.winner? = result.cursor.types.findSome? accept := by
  induction probes generalizing cursor with
  | zero =>
    simp only [drive]
    cases chosen : cursor.pending.findSome? accept <;>
      simpa only [run, Stop.winner?, Cursor.types] using (agreement.trans chosen).symm
  | succ probes ih =>
    simp only [drive]
    cases chosen : cursor.pending.findSome? accept with
    | some witness =>
      simpa only [run, Stop.winner?] using (agreement.trans chosen).symm
    | none =>
      have tried := agreement.trans chosen
      simp only [run_bind]
      generalize (run store (discover comparison cursor.discovered
        (frontier cursor.discovered) cursor.supply)).answer = response
      rcases response with ⟨found, advanced⟩
      cases found with
      | nil => simpa only [run, Stop.winner?, Cursor.types] using tried.symm
      | cons first rest =>
        by_cases last : 0 < limit ∧ cursor.depth = limit
        · simpa [last, run, Stop.winner?, Cursor.types] using tried.symm
        · have atNext :
              (⟨afterRound cursor.discovered (first :: rest), (first :: rest).map SubtypeClosureRounds.Entry.type_,
                advanced, cursor.depth + 1⟩ : Cursor).types.findSome? accept =
                ((first :: rest).map SubtypeClosureRounds.Entry.type_).findSome? accept := by
            change ((cursor.discovered.known ++ (first :: rest)).map _).findSome? accept = _
            rw [List.map_append, List.findSome?_append]
            change (cursor.types.findSome? accept).or _ = _
            rw [tried]
            rfl
          simpa [last] using ih _ atNext

/-- Probe allowance is proof fuel. Once a source terminal observation
has been reached, increasing that allowance leaves both the answer and
the recorded reads unchanged, even with no semantic depth limit. -/
theorem terminal_stable {Witness : Type} (store : Key → Reply)
    (comparison : Comparisons) (limit : Nat) (accept : Atom → Option Witness)
    (probes extra : Nat) (cursor : Cursor)
    (finished : (run store (drive comparison limit accept probes cursor)).answer.stop ≠ .paused) :
    run store (drive comparison limit accept (probes + extra) cursor) =
      run store (drive comparison limit accept probes cursor) := by
  induction probes generalizing cursor with
  | zero =>
    cases selected : cursor.pending.findSome? accept with
    | none => simp [drive, selected, run] at finished
    | some witness =>
      rw [Nat.zero_add, selected_in_batch_reads_nothing store comparison limit extra accept cursor witness selected,
        selected_in_batch_reads_nothing store comparison limit 0 accept cursor witness selected]
  | succ probes ih =>
    rw [Nat.succ_add]
    simp only [drive] at finished ⊢
    cases selected : cursor.pending.findSome? accept with
    | some witness => rfl
    | none =>
      simp only [selected] at finished
      simp only [run_bind] at finished ⊢
      generalize (run store (discover comparison cursor.discovered
        (frontier cursor.discovered) cursor.supply)).answer = response at finished ⊢
      rcases response with ⟨found, advanced⟩
      cases found with
      | nil => rfl
      | cons first rest =>
        by_cases last : 0 < limit ∧ cursor.depth = limit
        · simp [last]
        · simp only [ite_eq_right last] at finished ⊢
          rw [ih _ finished]

theorem finite_terminal_unique {Witness : Type} (store : Key → Reply)
    (comparison : Comparisons) (limit : Nat) (accept : Atom → Option Witness)
    (first second : Nat) (cursor : Cursor)
    (left : (run store (drive comparison limit accept first cursor)).answer.stop ≠ .paused)
    (right : (run store (drive comparison limit accept second cursor)).answer.stop ≠ .paused) :
    run store (drive comparison limit accept first cursor) =
      run store (drive comparison limit accept second cursor) := by
  have firstPlus := terminal_stable store comparison limit accept first second cursor left
  have secondPlus := terminal_stable store comparison limit accept second first cursor right
  rw [Nat.add_comm second first] at secondPlus
  exact firstPlus.symm.trans secondPlus

theorem validated_search {Witness Class : Type} [DecidableEq Class] {steps : Nat}
    (history : Cut steps → Key → Reply) (classify : Key → Class) (version : Cut steps → Class → Nat)
    (discipline : IsVersioning history classify version) {earlier later : Cut steps} (ordered : earlier ≤ later)
    (comparison : Comparisons) (limit probes : Nat) (accept : Atom → Option Witness) (cursor : Cursor)
    (valid : StampAgrees version later
      (takeStamp classify version earlier (run (history earlier) (drive comparison limit accept probes cursor)).reads)) :
    run (history later) (drive comparison limit accept probes cursor) =
      run (history earlier) (drive comparison limit accept probes cursor) :=
  reuse_sound discipline ordered _ valid

#print axioms discover_exact
#print axioms discover_reads
#print axioms round_exact
#print axioms selected_in_batch_reads_nothing
#print axioms pull_pending
#print axioms pull_never_pauses
#print axioms bounded_is_not_paused
#print axioms witness_reads_prefix
#print axioms first_discovered_witness
#print axioms terminal_stable
#print axioms finite_terminal_unique
#print axioms validated_search

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch
