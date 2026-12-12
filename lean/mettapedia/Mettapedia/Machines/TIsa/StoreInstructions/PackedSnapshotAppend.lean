module

public import Mettapedia.Machines.TIsa.StoreInstructions.PackedSymbolicKnowledge
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedPremiseTape
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeBacktrackArena

/-!
# Append the original equations of a selected snapshot step

The compiler may extend the equation bank with a new
segment after selection. Older segments keep their raw
handles. Publishing the resulting tape keeps the actual
equations of the step, not a substitution from one model.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace Mettapedia.Machines.TIsa.StoreInstructions.PackedSnapshotAppend

open Mettapedia.Logic.LP
open PackedSymbolicKnowledge (Tape)
open PackedEquations (Arena readWords prependWords decodePair wordCodes)
open NativeBacktrackArena (Extends)
open PackedOccurrences (Codes)
open PackedPremiseTape (encodePair encode_list)

def withStorage (old : Tape) (added : Arena) : Tape := ⟨added, old.segments⟩

theorem enlarged_read {T : Type*} (codes : Codes T) (old : Tape) (larger : Arena)
    (retained : Extends old.storage larger) {facts : List (T × T)} (read : old.read codes = some facts) :
    (withStorage old larger).read codes = some facts := by
  let readAt := fun (bank : Arena) root => (PackedEquations.read codes bank root).map List.reverse
  obtain ⟨segments, known, all⟩ := Option.map_eq_some_iff.mp read
  have retainedSegments : old.segments.mapM (readAt larger) = some segments := by
    apply PackedTermEdges.mapM_keep (readAt old.storage)
    · intro root equations kept
      obtain ⟨words, stored, _⟩ := Option.map_eq_some_iff.mp kept
      have bound := PackedEquations.read_bound codes old.storage root stored
      unfold readAt at kept ⊢
      rw [retained.read codes bound]
      exact kept
    · exact known
  change (old.segments.mapM (readAt larger)).map List.flatten = _
  rw [retainedSegments, Option.map_some, all]

variable {σ : LPSignature}

def append (codes : Codes (Term σ)) (before : Tape) (additions : List (Term σ × Term σ)) : Option Tape := do
  let words ← additions.mapM (encodePair codes)
  if before.storage.size + words.length < 2 ^ 64 then
    (prependWords before.storage 0 words.reverse).map fun (bank, root) => (withStorage before bank).extend root
  else none

theorem compiled (codes : Codes (Term σ)) (before : Tape) (additions : List (Term σ × Term σ))
    {known : List (Term σ × Term σ)} (prior : before.read codes = some known)
    {target : Tape} (written : append codes before additions = some target) :
    Extends before.storage target.storage ∧
      target.storage.size = before.storage.size + additions.length ∧
      target.read codes = some (known ++ additions) := by
  obtain ⟨words, encoded, built⟩ := Option.bind_eq_some_iff.mp written
  split at built
  · rename_i fit
    obtain ⟨⟨bank, root⟩, placed, result⟩ := Option.map_eq_some_iff.mp built
    subst target
    obtain ⟨extent, readCodes⟩ := encode_list codes additions encoded
    obtain ⟨actual, tip, made, size, _, read, _⟩ :=
      PackedEquations.prepend_words_exact before.storage 0 words.reverse [] rfl (by simp)
        (by simpa only [List.length_reverse] using fit)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (placed.symm.trans made))
    have layout := PackedAgendaCoordinates.coordinates before.storage 0 words.reverse placed
    have grows : Extends before.storage bank := ⟨by omega, fun i h => (layout.preserved i h).symm⟩
    have equation : PackedEquations.read codes bank root = some additions.reverse := by
      rw [← PackedEquations.read_words_exact, read, List.append_nil, Option.bind_some, readCodes]
    refine ⟨grows, ?_, ?_⟩
    · change bank.size = _
      simpa only [List.length_reverse, extent] using size
    · rw [Tape.extend_read, enlarged_read codes before bank grows prior, Option.bind_some, show
        PackedEquations.read codes (withStorage before bank).storage root = some additions.reverse from equation,
        Option.map_some, List.reverse_reverse]
  · cases built

theorem fits (codes : Codes (Term σ)) (before : Tape) (additions : List (Term σ × Term σ))
    {words : List (Word × Word)} (encoded : additions.mapM (encodePair codes) = some words)
    (room : before.storage.size + additions.length < 2 ^ 64) :
    ∃ target, append codes before additions = some target := by
  have equal := (encode_list codes additions encoded).1
  have fit : before.storage.size + words.length < 2 ^ 64 := by rwa [equal]
  obtain ⟨bank, root, appended, _⟩ :=
    PackedEquations.prepend_words_exact before.storage 0 words.reverse [] rfl (by simp)
      (by simpa only [List.length_reverse] using fit)
  refine ⟨(withStorage before bank).extend root, ?_⟩
  simp only [append, encoded, bind, Option.bind_some, if_pos fit, appended, Option.map_some]

namespace Examples

abbrev signature : LPSignature where
  vars := Empty
  constants := Bool
  relationSymbols := Empty
  relationArity := nofun
  functionSymbols := Empty
  functionArity := nofun

def encode : Term signature → Option Word
  | .var v => nomatch v
  | .const false => some 0
  | .const true => some 1
  | .app f _ => nomatch f

def decode (word : Word) : Option (Term signature) :=
  if word = 0 then some (.const false) else if word = 1 then some (.const true) else none

def codes : Codes (Term signature) :=
  ⟨encode, decode, by
    intro value word found
    cases value with
    | var v => exact nomatch v
    | app f _ => exact nomatch f
    | const b =>
      cases b <;> have same := Option.some.inj found <;> subst word <;> rfl⟩

def snapshot : Tape := ⟨#[⟨0, 0, 0⟩], [1]⟩
def equation : Term signature × Term signature := (.const false, .const true)

theorem two_mentions_append_two_records_without_copying_the_old_segment :
    ((append codes snapshot [equation, equation]).map fun t => (t.storage.toList, t.segments)) =
      some ([⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨2, 0, 1⟩], [1, 3]) := by decide +kernel

theorem new_equations_do_not_repair_an_invalid_old_root :
    ((append codes ⟨snapshot.storage, [4]⟩ [equation]).bind (fun t => t.read codes)).isNone = true := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.PackedSnapshotAppend
