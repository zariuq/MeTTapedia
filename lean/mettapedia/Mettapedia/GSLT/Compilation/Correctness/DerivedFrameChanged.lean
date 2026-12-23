module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameRecorded
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePublished

/-!
# A stale receipt despite equality of the complete executable histories

The original derivation is moved to the next position and then
withdrawn. An alternative at its old position still emits exactly the
same proof history. Replay must move with the selected evidence or fail.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Shop

open Ordered
open Ordered.ConvertedJobs (old new sites question selectedProof alternative report
  chosen other certificate_checks both_proved)
open Native.Converted (client server)
open Native.Copying.Converting (Packet Submission selectionEq receiptEq)
open Prefixes Independent
open Independent.Reader (forget retained write)
open Route (Proposal)

local instance : DecidableEq T.Site := selectionEq new.entry.installation.receiver
local instance : DecidableEq S.Site := selectionEq old.entry.installation.receiver
local instance : DecidableEq (TypedConversion.Tree S.Site) := receiptEq

def read := Proposal.recorded operation natural client S server T (fun _ => rfl) (fun _ => rfl)
    later earlier

def changed (_ : Event) := [job alternative other,job selectedProof chosen]
def withdrawn (_ : Event) := [job alternative other]

abbrev Reply := Online.Output (A := source) (B := target) operation input

def delivery : Reply :=
  Route.block certificate_checks.1 (fun _ => rfl) (fun _ => rfl) later

def recordOf (p : report) : Proposal.Evidence S.Site T.Site :=
  (ConvertedJobs.original.proof,p)

theorem sent :
    read menuOf input 0 = some (recordOf chosen,delivery) ∧
    read changed input 0 = some (recordOf other,delivery) ∧
    read changed input 1 = some (recordOf chosen,delivery) ∧
    read withdrawn input 0 = some (recordOf other,delivery) := by
  have yes : word delivery.val = events := word_result
  have first := yes.trans printed.1.symm
  have second := yes.trans printed.2.2.1.symm
  refine ⟨?_,?_,?_,?_⟩
  · exact (Proposal.at_key ..).mpr ⟨job selectedProof chosen,rfl,choices.1,first,rfl⟩
  · exact (Proposal.at_key ..).mpr ⟨job alternative other,rfl,choices.2.2.1,second,rfl⟩
  · exact (Proposal.at_key ..).mpr ⟨job selectedProof chosen,rfl,choices.1,first,rfl⟩
  · exact (Proposal.at_key ..).mpr ⟨job alternative other,rfl,choices.2.2.1,second,rfl⟩

def ticket := write (f := (operation : State source → State target)) input (recordOf chosen) delivery

theorem saved : Independent.Reader.issue (read menuOf) input 0 = some ticket := by
  erw [Independent.Reader.issue,sent.1];rfl

theorem invisible :
    forget (read menuOf) input 0 = some delivery ∧
    forget (read changed) input 0 = some delivery ∧
    forget (read withdrawn) input 0 = some delivery := by
  simp only [forget,sent.1,sent.2.1,sent.2.2.2,Option.map_some,and_self]

theorem different : recordOf other ≠ recordOf chosen := by
  intro eq
  exact both_proved.2.2 ((ConvertedJobs.fixed other).mpr (Prod.mk.inj eq).2)

theorem moved (k : ℕ) (b : Reply) :
    retained (read changed) input (k,ticket) = some b ↔ k = 1 ∧ b = delivery := by
  refine (Independent.Reader.retained_iff ..).trans ?_
  rcases k with _|_|k
  · rw [sent.2.1]
    constructor
    · intro yes
      exact (different (Prod.mk.inj (Option.some.inj yes.1)).1).elim
    · intro bad
      cases bad.1
  · rw [sent.2.2.1]
    exact ⟨fun h => ⟨rfl,(Prod.mk.inj (Option.some.inj h.1)).2.symm⟩,
      by rintro ⟨_,rfl⟩;exact ⟨rfl,rfl,rfl⟩⟩
  · have no : read changed input (k+2) = none := by
      simp [read,Proposal.recorded,changed]
    rw [no];simp

theorem disappeared (k : ℕ) : retained (read withdrawn) input (k,ticket) = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro b ok
  have impossible := ((Independent.Reader.retained_iff ..).mp ok).1
  cases k with
  | zero =>
    rw [sent.2.2.2] at impossible
    exact different (Prod.mk.inj (Option.some.inj impossible)).1
  | succ k =>
    have no : read withdrawn input (k+1) = none := by
      simp [read,Proposal.recorded,withdrawn]
    rw [no] at impossible
    contradiction

end Shop

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
