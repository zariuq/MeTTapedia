module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameBook
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePacket
public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedSelection

/-!
# Which typed applications become executable proof histories?

Five options at a real client firing. The server performs two
commitments and changes representative between them. The third
option selects a genuinely different derivation of the same equation.
The second supplies it uninvited.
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
open Ordered.ConvertedJobs (old new sites question selectedProof alternative missingJoin
  requestedRecord admitted report chosen other replaced certificate_checks both_proved wrong_answer
  before after one two same_erasure)
open Native.Converted (client server)
open Native.Copying.Converting (Packet Submission Record confirm_iff selectionEq)
open Prefixes Independent
open Route (Proposal)
open Projection (Side)

abbrev source := Side.client.stage
abbrev target := Side.server.stage
abbrev S := sites old.entry
abbrev T := sites new.entry

local instance : DecidableEq T.Site := selectionEq new.entry.installation.receiver

abbrev offer := Proposal S.Site T.Site

def job (a : Submission) (packet : report) : offer :=
  ⟨ConvertedJobs.original,question,ConvertedJobs.path.entries,a,packet,0⟩

abbrev operation := ConvertedJobs.path.term
abbrev natural := ConvertedJobs.path.natural

theorem earlier : Route.Installed source client old.definition := Side.client.installed
theorem later : Route.Installed target server new.definition := Side.server.installed

def input : Firing source :=
  ⟨_,Route.incoming certificate_checks.1 (fun _ => rfl) (fun _ => rfl) earlier⟩

def menuOf (_ : Event) :=
  [job selectedProof chosen,job selectedProof other,job alternative other,
    job selectedProof replaced,job missingJoin chosen]

def menu : Menu (A := source) (B := target) operation :=
  Proposal.menu operation natural client S server T (fun _ => rfl) (fun _ => rfl)
    later earlier menuOf

abbrev accepted (r : offer) := r.accept operation natural client S server T input.val

local instance : DecidableEq Event := eventEq

theorem first (t : report) :
    accepted (job selectedProof t) ↔ requestedRecord t := by
  change (decide (input.val = input.val) && requestedRecord t) = true ↔ _
  simp

theorem choices :
    accepted (job selectedProof chosen) ∧ ¬accepted (job selectedProof other) ∧
    accepted (job alternative other) ∧ ¬accepted (job selectedProof replaced) ∧
    ¬accepted (job missingJoin chosen) := by
  refine ⟨(first _).mpr admitted,fun h => both_proved.2.2 ((first _).mp h),?_,
    fun h => wrong_answer ((first _).mp h),?_⟩
  · exact (Proposal.accepts ..).mpr ⟨rfl,rfl,certificate_checks.2.1⟩
  · intro h
    exact certificate_checks.2.2.1 ((Proposal.accepts ..).mp h).2.2

theorem addresses (i : ℕ) :
    i ∈ Menu.indices menu input ↔ i = 0 ∨ i = 2 := by
  have h := Proposal.approved operation natural client S server T (fun _ => rfl) (fun _ => rfl)
    later earlier menuOf input i
  refine h.trans ?_
  obtain ⟨a,b,c,d,e⟩ := choices
  change (∃ r, (menuOf input.val)[i]? = some r ∧ accepted r) ↔ _
  rcases i with _|_|_|_|_|i <;> simp [menuOf,a,b,c,d,e]

end Shop

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
