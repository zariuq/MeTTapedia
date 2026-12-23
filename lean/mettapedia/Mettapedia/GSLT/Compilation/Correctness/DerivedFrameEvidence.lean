module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameShop

/-!
# Selected and erased histories of a client and a server

The selected route visits Front and Back. A checked Join at level one
explains the change from Pending to Resume before Back. The two
accepted derivations of this change have equal height. Event positions,
rule witnesses, endpoints and levels together still cannot determine
which certificate was used.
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
  before after two same_erasure start stop pending resume)
open Native.Converted (client server)
open Native.Copying.Converting (Packet Submission Record confirm_iff selectionEq)
open Prefixes Independent
open Route (Proposal)

local instance : DecidableEq T.Site := selectionEq new.entry.installation.receiver

def second := {two.event with start := pending,enter := 1}
def events := [ConvertedJobs.one.event,second]
def result : History target :=
  ⟨_,_,Route.block certificate_checks.1 (fun _ => rfl) (fun _ => rfl) later⟩

theorem word_result : word result.block.val = events := by
  refine (Route.emitted certificate_checks.1 (fun _ => rfl) (fun _ => rfl) later).trans ?_
  rw [Route.images,ConvertedJobs.steps]
  rfl

theorem gap : second.start = pending ∧ second.before = resume ∧
    second.enter = 1 ∧ second.start ≠ second.before := by
  exact ⟨rfl,rfl,rfl,by change pending ≠ resume;decide +kernel⟩

theorem printed :
    (job selectedProof chosen).printed operation S T = events ∧
    (job selectedProof other).printed operation S T = events ∧
    (job alternative other).printed operation S T = events ∧
    (job selectedProof replaced).printed operation S T = events := by
  have display (p : report) (d : Submission) (h : p.records.map (Record.call after) = [ConvertedJobs.one,two]) :
      (job d p).printed operation S T =
        Route.install 0 p.conversions.joins start stop [ConvertedJobs.one.event,two.event] := by
    change Route.install 0 p.conversions.joins start stop
      ((p.records.map (Record.call after)).map Call.event) = _
    rw [h];rfl
  rw [display _ _ same_erasure.1,display _ _ same_erasure.2.1,display _ _ same_erasure.2.1,
    display _ _ same_erasure.2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

def request := Exchange.unit input

theorem receipt (i : ℕ) (q : History target) :
    ([i],q) ∈ Menu.issue menu request ↔ (i = 0 ∨ i = 2) ∧ q = result := by
  have rule := Proposal.single operation natural client S server T (fun _ => rfl)
    (fun _ => rfl) later earlier menuOf input i q
  refine rule.trans ?_
  obtain ⟨a,b,c,d,e⟩ := choices
  obtain ⟨out,_,next,_⟩ := printed
  have only : word q.block.val = events ↔ q = result :=
    ⟨fun h => same_history q result (h.trans word_result.symm),by rintro rfl;exact word_result⟩
  change (∃ r, (menuOf input.val)[i]? = some r ∧ accepted r ∧
    word q.block.val = r.printed operation S T) ↔ _
  rcases i with _|_|_|_|_|i <;> simp [menuOf,a,b,c,d,e,out,next,only]

theorem selectors :
    (Menu.issue menu request).map Prod.fst = [[0],[2]] := by
  let ok := fun i => (Menu.atIndex menu input i).isSome
  have h (i : ℕ) : ok i = true ↔ i = 0 ∨ i = 2 :=
    Option.isSome_iff_exists.trans (((Menu.index_iff ..).symm).trans (addresses i))
  have a := (h 0).mpr (.inl rfl)
  have b := (h 2).mpr (.inr rfl)
  have c : ok 1 = false := Bool.eq_false_iff.mpr (by simp [h])
  have d : ok 3 = false := Bool.eq_false_iff.mpr (by simp [h])
  have e : ok 4 = false := Bool.eq_false_iff.mpr (by simp [h])
  erw [Menu.exact_addresses]
  change (([input].map (Menu.indices menu)).sections) = _
  have indices : Menu.indices menu input = [0,2] := by
    change (List.range (menu input).length).filter ok = _
    have five : (menu input).length = 5 := rfl
    rw [five,show List.range 5 = [0,1,2,3,4] from rfl]
    simp [a,b,c,d,e]
  rw [List.map_cons,indices]
  rfl

end Shop

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
