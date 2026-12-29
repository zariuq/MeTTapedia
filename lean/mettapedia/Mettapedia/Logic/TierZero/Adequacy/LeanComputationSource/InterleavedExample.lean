module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedProjection

/-!
# Existence and choice after a transparent definition

The mixed example publishes equivalence and natural numbers,
stores a projection, then introduces the nonempty witness type,
asks about choice and publishes it. The comparison consumes the
earlier definition after all five publications.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)
open SelectedSpine (Host)
open Files (Names)
open Ordinary (context)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

namespace Interleaving

variable {N : Type} [DecidableEq N] {U : Nat} {large : Bool} {xs ys : List Command} {i : N}
    {e : Entry} {F : Host N}

open ProjectionExample (name unreserved)
open FieldDefinition (entry typeAt)
open NaturalEntailment (backward)
open NatLitArith (litE)
open PrintedNames (used)

namespace Example

abbrev later : List Command := existence ++ [.ask .choice (by decide),.publish (.standard .choice)]
abbrev schedule := iffThenNat ++ later
def names := name :: vocabulary schedule
abbrev Letters := FiniteIndex.Alphabet names
abbrev slot := FiniteIndex.symbol names name
abbrev keys := FiniteIndex.keysAt names
abbrev index := FiniteIndex.index names

theorem topics : published schedule ⊆ fourTopics := by
  intro e present
  change e ∈ [Entry.standard .equivalence,.standard .natural,.standard .existence,.standard .choice] at present
  simp only [fourTopics,List.mem_cons,List.mem_nil_iff,or_false] at present ⊢
  tauto

theorem available : name ∉ vocabulary schedule := by
  have clear : ¬ exportedNames schedule name := by
    intro seen
    obtain ⟨entry,hit,mem⟩ := List.mem_flatMap.mp seen
    exact ProjectionExample.available (List.mem_flatMap.mpr ⟨entry,topics hit,mem⟩)
  have noOwner : name ∉ CanonicalSchedule.catalogue.map CanonicalSchedule.owner :=
    (List.nodup_cons.mp (nodup_of_namesNodupB
      (ns := name :: CanonicalSchedule.catalogue.map CanonicalSchedule.owner) (by decide +kernel))).1
  intro member
  rcases List.mem_append.mp member with early | owners
  · exact clear early
  obtain ⟨k,used,same⟩ := List.mem_map.mp owners
  rcases List.mem_append.mp used with first | second
  · obtain ⟨e,hit,rfl⟩ := List.mem_map.mp first
    exact clear (List.mem_flatMap.mpr ⟨e,hit,same ▸ BranchSchedule.included e⟩)
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp second
  exact noOwner (List.mem_map.mpr ⟨i,hit,same⟩)

theorem read_after_choice (large : Bool) (U number ordinal : Nat) :
    let file := insertLine keys large iffThenNat later slot
    let events := insertEntry large iffThenNat later (entry name U number 1)
    ∃ positive negative,
      used negative = used positive ∧
      (∀ C : GuardedPremises.Interpretation (Names Letters),
        Presented C .open (file positive) ∧ ¬ Presented C .open (file negative)) ∧
      ∀ V (ls : List VLevel), (∀ l ∈ ls, l.WF V) → ls.length = U → ∀ F : Host Letters,
        Comparison F (after [] (file positive)) (current events) V
          ((directory keys large schedule index).book.scope (Places.fin _) V) (context Letters V)
          (.const name ls) ((backward (litE number)).instL ls) ((typeAt number).instL ls) := by
  obtain ⟨labels,slots⟩ := FiniteIndex.addresses schedule [name] large
  have unused : ¬ exportedNames schedule name := fun h => available (List.mem_append_left _ h)
  obtain ⟨p,q,same,_,selected,query⟩ := projection (xs := iffThenNat) (ys := later)
    (Places.fin _) labels topics rfl List.mem_cons_self (.tail _ List.mem_cons_self)
    (slots name List.mem_cons_self unused) available unreserved U number (k := ordinal+2) (by omega)
  exact ⟨p,q,same,selected,query⟩

end Example

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
