module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PublicationAuthority
public import Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory

import all Mettapedia.Languages.MeTTa.SpaceTheory.PublicationAuthority
import all Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Publication from a retained read view

A call's prepared read view supplies neither write authority nor the receiving instance.
During one scheduler advance the publication guard uses the selected live snapshot. If a
publication changes the receiver, a later proposed write against the new store requires an
updated live view. The call's entered theory does not change on that update.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.EnteredPublication

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.Seal (Config Brand)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory (World Entered)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule (Publication Select)
open HeadSealing (Allowed Registry OffersWrite)
open PublicationAuthority (SealedHeads footprint touches_iff)

variable {steps : Nat} {Instance F T B Key Cell Class : Type} [DecidableEq Instance] [DecidableEq Class]

/-- The parts of a live snapshot needed to authenticate a write, separate from the
definitions or declarations read by a computed condition. -/
structure Receiver (steps : Nat) (Instance : Type) where
  registry : Cut steps → Registry Instance
  heads : ∀ cut, SealedHeads (registry cut)
  facets : Cut steps → Config Atom
  store : Cut steps → Instance → Store Atom

variable (world : World steps F T Atom B Key Cell Class) (receiver : Receiver steps Instance)
  (caller : Nat) (offered : List Nat) (home preparedFor : Instance)

def managed : World steps F T Atom B Key Cell Class := { world with
  permit := fun cut publication =>
    world.permit cut publication && (PublicationAuthority.permit (receiver.heads cut)
      (receiver.facets cut) caller offered home preparedFor (receiver.store cut) publication) }

variable [DecidableEq F] [DecidableEq T] [DecidableEq B]

theorem write_uses_live_receiver (fuel : Nat) (more : List Select) (call : Entered steps F T Atom B)
    (publication : Publication Atom)
    (emitted : publication ∈ ((managed world receiver caller offered home preparedFor).slice fuel more call).effects) :
    world.permit call.live publication = true ∧
      preparedFor = home ∧ receiver.store call.live home = publication.before ∧
      Allowed (receiver.registry call.live) (receiver.facets call.live) caller offered (footprint home publication) := by
  have accepted :=
    (managed world receiver caller offered home preparedFor).new_publication_authorized fuel more call publication emitted
  unfold managed at accepted
  simp only [Bool.and_eq_true] at accepted
  exact ⟨accepted.1, (PublicationAuthority.permit_iff ..).mp accepted.2⟩

/-- Even an exact retained read cannot write to a sealed head whose current write facet
is not offered. This does not refuse a firing which leaves that head untouched. -/
theorem sealed_write_needs_current_facet (fuel : Nat) (more : List Select) (call : Entered steps F T Atom B)
    (publication : Publication Atom) (head : String) (brand : Brand)
    (sealed : (receiver.registry call.live).brand ⟨home, head⟩ = some brand)
    (touched : PublicationAuthority.touches? publication head = true)
    (missing : ¬ OffersWrite (receiver.facets call.live) caller offered brand) :
    publication ∉ ((managed world receiver caller offered home preparedFor).slice fuel more call).effects := by
  intro emitted
  obtain ⟨_, _, _, allowed⟩ := write_uses_live_receiver world receiver caller offered home preparedFor fuel more call publication emitted
  exact missing (allowed head brand sealed ((touches_iff home publication head).mp touched))

#print axioms write_uses_live_receiver
#print axioms sealed_write_needs_current_facet

end Mettapedia.Languages.MeTTa.SpaceTheory.EnteredPublication

end
