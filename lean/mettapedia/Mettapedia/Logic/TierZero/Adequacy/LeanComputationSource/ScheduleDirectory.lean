module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleFamilies

/-!
# The public dictionary of a scheduled library

The address of a declaration records its primary name and its owner.
All members of a mutual publication route to that one address with
their original positions. The receiver can extend an earlier table.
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
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

structure Card where
  name : Name
  kind : IssuedDirectory.Owner name

def Subject.card (g : Subject) : Card :=
  ⟨g.request.d.typeName 0,.family g.request.d g.distinct (Recursors.declared g.features)⟩

def card (large : Bool) (e : Entry) : Card :=
  match subject large e with
  | some g => g.card
  | none => match key e with
    | .inl .quotient => ⟨quotName,.quotient⟩
    | k => ⟨owner k,.plain _⟩

theorem primary (large : Bool) (e : Entry) : (card large e).name = owner (key e) := by
  rw [card]
  split
  · exact Subject.primary _ (by assumption)
  · generalize key e = k
    match k with
    | .inr _ => rfl
    | .inl i => cases i <;> rfl

structure Index (N : Type) where
  cards : N → Card
  route : IssuedDirectory.Routing N

variable {N : Type} {a : N} {large : Bool} {e : Entry} {g : Subject}

def Index.refer (D : Index N) (a : N) := (D.cards a).name

def Index.owners (D : Index N) : IssuedDirectory.Registry D.refer :=
  fun i => (D.cards i).kind

def Index.book (D : Index N) := IssuedDirectory.book D.owners D.route

def initial (D : FamilyControls.Directory N) (refer : N → Name) : Index N :=
  ⟨fun i => ⟨refer i,.plain _⟩,⟨D.names,D.names,D.numbers,D.texts⟩⟩

def put [DecidableEq N] (f : Key → N) (large : Bool) (e : Entry) (D : Index N) : Index N where
  cards i := if i = f (key e) then card large e else D.cards i
  route :=
    { D.route with
      raw := fun c => if c = owner (key e) then f (key e) else D.route.raw c
      locate := fun c => if c ∈ exports e then f (key e) else D.route.locate c
      numbers := if key e = .inl .natural then f (key e) else D.route.numbers }

def table [DecidableEq N] (f : Key → N) (large : Bool) (es : List Entry) (D : Index N) :=
  es.foldr (put f large) D

structure Found (D : Index N) (a : N) (large : Bool) (e : Entry) : Prop where
  publication : D.cards a = card large e
  primary : D.route.raw (owner (key e)) = a
  position : ∀ c ∈ exports e, D.route.locate c = a

variable {D : Index N}

theorem Found.reference (seen : Found D a large e) : D.refer a = owner (key e) :=
  (congrArg Card.name seen.publication).trans (BranchSchedule.primary large e)

theorem Found.found (seen : Found D a large e) (family : subject large e = some g) :
    Registered D.book a g.request.d (Recursors.declared g.features) where
  located c role hit := by
    have name : c ∈ exports e := by
      rw [← Subject.names family,PublishedNames.names]
      exact List.mem_map_of_mem ((PublishedNames.find_iff g.distinct).mp hit)
    have selected : (D.owners a).select c = some (.part role) := by
      change (D.cards a).kind.select c = _
      rw [seen.publication,card,family]
      exact Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩
    change IssuedDirectory.address D.owners D.route c = _
    rw [IssuedDirectory.address,seen.position c name,selected]
  placement j := by
    change (D.cards a).kind.mode j = _
    rw [seen.publication,card,family]
    rfl

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
