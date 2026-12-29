module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentFamilies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrder

/-!
# Paired names through a mixed sequence of publications

A role can use a designated earlier declaration. At its address
either both libraries still have a vacancy, or the source contains
the whole scheme and the reference exposes every public record.
These are facts about storage, with no premise about a declaration
judgment or a conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open LeanDeclarations.Revised (records)
open DeclarationOrder (Library)
open PublicationOrder (Vacant)
open _root_.Lean (Name)

namespace PublicationSlots

structure Slot (N : Type) where
  address : N
  scheme : Files.Says N
  name : Name
  event : Event

variable {N : Type} {slot : Slot N} {t : Theory} {old : Library N}
    {i : N} {S : Files.Says N} {e : Event} {ci : ConstInfo}

structure Displayed (t : Theory) (slot : Slot N) : Prop where
  records : ∀ c ∈ records t slot.event, t.env.lookup c.name = some c
  flag : slot.event = .quotient → t.env.quotInit = true

inductive Listed (slot : Slot N) (old : Library N) (t : Theory) : Prop where
  | free : slot.address ∉ old.map Prod.fst → t.env.lookup slot.name = none → Listed slot old t
  | occupied : (slot.address,slot.scheme) ∈ old → Displayed t slot → Listed slot old t

def Paired (slot : Slot N) (t : Theory) (i : N) (S : Files.Says N) (e : Event) :=
  (i = slot.address ∧ S = slot.scheme ∧ e = slot.event) ∨
    (i ≠ slot.address ∧ slot.name ∉ (records t e).map ConstInfo.name)

theorem initial (slot : Slot N) : Listed slot [] .empty := .free (by simp) rfl

theorem records_at (t : Theory) (e f : Event) : records (e.commit t) f = records t f := by
  cases e <;> cases f <;> rfl

theorem publish (old : Library N) (slot : Slot N)
    (distinct : ((records t slot.event).map ConstInfo.name).Nodup) :
    Listed slot ((slot.address,slot.scheme) :: old) (slot.event.commit t) := by
  refine .occupied List.mem_cons_self ⟨?_,?_⟩
  · intro c member
    rw [records_at] at member
    rw [LeanDeclarations.Revised.lookup]
    exact Env.lookup_foldl_extend_of_mem distinct member
  · exact fun eq => (IndependentFamilies.flag _ _).mpr (.inl eq)

theorem Listed.advance (prior : Listed slot old t) (alignment : Paired slot t i S e)
    (free : Vacant t e) (distinct : ((records t e).map ConstInfo.name).Nodup) :
    Listed slot ((i,S) :: old) (e.commit t) := by
  rcases alignment with ⟨rfl,rfl,rfl⟩ | ⟨apart,unused⟩
  · exact publish old slot distinct
  cases prior with
  | free absent empty =>
    refine .free ?_ ?_
    · rw [List.map_cons,List.mem_cons]
      exact fun h => h.elim (fun eq => apart eq.symm) absent
    · rw [LeanDeclarations.Revised.lookup,Env.lookup_foldl_extend_of_not_mem unused,empty]
  | occupied member seen =>
    refine .occupied (.tail _ member) ⟨?_,fun eq =>
      (IndependentFamilies.flag _ _).mpr (.inr (seen.flag eq))⟩
    intro c registered
    rw [records_at] at registered
    rw [LeanDeclarations.Revised.lookup]
    exact (Env.LE.foldl_extend free.1 distinct).lookup (seen.records c registered)

theorem Listed.from_source (present : Listed slot old t) (seen : (slot.address,S) ∈ old) :
    Displayed t slot := by
  cases present with
  | free absent => exact (absent (List.mem_map_of_mem seen)).elim
  | occupied _ shown => exact shown

theorem Listed.from_record (present : Listed slot old t) (seen : t.env.lookup slot.name = some ci) :
    (slot.address,slot.scheme) ∈ old := by
  cases present with
  | free _ absent => rw [absent] at seen; cases seen
  | occupied line _ => exact line

theorem Listed.line (present : Listed slot old t) (used : slot.address ∈ old.map Prod.fst) :
    (slot.address,slot.scheme) ∈ old := by
  cases present with
  | free absent => exact (absent used).elim
  | occupied member => exact member

theorem Listed.available (present : Listed slot old t)
    (own : slot.name ∈ (records t slot.event).map ConstInfo.name) :
    slot.address ∈ old.map Prod.fst ↔ ∃ c, t.env.lookup slot.name = some c := by
  constructor
  · intro seen
    obtain ⟨⟨a,S⟩,member,eq⟩ := List.mem_map.mp seen
    change a = slot.address at eq
    subst a
    obtain ⟨c,m,h⟩ := List.mem_map.mp own
    exact ⟨c,h ▸ (present.from_source member).records c m⟩
  · rintro ⟨c,hit⟩
    exact List.mem_map_of_mem (present.from_record hit)

end PublicationSlots
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
