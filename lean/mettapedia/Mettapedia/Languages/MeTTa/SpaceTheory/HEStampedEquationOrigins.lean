module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedEquationPublication
public import Mettapedia.Machines.Cursor.ProjectedStampedIndex

/-! # HE equation work selected from a retained occurrence sequence
A historical slot, its rank among all visible atoms, and its ordinal among
emitted alternatives are separate coordinates. The checked HE frontier
selects and freshens once. Retries can read an owned offer or resolve its
slot in the original retained view. No new query takes place at retry. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationOrigins
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps HEAddressedEquationBranch
open Mettapedia.Machines.Cursor

abbrev Entries := List (Nat × Atom)
def entries (s : StampedSnapshots.Store Atom) (r : StampedSnapshots.Reader) : Entries :=
  (StampedSnapshots.snapshot s r).filterMap id
def space (es : Entries) : Space := .ofList (es.map Prod.snd)

theorem mem_entries (s : StampedSnapshots.Store Atom) (r : StampedSnapshots.Reader) (k : Nat) (v : Atom) :
    (k,v) ∈ entries s r ↔ k < r.ceiling ∧ StampedSnapshots.atTime s r.time k = some (k,v) :=
  ProjectedStampedIndex.mem_entries s r k v

theorem distinct_slots (s : StampedSnapshots.Store Atom) (r : StampedSnapshots.Reader) :
    ((entries s r).map Prod.fst).Nodup :=
  ProjectedStampedIndex.distinct_slots s r

theorem historical (m : StampedSnapshots.Machine Atom) (events : List (StampedSnapshots.Event Atom))
    {r : StampedSnapshots.Reader} (valid : StampedSnapshots.Admissible m.store r) :
    StampedSnapshots.Admissible (StampedSnapshots.run m events).1.store r ∧
      entries (StampedSnapshots.run m events).1.store r = entries m.store r :=
  ProjectedStampedIndex.historical m events valid

structure Offer where
  slot : Nat
  work : EquationWork

/-- Join a completed matcher word to its original declaration occurrences.
An invalid rank or different raw equation is not silently discarded. -/
def attach (es : Entries) : List EquationWork → Option (List Offer)
  | [] => some []
  | w::ws => do
    let (slot,a) ← es[w.position]?
    if a ≠ raw w then none else
      return ⟨slot,w⟩ :: (← attach es ws)

def Cites (es : Entries) (o : Offer) (w : EquationWork) :=
  o.work = w ∧ es[w.position]? = some (o.slot,raw w)

theorem attach_exact (es : Entries) (ws : List EquationWork) (os : List Offer) :
    attach es ws = some os ↔ List.Forall₂ (Cites es) os ws := by
  induction ws generalizing os with
  | nil => cases os <;> simp [attach]
  | cons w ws ih =>
    constructor
    · intro ok
      cases h : es[w.position]? with
      | none => simp [attach,h] at ok
      | some a =>
        obtain ⟨i,v⟩ := a
        by_cases eq : v = raw w
        · cases next : attach es ws with
          | none => simp [attach,h,eq,next] at ok
          | some rest => simp [attach,h,eq,next] at ok; subst os
                         exact .cons ⟨rfl,eq ▸ h⟩ ((ih _).mp next)
        · simp [attach,h,eq] at ok
    · intro all_
      cases all_ with
      | cons rel tail =>
        obtain ⟨rfl,h⟩ := rel
        simp [attach,h,(ih _).mpr tail]

/-- Local variables of distinct native candidates have distinct frame
identities. Use the existing injective suffix encoding; then avoid all
the caller's and earlier publications' retained names with one allocation. -/
def atCandidate {support : List String} (base : EquationBatchAllocation.Allocation support)
    (position : Nat) : EquationBatchAllocation.Allocation support where
  name x := base.name (suffixName x position)
  injective := fun _ _ h => (suffixName_inj (base.injective h)).1
  avoids x := base.avoids (suffixName x position)

theorem private_identity {support : List String} (base : EquationBatchAllocation.Allocation support)
    (i j : Nat) (x y : String) :
    (atCandidate base i).name x = (atCandidate base j).name y ↔ x=y ∧ i=j := by
  constructor
  · intro eq; exact suffixName_inj (base.injective eq)
  · rintro ⟨rfl,rfl⟩; rfl

def opening (es : Entries) (c : Call) (keep : List String) (seed : Nat) :=
  let public_ := EquationBatchAllocation.protectedNames (HEAlignedEquationPublication.retain c keep)
    (c.expected::c.live) c.original.erase c.activation.bindings
  let base := EquationBatchAllocation.allocate (space es) public_ seed
  fun i => EquationBatchAllocation.instanceOf (atCandidate base i)

def query (es : Entries) (c : Call) (keep : List String) (seed fuel : Nat) :=
  CheckedEquationFrontier.scan (opening es c keep seed) (space es) c.original.erase c.activation.bindings fuel

theorem query_sound {es c keep seed fuel ws} (accepted : query es c keep seed fuel = some ws) :
    EquationFrontierRel (space es) (c.expected::c.live) c.original.erase c.activation.bindings ws := by
  apply CheckedEquationFrontier.scan_sound _ accepted
  intro i left right _
  exact EquationBatchAllocation.legal_instance (HEAlignedEquationPublication.retain c keep) _ _ _ _ left right

def capture (es : Entries) (c : Call) (keep : List String) (seed fuel : Nat) : Option (List Offer) :=
  (query es c keep seed fuel).bind (attach es)

theorem attach_total (es : Entries) (c : Call) (ws : List EquationWork)
    (all_ : EquationFrontierRel (space es) (c.expected::c.live) c.original.erase c.activation.bindings ws) :
    ∃ os, attach es ws = some os := by
  have each (w : EquationWork) (mem : w ∈ ws) : ∃ slot, es[w.position]? = some (slot,raw w) := by
    obtain ⟨_,occ⟩ := all_.occurrence mem
    have read := occ.stored
    change (es.map Prod.snd)[w.position]? = some (raw w) at read
    rw [List.getElem?_map] at read
    obtain ⟨⟨slot,a⟩,at_,eq⟩ := Option.map_eq_some_iff.mp read
    exact ⟨slot,by simpa only [← eq] using at_⟩
  clear all_
  induction ws with
  | nil => exact ⟨[],rfl⟩
  | cons w ws ih =>
    obtain ⟨slot,h⟩ := each w List.mem_cons_self
    obtain ⟨os,yes⟩ := ih (fun x mem => each x (List.mem_cons_of_mem _ mem))
    exact ⟨⟨slot,w⟩::os,by simp [attach,h,yes]⟩

theorem work_word {es os c keep seed fuel} (ok : capture es c keep seed fuel = some os) :
    query es c keep seed fuel = some (os.map Offer.work) ∧
      ∀ o ∈ os, es[o.work.position]? = some (o.slot,raw o.work) := by
  obtain ⟨ws,at_,attached⟩ := Option.bind_eq_some_iff.mp ok
  have align := (attach_exact ..).mp attached
  have eq : os.map Offer.work = ws := by
    clear ok at_ attached
    induction align with
    | nil => rfl
    | cons h _ ih => simp [h.1,ih]
  refine ⟨eq ▸ at_,?_⟩
  clear ok at_ attached eq
  induction align with
  | nil => simp
  | cons h _ ih =>
    intro o mem; rcases List.mem_cons.mp mem with rfl | mem
    · simpa only [h.1] using h.2
    · exact ih o mem

theorem incomplete_iff (es : Entries) (c : Call) (keep : List String) (seed fuel : Nat) :
    capture es c keep seed fuel = none ↔ query es c keep seed fuel = none := by
  cases h : query es c keep seed fuel with
  | none => simp [capture,h]
  | some ws =>
    obtain ⟨_,yes⟩ := attach_total es c ws (query_sound h)
    simp [capture,h,yes]

theorem retained {m : StampedSnapshots.Machine Atom} {r : StampedSnapshots.Reader} {c keep seed fuel os} (events : List (StampedSnapshots.Event Atom))
    (valid : StampedSnapshots.Admissible m.store r) (ok : capture (entries m.store r) c keep seed fuel = some os)
    (o : Offer) (mem : o ∈ os) :
    StampedSnapshots.atTime (StampedSnapshots.run m events).1.store r.time o.slot = some (o.slot,raw o.work) := by
  have at_ := (work_word ok).2 o mem
  rw [← (historical m events valid).2] at at_
  exact ((mem_entries ..).mp (List.mem_of_getElem? at_)).2

end Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationOrigins
