module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HeadSealing
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

import all Mettapedia.Languages.MeTTa.SpaceTheory.HeadSealing
import all Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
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
# Permission to publish an occurrence delta in a MeTTa space

The written atoms are the actual occurrences taken, and the atoms the firing makes. The
affected-head test is the existing seal policy. A firing can take disjoint occurrences, so this
file uses the edit's permission projection without pretending the firing is a contiguous edit.
The permission check uses the current instance and its current occurrence snapshot; a compiled
read can supply neither the receiver nor a write facet.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PublicationAuthority

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.Seal (Config Brand)
open Mettapedia.Machines.TIsa.Derivation (Store publish)
open Mettapedia.Machines.TIsa.Derivation.Conditions (PointedMatch)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule (Publication event)
open HeadSealing (Allowed OffersWrite Registry Edit concerns projection)

def atoms (store : Store Atom) : List Atom := store.occurrences.map Prod.snd

def removed (p : Publication Atom) : List Atom :=
  (p.before.occurrences.filter fun a => p.taken.contains a.1).map Prod.snd

/-- Only `touches` is used from this projection; it is not a claim that the edit's
contiguous replacement describes the machine's positional changes. -/
def footprint {Instance : Type} (home : Instance) (p : Publication Atom) : Edit Instance :=
  ⟨home, [], removed p, p.made, []⟩

/-- An executable presentation of which heads this registry seals. There need be no bound or
enumeration of all head symbols in the language. -/
structure SealedHeads {Instance : Type} (seals : Registry Instance) where
  names : Instance → List String
  includes : ∀ home head brand, seals.brand ⟨home, head⟩ = some brand → head ∈ names home

def offered? (authority : Config Atom) (caller : Nat) (slots : List Nat) (brand : Brand) : Bool :=
  slots.any fun slot =>
    match authority.held caller slot with
    | some (.cap found rights) => decide (found = brand) && rights.sealRight
    | _ => false

theorem offered_iff (authority : Config Atom) (caller : Nat) (slots : List Nat) (brand : Brand) :
    offered? authority caller slots brand = true ↔ OffersWrite authority caller slots brand := by
  constructor
  · intro passed
    obtain ⟨slot, member, accepted⟩ := List.any_eq_true.mp passed
    cases held : authority.held caller slot with
    | none => simp [held] at accepted
    | some value =>
      cases value <;> simp only [held, Bool.and_eq_true, decide_eq_true_eq] at accepted
      all_goals try contradiction
      obtain ⟨rfl, enabled⟩ := accepted
      exact ⟨slot, member, _, held, enabled⟩
  · rintro ⟨slot, member, rights, held, enabled⟩
    exact List.any_eq_true.mpr ⟨slot, member, by simp [held, enabled]⟩

def touches? (p : Publication Atom) (head : String) : Bool := (removed p ++ p.made).any (concerns head)

theorem touches_iff {Instance : Type} (home : Instance) (p : Publication Atom) (head : String) :
    touches? p head = true ↔ (footprint home p).touches head :=
  List.any_eq_true

variable {Instance : Type} {seals : Registry Instance} (heads : SealedHeads seals)
  (authority : Config Atom) (caller : Nat) (slots : List Nat) (home : Instance)

def allowed? (p : Publication Atom) : Bool :=
  (heads.names home).all fun head =>
    match seals.brand ⟨home, head⟩ with
    | none => true
    | some brand => if touches? p head then offered? authority caller slots brand else true

theorem allowed_iff (p : Publication Atom) :
    allowed? heads authority caller slots home p = true ↔ Allowed seals authority caller slots (footprint home p) := by
  constructor
  · intro accepted head brand sealed touches
    change seals.brand ⟨home, head⟩ = some brand at sealed
    have localCheck := List.all_eq_true.mp accepted head (heads.includes home head brand sealed)
    simp only [sealed, (touches_iff home p head).mpr touches, if_true] at localCheck
    exact (offered_iff ..).mp localCheck
  · intro valid
    apply List.all_eq_true.mpr
    intro head _
    cases sealed : seals.brand ⟨home, head⟩ with
    | none => rfl
    | some brand =>
      cases touches : touches? p head with
      | false => rfl
      | true =>
        exact (offered_iff ..).mpr (valid head brand sealed ((touches_iff home p head).mp touches))

/-- Entry requires the live receiver, not merely equal data at some other reference. This
check is made at a publication boundary, separately from any read validation. -/
def permit [DecidableEq Instance] (preparedFor : Instance) (live : Instance → Store Atom) (p : Publication Atom) : Bool :=
  decide (preparedFor = home) && decide (live home = p.before) && allowed? heads authority caller slots home p

theorem permit_iff [DecidableEq Instance] (preparedFor : Instance) (live : Instance → Store Atom) (p : Publication Atom) :
    permit heads authority caller slots home preparedFor live p = true ↔
      preparedFor = home ∧ live home = p.before ∧ Allowed seals authority caller slots (footprint home p) := by
  simp only [permit, Bool.and_eq_true, decide_eq_true_eq, allowed_iff, and_assoc]

section WrittenAtoms

theorem takeAll_occurrences {V : Type} (s : Store V) (ids : List Nat) :
    (s.takeAll ids).occurrences = s.occurrences.filter (fun x => !ids.contains x.1) := by
  induction ids generalizing s with
  | nil => simp [Store.takeAll]
  | cons id tail ih =>
    simp only [Store.takeAll, ih, Store.remove, List.filter_filter]
    apply List.filter_congr
    intro pair _
    by_cases same : pair.1 = id <;> simp [same, Bool.and_comm]

theorem makeAll_atoms (s : Store Atom) (made : List Atom) : atoms (s.makeAll made) = atoms s ++ made := by
  induction made generalizing s with
  | nil => simp [Store.makeAll]
  | cons atom more ih =>
    rw [Store.makeAll, ih]
    simp [atoms, Store.add, List.append_assoc]

theorem after_atoms {B : Type} (s : Store Atom) (m : PointedMatch Atom B) :
    atoms (event s m).after =
      (s.occurrences.filter (fun pair => !m.base.taken.contains pair.1)).map Prod.snd ++ m.base.made := by
  change atoms ((s.takeAll m.base.taken).makeAll m.base.made) = _
  rw [makeAll_atoms]
  unfold atoms
  rw [takeAll_occurrences]

private theorem kept_projection (head : String) (ids : List Nat) (items : List (Nat × Atom))
    (quiet : ∀ pair ∈ items, ids.contains pair.1 = true → concerns head pair.2 = false) :
    projection head ((items.filter (fun pair => !ids.contains pair.1)).map Prod.snd) =
      projection head (items.map Prod.snd) := by
  induction items with
  | nil => rfl
  | cons pair rest ih =>
    have more := ih fun p belongs => quiet p (List.mem_cons_of_mem _ belongs)
    unfold projection at more ⊢
    cases taken : ids.contains pair.1 with
    | false =>
      simp only [List.filter_cons, taken, Bool.not_false, if_true, List.map_cons, more]
    | true =>
      have silent := quiet pair (List.mem_cons_self ..) taken
      simp only [List.filter_cons, taken, Bool.not_true, Bool.false_eq_true, if_false, List.map_cons, silent, more]

/-- Discontiguous takes preserve every occurrence of an untouched head in its original order. -/
theorem untouched_projection {B : Type} (home : Instance) (head : String) (s : Store Atom)
    (m : PointedMatch Atom B) (quiet : ¬ (footprint home (event s m)).touches head) :
    projection head (atoms (event s m).after) = projection head (atoms s) := by
  rw [after_atoms]
  have keeps : ∀ pair ∈ s.occurrences, m.base.taken.contains pair.1 = true → concerns head pair.2 = false := by
    intro pair member taken
    apply Bool.eq_false_iff.mpr
    intro affects
    have removedHere : pair.2 ∈ removed (event s m) :=
      List.mem_map.mpr ⟨pair, List.mem_filter.mpr ⟨member, taken⟩, rfl⟩
    exact quiet ⟨pair.2, List.mem_append_left _ removedHere, affects⟩
  have inserts : (m.base.made.filter (concerns head)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro atom member affects
    exact quiet ⟨atom, List.mem_append_right _ member, affects⟩
  unfold projection
  rw [List.filter_append, inserts, List.append_nil]
  exact kept_projection head m.base.taken s.occurrences keeps

end WrittenAtoms

variable [DecidableEq Instance]

theorem no_facet_keeps_published_head {B : Type} (preparedFor : Instance) (live : Instance → Store Atom)
    (s : Store Atom) (m : PointedMatch Atom B) (head : String) (brand : Brand)
    (sealed : seals.brand ⟨home, head⟩ = some brand) (missing : ¬ OffersWrite authority caller slots brand)
    (checked : permit heads authority caller slots home preparedFor live (event s m) = true) :
    projection head (atoms (live home)) = projection head (atoms (event s m).after) := by
  obtain ⟨_, fresh, allowed⟩ := (permit_iff ..).mp checked
  have quiet : ¬ (footprint home (event s m)).touches head :=
    fun touches => missing (allowed head brand sealed touches)
  rw [fresh]
  exact (untouched_projection home head s m quiet).symm

theorem other_scope_unchanged {B : Type} (live : Instance → Store Atom) {target other : Instance}
    (different : other ≠ target) (s : Store Atom) (m : PointedMatch Atom B) :
    Function.update live target (event s m).after other = live other := Function.update_of_ne different _ _

theorem scheduled_publication_has_authority {F T B : Type}
    (seek : Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor.Poll F T Atom B)
    (preparedFor : Instance) (live : Instance → Store Atom)
    (fuel : Nat) (choices : List Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule.Select)
    (state : Mettapedia.Machines.TIsa.Derivation.Conditions.Config F T Atom B) (p : Publication Atom)
    (written : p ∈ (Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule.follow seek fuel
      (permit heads authority caller slots home preparedFor live) choices state).effects) :
    preparedFor = home ∧ live home = p.before ∧ Allowed seals authority caller slots (footprint home p) :=
  (permit_iff ..).mp (Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule.published_authorized
    seek fuel _ choices state p written)

end Mettapedia.Languages.MeTTa.SpaceTheory.PublicationAuthority

end
