module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OpenMatches

/-!
# All and only the selectable sets of occurrences

The catalogue holds the individually admitted matches. The policy on
interaction, in contrast, applies to all potential matches. This is what
lets us compare against other choices of opening and against competitors
whose clauses were filtered out before the graph was made.

No particular order or spelling of the representatives is required.
Two distinct keys can have identical effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w z k

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,k} Hom} {P : Program Tm}
    {X : Frames Tm Hom} {s : State Tm O} {x : E.Ext s.frame}
    {m : Member O E P x} {l : List (Member O E P x)} {b c : Obj}

open Mettapedia.Machines.Cursor.JointChoices (Plan)

variable {idn : MatchIdentity O E P} {p : Phase}
    [DecidableEq O] [DecidableEq idn.Key] {candidates : List idn.Key}
    {atKey : idn.Key → Member O E P x}

theorem Table.realize (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn) {t : Finset idn.Key}
    (live : t.Nonempty) (le : t ⊆ candidates.toFinset)
    (ok : (Cut.plan atKey).Feasible t) :
    p.admits X s (select (idn := idn) candidates atKey t) := by
  let chosen := Cut.chosen candidates t
  have eq : chosen.toFinset = t := Cut.members_of_chosen le
  have sub : chosen.Sublist candidates := List.filter_sublist
  have distinct := tab.distinct.sublist sub
  have active : chosen ≠ [] := by
    intro none
    rw [none,List.toFinset_nil] at eq
    exact live.ne_empty eq.symm
  have one (i : idn.Key) (hi : i ∈ chosen) := Phase.solo_iff.mp
    (tab.accepted i (sub.subset hi))
  have sols (i : Member O E P x) (hi : i ∈ chosen.map atKey) : p.solo X s i.firing := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact tab.accepted j (sub.subset hj)
  have possible (i : Member O E P x) (hi : i ∈ chosen.map atKey) :=
    Potential.of_solo (sols i hi)
  have groups := safe.separate possible (tab.distinct_keys t)
  have pairwise : (Cut.plan atKey).Feasible chosen.toFinset := by rw [eq]; exact ok
  obtain ⟨took,enabled⟩ := Cut.available atKey distinct
    (store := s.present) (fun i hi => ⟨(one i hi).1.2.1,(one i hi).2.1⟩) pairwise
  have sel := sub.map atKey
  have fresh := sublist_fresh room tab.fresh sel
  have allocated : (Bag.mk x (chosen.map atKey)).selection.made.Nodup :=
    List.Nodup.sublist (sel.flatMap fun i => i.selection.made) tab.allocated
  exact (local_iff common (by simpa) (groups.atPhase .informed) (groups.atPhase p)
    (fun i hi => (possible i hi).1.1)).mpr ⟨fresh,took,allocated,enabled,sols⟩

theorem Table.competitor (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn)
    (d : Bag O E P s.frame) (admitted : p.admits X s d) (different : d.DistinctBy idn) :
    (d.keysBy idn).toFinset ⊆ candidates.toFinset ∧
      (Cut.plan atKey).Feasible (d.keysBy idn).toFinset := by
  classical
  cases d with | mk y rows =>
  have one (i : Member O E P y) (hi : i ∈ rows) :=
    safe.all_solo common room admitted different hi
  constructor
  · intro j hj
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact List.mem_toFinset.mpr (tab.covers _ (one m hm))
  · intro i hi j hj ne
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    have distinct : m ≠ r := by rintro rfl; exact ne rfl
    obtain ⟨fits,ready,_⟩ := Phase.admits_iff.mp admitted
    have low := Cut.feasible (store := s.present) (ids := rows)
      (id : Member O E P y → Member O E P y)
      (by rw [List.map_id];exact fits.2.1) (by rw [List.map_id];exact ready)
    have fit := low m (List.mem_toFinset.mpr hm) r (List.mem_toFinset.mpr hr) distinct
    refine ⟨ne,?_⟩
    rw [tab.takes _ (one m hm),tab.takes _ (one r hr),tab.reads _ (one m hm),tab.reads _ (one r hr)]
    exact fit.2

def Offered (p : Phase) (X : Frames Tm Hom) (s : State Tm O) (idn : MatchIdentity O E P)
    [DecidableEq idn.Key] (t : Finset idn.Key) : Prop :=
  ∃ d : Bag O E P s.frame, p.admits X s d ∧ d.DistinctBy idn ∧ (d.keysBy idn).toFinset = t

theorem Table.exact (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn)
    {t : Finset idn.Key} (live : t.Nonempty) :
    Offered p X s idn t ↔ t ⊆ candidates.toFinset ∧ (Cut.plan atKey).Feasible t := by
  constructor
  · rintro ⟨d,admit,distinct,rfl⟩
    exact tab.competitor common room safe d admit distinct
  · rintro ⟨le,fit⟩
    exact ⟨_,tab.realize common room safe live le fit,tab.distinct_keys t,tab.key_set le⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
