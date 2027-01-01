module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Representatives

/-!
# Splitting a maximal step at a cut

Consider the distinct keys of an admission, allowing any legal opening
of the rules. Filtering on individual admission first and splitting the
remaining keys into independent parts are exact under the no-learning or
single-learner policy. A choice is maximal by inclusion. Its cardinality
need not be greatest.

A step must be nonempty. With no candidates there is an empty graph
choice and there is no firing. The equivalence for a nonempty catalogue
counts choices of keys, before projecting them to resulting states.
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

def Phase.maximal (p : Phase) (X : Frames Tm Hom) (s : State Tm O) (identity : MatchIdentity O E P)
    (b : Bag O E P s.frame) :=
  p.admits X s b ∧ b.DistinctBy identity ∧
  ∀ d : Bag O E P s.frame, p.admits X s d → d.DistinctBy identity →
    (∀ i ∈ b.keysBy identity, i ∈ d.keysBy identity) →
      ∀ i ∈ d.keysBy identity, i ∈ b.keysBy identity

def Fires (p : Phase) (X : Frames Tm Hom) (s : State Tm O) (identity : MatchIdentity O E P)
    [DecidableEq identity.Key] (t : Finset identity.Key) : Prop :=
  ∃ d : Bag O E P s.frame, d.members ≠ [] ∧ p.maximal X s identity d ∧
    (d.keysBy identity).toFinset = t

theorem Table.any_bag (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn)
    (d : Bag O E P s.frame) (admitted : p.admits X s d) (different : d.DistinctBy idn)
    (live : (d.keysBy idn).toFinset.Nonempty) :
    p.maximal X s idn d ↔
      (d.keysBy idn).toFinset ∈ (Cut.plan atKey).search candidates.toFinset ∅ := by
  obtain ⟨le,fit⟩ := tab.competitor common room safe d admitted different
  rw [Plan.search_exact,Plan.maximal_iff]
  constructor
  · rintro ⟨_,_,largest⟩
    refine ⟨le,fit,fun t more sub ok i mem => ?_⟩
    obtain ⟨alt,valid,distinct,rfl⟩ :=
      (tab.exact common room safe (live.mono more)).mpr ⟨sub,ok⟩
    have includes (i : idn.Key) (hi : i ∈ d.keysBy idn) : i ∈ alt.keysBy idn :=
      List.mem_toFinset.mp (more (List.mem_toFinset.mpr hi))
    exact List.mem_toFinset.mpr (largest alt valid distinct includes i (List.mem_toFinset.mp mem))
  · rintro ⟨_,_,largest⟩
    refine ⟨admitted,different,fun alt valid distinct inc i hi => ?_⟩
    obtain ⟨sub,ok⟩ := tab.competitor common room safe alt valid distinct
    exact List.mem_toFinset.mp (largest _ (fun j hj => List.mem_toFinset.mpr
      (inc j (List.mem_toFinset.mp hj))) sub ok (List.mem_toFinset.mpr hi))

theorem Table.fires (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn) (t : Finset idn.Key) :
    Fires p X s idn t ↔ t.Nonempty ∧ t ∈ (Cut.plan atKey).search candidates.toFinset ∅ := by
  constructor
  · rintro ⟨d,live,admit,rfl⟩
    obtain ⟨m,mem⟩ := List.exists_mem_of_ne_nil _ live
    have active : (d.keysBy idn).toFinset.Nonempty :=
      ⟨idn.key m.firing,List.mem_toFinset.mpr (List.mem_map_of_mem mem)⟩
    exact ⟨active,(tab.any_bag common room safe d admit.1 admit.2.1 active).mp admit⟩
  · rintro ⟨active,selected⟩
    have someChoice := (Plan.search_exact _ _ _ _).mp selected
    obtain ⟨d,admit,distinct,rfl⟩ :=
      (tab.exact common room safe active).mpr ⟨someChoice.1,someChoice.2.1⟩
    refine ⟨d,?_,(tab.any_bag common room safe d admit distinct active).mpr selected,rfl⟩
    intro empty
    simp [Bag.keysBy,empty] at active

theorem Table.ordered (ordered : idn = MatchIdentity.ordered) (phase : p = .informed)
    (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn)
    (d : Bag O E P s.frame) (admitted : d.Admits X s) (different : d.Distinct)
    (live : d.members ≠ []) :
    d.AdmitsMaximal X s ↔
      (d.keysBy idn).toFinset ∈ (Cut.plan atKey).search candidates.toFinset ∅ := by
  subst p
  subst idn
  apply tab.any_bag common room safe d admitted different
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ live
  exact ⟨firingKey i.firing,List.mem_toFinset.mpr (List.mem_map_of_mem hi)⟩

theorem Table.parts {B : Type*} [DecidableEq B]
    (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn)
    {group : idn.Key → B} (apart : (Cut.plan atKey).Separates candidates.toFinset group)
    (t : Finset idn.Key) :
    Fires p X s idn t ↔ t.Nonempty ∧
      ∀ k, Plan.part group t k ∈ (Cut.plan atKey).search (Plan.part group candidates.toFinset k) ∅ := by
  rw [tab.fires common room safe,Plan.split_maximal _ apart]

def Table.choices (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn) (active : candidates ≠ []) :
    {t // Fires p X s idn t} ≃ (Cut.plan atKey).Choice candidates.toFinset := by
  apply Equiv.subtypeEquivRight
  intro t
  rw [tab.fires common room safe]
  refine and_iff_right_of_imp fun selected => ?_
  obtain ⟨i,inside⟩ := List.exists_mem_of_ne_nil _ active
  have blocked := ((Cut.plan atKey).search_exact _ _ _).mp selected
  by_contra empty
  exact blocked.2.2 i (Finset.mem_union_left _ (List.mem_toFinset.mpr inside))
    (fun j hj => (empty ⟨j,hj⟩).elim)

def Table.product {B : Type*} [DecidableEq B]
    (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn) (active : candidates ≠ [])
    {group : idn.Key → B} (apart : (Cut.plan atKey).Separates candidates.toFinset group) :
    {t // Fires p X s idn t} ≃
      (∀ k, (Cut.plan atKey).Choice (Plan.part group candidates.toFinset k)) :=
  (tab.choices common room safe active).trans ((Cut.plan atKey).product apart)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
