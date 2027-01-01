module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.LocalAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SnapshotMaximal

/-!
# Which candidates have to be checked for interaction?

The test must include a match whose guards fail in isolation. Another
match might supply what its guards lack. Check the selection, shapes
and solvability first. These are necessary for any bag containing this
candidate. The checks are deliberately left out at this point.

There can be at most one distinguished *key*. Any two representatives
of that key cannot occur together in a bag of distinct matches.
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

variable {idn : MatchIdentity O E P} {p : Phase}

def Rooms (Tm : Obj → Type v) (Hom : Obj → Obj → Type w) :=
  ∀ (r : Rule Tm) (b : Obj), Nonempty (Hom r.locals b)

theorem sublist_fresh (room : Rooms Tm Hom) {rows : List (Member O E P x)}
    (fresh : (Bag.mk x l).Fresh X s) (sub : rows.Sublist l) :
    (Bag.mk x rows).Fresh X s := by
  intro b g
  let Q : Hom (E.target x) b → Prop :=
    fun u => ∀ t, s.Mentions t → X.E (X.act u (X.act (E.weaken x) t)) (X.act g t)
  have large : Realized X b l Q := fresh b g
  change Realized X b rows Q
  clear fresh
  generalize Q = requirement at large ⊢
  induction sub generalizing requirement with
  | slnil => exact large
  | cons m _ ih =>
    obtain ⟨h⟩ := room m.rule b
    exact ih requirement (Realized.mono X _ (fun _ both => both.1) (large h))
  | cons_cons m _ ih => exact fun opening => ih _ (large opening)

variable [DecidableEq O]

def Potential (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) : Prop :=
  m.firing.Shapes X s ∧ Enabled (fun _ : O => ()) s.present (m.selection.commit (T := Unit)) ∧
  X.Solvable (m.firing.information X s)

theorem Potential.of_solo (accepted : p.solo X s m.firing) : Potential X s m := by
  obtain ⟨shape,ready,consistent,_⟩ := Phase.solo_iff.mp accepted
  rw [full_info] at consistent
  exact ⟨shape,ready,consistent⟩

theorem Potential.of_joint (room : Rooms Tm Hom) (admitted : p.admits X s (Bag.mk x l))
    (inside : m ∈ l) : Potential X s m := by
  obtain ⟨⟨fresh,took,made,lengths⟩,enabled,sol,_⟩ := Phase.admits_iff.mp admitted
  exact ⟨⟨Bag.fresh_member X room fresh inside,(List.nodup_flatMap.mp took).1 m inside,
    (List.nodup_flatMap.mp made).1 m inside,lengths m inside⟩,
    Bag.enabled_member enabled inside,Bag.solvable_member (s := s) (f := ⟨x,l⟩) (m := m) X inside sol⟩

inductive Policy (X : Frames Tm Hom) (s : State Tm O) (identity : MatchIdentity O E P) : Prop where
  | none (all : ∀ {y : E.Ext s.frame} (i : Member O E P y), Potential X s i →
        (i.firing.opened X).tell = [] ∧ Neutral .matching X s i)
  | one (key : identity.Key)
      (apart : ∀ {y : E.Ext s.frame} (i : Member O E P y), Potential X s i →
        identity.key i.firing ≠ key → Insensitive X s i)

theorem Policy.separate (safe : Policy X s idn) (valid : ∀ i ∈ l, Potential X s i)
    (different : (Bag.mk x l).DistinctBy idn) : Separate X s l := by
  cases safe with
  | none all => exact .none fun i mem => all i (valid i mem)
  | one key apart =>
    by_cases active : ∃ i ∈ l, idn.key i.firing = key
    · obtain ⟨lead,inside,rfl⟩ := active
      refine .one lead fun i mem ne => apart i (valid i mem) (fun same => ne ?_)
      exact List.inj_on_of_nodup_map (l := l) (f := fun m : Member O E P x => idn.key m.firing)
        different mem inside same
    · cases l with
      | nil => exact .none (by simp)
      | cons lead rest =>
        exact .one lead fun i mem _ => apart i (valid i mem) (fun eq => active ⟨i,mem,eq⟩)

theorem Policy.all_solo (safe : Policy X s idn) (common : Common X) (room : Rooms Tm Hom)
    (admitted : p.admits X s (Bag.mk x l)) (distinct : (Bag.mk x l).DistinctBy idn)
    (inside : m ∈ l) : p.solo X s m.firing := by
  have potential (i : Member O E P x) (hi : i ∈ l) :=
    Potential.of_joint room admitted hi
  have free := safe.separate potential distinct
  have fact := local_iff common (List.ne_nil_of_mem inside) (free.atPhase .informed)
    (free.atPhase p) (fun i hi => (potential i hi).1.1)
  exact (fact.mp admitted).2.2.2.2 m inside

variable [DecidableEq idn.Key] {candidates : List idn.Key}
    {atKey : idn.Key → Member O E P x}

/-- A common frame for the occurrences in the table. The choice of
addresses may be different in an arbitrary competing bag. -/
structure Table (p : Phase) (X : Frames Tm Hom) (s : State Tm O)
    (idn : MatchIdentity O E P) {y : E.Ext s.frame}
    (candidates : List idn.Key) (atKey : idn.Key → Member O E P y) : Prop where
  distinct : candidates.Nodup
  fresh : (Bag.mk y (candidates.map atKey)).Fresh X s
  allocated : (Bag.mk y (candidates.map atKey)).selection.made.Nodup
  accepted : ∀ i ∈ candidates, p.solo X s (atKey i).firing
  address : ∀ i ∈ candidates, idn.key (atKey i).firing = i
  covers : ∀ f : Firing O E P s.frame, p.solo X s f → idn.key f ∈ candidates
  takes : ∀ f : Firing O E P s.frame, p.solo X s f →
    Cut.takes atKey (idn.key f) = f.selection.taken
  reads : ∀ f : Firing O E P s.frame, p.solo X s f →
    Cut.reads atKey (idn.key f) = f.selection.read

def select (candidates : List idn.Key) (atKey : idn.Key → Member O E P x)
    (t : Finset idn.Key) : Bag O E P s.frame :=
  ⟨x,(Cut.chosen candidates t).map atKey⟩

theorem Table.key_list (tab : Table p X s idn candidates atKey) (t : Finset idn.Key) :
    (select (idn := idn) candidates atKey t).keysBy idn = Cut.chosen candidates t := by
  change ((Cut.chosen candidates t).map atKey).map (fun i => idn.key i.firing) = _
  rw [List.map_map]
  exact (List.map_congr_left (g := id)
    (fun i hi => tab.address i (List.mem_filter.mp hi).1)).trans (List.map_id _)

theorem Table.key_set (tab : Table p X s idn candidates atKey) {t : Finset idn.Key}
    (le : t ⊆ candidates.toFinset) :
    ((select (idn := idn) candidates atKey t).keysBy idn).toFinset = t := by
  rw [tab.key_list,Cut.members_of_chosen le]

theorem Table.distinct_keys (tab : Table p X s idn candidates atKey) (t : Finset idn.Key) :
    (select (idn := idn) candidates atKey t).DistinctBy idn := by
  rw [Bag.DistinctBy,tab.key_list]
  exact tab.distinct.filter _

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
