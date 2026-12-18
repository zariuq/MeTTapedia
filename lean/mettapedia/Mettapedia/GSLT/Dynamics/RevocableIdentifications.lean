module

public import Mettapedia.GraphTheory.Representation.PortIncidence
public import Mettapedia.Logic.TheoryModel.LiveSupports

/-!
# When every future identification admits a permanent justification

Only identifications admitted in the *selected* view enter its equations.
The underlying source instances are unchanged. A token can enable a
family of links (e.g. all the equations supplied by one dictionary).
Equivalence closure, postcomposition and deletion need not commute.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RevocableIdentifications

open _root_.CategoryTheory
open Mettapedia.GraphTheory.Representation.SourceAmalgamation
open Mettapedia.Logic.TheoryModel.LiveSupports

universe u

variable {I B : Type u} [Category.{u} B] {A : I → Type u} [∀ i, Category.{u} (A i)]
  {K : ∀ i, A i ⥤ B} {X : ∀ i, A i ⥤ Type u}
  {P : Type*} (L : P → Links K X) {b : B}

def active (w : Set P) : Links K X :=
  fun i x y => ∃ t ∈ w, L t i x y

def equalAt (p q : Ref K X b) (w : Set P) :=
  position (active L w) p = position (active L w) q

theorem monotone {w v : Set P} (le : w ⊆ v) {p q : Ref K X b} (e : equalAt L p q w) :
    equalAt L p q v := by
  have cmp : active L w ≤ active L v := by
    rintro _ _ _ ⟨i,h,r⟩
    exact ⟨i,le h,r⟩
  have mapped := congrArg ((identify _ cmp).app b) e
  rw [identify_position, identify_position] at mapped
  exact mapped

theorem finite_witness {w : Set P} {p q : Ref K X b} (e : equalAt L p q w) :
    ∃ U : Set P, U.Finite ∧ U ⊆ w ∧ equalAt L p q U := by
  replace e := (eq_iff (active L w) p q).mp e
  induction e with
  | rel x y edge =>
    cases edge with
    | field f z g => exact ⟨∅, Set.finite_empty, Set.empty_subset _, Quot.sound (.field f z g)⟩
    | share h g =>
      obtain ⟨t,mem,link⟩ := h
      exact ⟨{t}, Set.finite_singleton _, Set.singleton_subset_iff.mpr mem,
        Quot.sound (.share ⟨t,Set.mem_singleton _,link⟩ g)⟩
  | refl => exact ⟨∅, Set.finite_empty, Set.empty_subset _, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨u,fin,sub,h⟩ := ih
    exact ⟨u,fin,sub,Eq.symm h⟩
  | trans _ _ _ _ _ ih jh =>
    obtain ⟨u,f,h,m⟩ := ih
    obtain ⟨v,g,k,n⟩ := jh
    exact ⟨u ∪ v,f.union g,Set.union_subset h k,
      Eq.trans (monotone L Set.subset_union_left m) (monotone L Set.subset_union_right n)⟩

variable (W : Set (Set P))

/-- The order of merging and intersecting commutes with finite optional
vocabulary in the absence of a joint-withdrawal obstruction. -/
theorem finite_dictionary {p q : Ref K X b} {U : Set P} (fin : U.Finite)
    (joint : JointWithdrawal W) :
    (∀ w ∈ W, equalAt L p q (w ∩ U)) ↔ equalAt L p q (core W ∩ U) := by
  constructor
  · intro test
    obtain ⟨w, hw, absent⟩ := joint (U \ core W) fin.sdiff (by
      exact Set.disjoint_left.mpr fun _ m h => m.2 h)
    apply monotone L _ (test w hw)
    intro t ht
    refine ⟨?_, ht.2⟩
    by_contra outside
    exact Set.disjoint_left.mp absent ⟨ht.2, outside⟩ ht.1
  · exact fun h w hw => monotone L (Set.inter_subset_inter (core_le W hw) (Set.Subset.refl U)) h

/-- Distinguish a finite dictionary fixed *before* the world is known
from a finite proof found anew *after* learning the world. -/
theorem bounded_iff (joint : JointWithdrawal W) (p q : Ref K X b) :
    (∃ U : Set P, U.Finite ∧ ∀ w ∈ W, equalAt L p q (w ∩ U)) ↔
      equalAt L p q (core W) := by
  constructor
  · rintro ⟨U,fin,all⟩
    exact monotone L Set.inter_subset_left ((finite_dictionary L W fin joint).mp all)
  · intro h
    obtain ⟨U,fin,le,proof⟩ := finite_witness L h
    exact ⟨U,fin,fun _ hw => monotone L
      (Set.subset_inter (le.trans (core_le W hw)) (Set.Subset.refl _)) proof⟩

/-- If the profile is materialized, even an unbounded stock suffices. -/
theorem arbitrary_dictionary (least : core W ∈ W) (p q : Ref K X b) :
    (∀ w ∈ W, equalAt L p q w) ↔ equalAt L p q (core W) :=
  ⟨fun all => all _ least, fun h _ hw => monotone L (core_le W hw) h⟩

namespace TwoSources

open Mettapedia.GraphTheory.Representation.PortIncidence Controls

/-- Each interpreter enables exactly the agreement of the two sources.
The comparison never identifies two different rows *within* a source. -/
def translators (_ : P) := agree

theorem always_safe (w : Set P) : Separated (active translators w) :=
  separated_of_le _ (N := agree) (by rintro _ _ _ ⟨_,_,e⟩; exact e) ok

theorem meet_iff (w : Set P) :
    equalAt translators (ref true false) (ref false false) w ↔ w.Nonempty := by
  constructor
  · intro h
    by_contra empty
    have comp : Compatible (active translators w) (tagged sourceTables) := by
      rintro _ _ _ ⟨p,hp,_⟩
      exact (empty ⟨p,hp⟩).elim
    have collision := (forced_iff _ _ _).mpr ((eq_iff _ _ _).mp h)
      _ (tagged sourceTables) comp
    exact Bool.false_ne_true (congrArg Sigma.fst collision).symm
  · rintro ⟨p,hp⟩
    have claim : agree _ (ref true false) (ref false false) := rfl
    apply Quot.sound
    have link : active translators w _ (ref true false) (ref false false) := ⟨p,hp,claim⟩
    simpa using Equation.share (L := active translators w) link (𝟙 _)

/-- Sharpness requires just two copies of a cyclic graph. Even if
the individual embeddings are always faithful, comparing across them
detects *every* obstruction to finite joint withdrawal. -/
theorem finite_test_iff :
    (∀ U : Set P, U.Finite →
      (∀ w ∈ W, equalAt translators (ref true false) (ref false false) (w ∩ U)) →
      equalAt translators (ref true false) (ref false false) (core W ∩ U)) ↔
    JointWithdrawal W := by
  constructor
  · intro test U fin off
    by_contra miss
    have meet (w : Set P) (hw : w ∈ W) : (w ∩ U).Nonempty := by
      by_contra dis
      exact miss ⟨w, hw, Set.disjoint_left.mpr fun p hp wp => dis ⟨p,wp,hp⟩⟩
    obtain ⟨_,h,t⟩ := (meet_iff _).mp (test U fin fun w hw => (meet_iff _).mpr (meet w hw))
    exact Set.disjoint_left.mp off t h
  · intro joint U fin
    exact (finite_dictionary translators W fin joint).mp

/-- If the dictionary can be infinite, forcing identification in all
views is sufficient uniformly exactly when the intersection is a view. -/
theorem full_test_iff :
    (∀ U : Set P,
      (∀ w ∈ W, equalAt translators (ref true false) (ref false false) (w ∩ U)) →
      equalAt translators (ref true false) (ref false false) (core W ∩ U)) ↔
    core W ∈ W := by
  constructor
  · intro test
    by_contra missing
    have fail (w : Set P) (hw : w ∈ W) : (w ∩ (core W)ᶜ).Nonempty := by
      by_contra avoid
      have sub : w ⊆ core W := by
        intro p hp
        by_contra away
        exact avoid ⟨p,hp,away⟩
      exact missing (Set.Subset.antisymm sub (core_le W hw) ▸ hw)
    obtain ⟨_,h,off⟩ := (meet_iff _).mp
      (test _ fun w hw => (meet_iff _).mpr (fail w hw))
    exact off h
  · exact fun least _ all => all _ least

theorem finite_at_every_cut :
    (∀ n, equalAt translators (ref true false) (ref false false) (Translators.live n)) ∧
    ¬ equalAt translators (ref true false) (ref false false) (core (Set.range Translators.live)) := by
  simp only [meet_iff, Translators.none_permanent]
  exact ⟨fun n => ⟨n,Translators.finite_stage n⟩, Set.not_nonempty_empty⟩

end TwoSources

end Mettapedia.GSLT.Dynamics.RevocableIdentifications
