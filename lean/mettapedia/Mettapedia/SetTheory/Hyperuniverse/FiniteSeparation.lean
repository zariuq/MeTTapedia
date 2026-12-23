module

public import Mettapedia.SetTheory.Hyperuniverse.ClassDecision

/-!
# Finite separating pictures for positive classes

An unnamed competitor can be replaced by a fresh finite picture.
Only the finitely many parameter tests mentioned in the question
and one bit of self-membership have to be preserved. In particular
the finite witnesses need not be well-founded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveTests.Separation

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Set TopologicalSpace

abbrev Vertex (xs : List Checked) := Option (Σ p : {p // p ∈ xs}, Node p.val)

inductive Link (xs : List Checked) (loop : Bool) : Vertex xs → Vertex xs → Prop
  | root (p : {p // p ∈ xs}) : Link xs loop none (some ⟨p,root p.val⟩)
  | again (yes : loop = true) : Link xs loop none none
  | inside (p : {p // p ∈ xs}) (a b : Node p.val) (h : edge p.val a b) :
    Link xs loop (some ⟨p,a⟩) (some ⟨p,b⟩)

def includeNode {xs : List Checked} (p : {p // p ∈ xs}) (v : Node p.val) : Vertex xs :=
  some ⟨p,v⟩

theorem included {xs : List Checked} (b : Bool) (p : {p // p ∈ xs}) :
    IsBoundedMorphism (edge p.val) (Link xs b) (includeNode p) := by
  constructor
  · intro x y h
    exact .inside p _ _ h
  · intro x z h
    cases h with
    | inside _ _ y yes => exact ⟨y,yes,rfl⟩

theorem collected {xs : List Checked} {b : Bool} (z : HSet.{0}) :
    z ∈ HSet.decorate (Link xs b) none ↔
      (∃ p ∈ xs, material p = z) ∨ (b = true ∧ HSet.decorate (Link xs b) none = z) := by
  rw [HSet.mem_decorate]
  constructor
  · rintro ⟨v,h,rfl⟩
    cases h with
    | root p => exact Or.inl ⟨_,p.property,((included b p).decorate_apply _).symm⟩
    | again yes => exact Or.inr ⟨yes,rfl⟩
  · rintro (⟨p,hp,rfl⟩|⟨yes,rfl⟩)
    · exact ⟨_,.root ⟨p,hp⟩,(included b ⟨p,hp⟩).decorate_apply _⟩
    · exact ⟨_,.again yes,rfl⟩

theorem gather (xs : List Checked) (b : Bool) :
    ∃ p : Checked, ∀ z, member z (point p) ↔
      (∃ q ∈ xs, point q = z) ∨ (b = true ∧ point p = z) := by
  let _ : Finite {p // p ∈ xs} := (List.finite_toSet xs).to_subtype
  obtain ⟨p,hp⟩ := Numbering.realizable (Link xs b) none
  refine ⟨p,fun z => ?_⟩
  rw [member_iff_mem_decode,finite_children,← child_image,hp]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases (collected w).mp hw with ⟨q,hq,rfl⟩ | ⟨yes,rfl⟩
    · exact Or.inl ⟨q,hq,rfl⟩
    · exact Or.inr ⟨yes,congrArg shadow hp⟩
  · rintro (⟨q,hq,rfl⟩ | ⟨yes,rfl⟩)
    · exact ⟨_,(collected _).mpr (Or.inl ⟨q,hq,rfl⟩),rfl⟩
    · exact ⟨_,(collected _).mpr (Or.inr ⟨yes,rfl⟩),(congrArg shadow hp).symm⟩

theorem apart (xs : List Checked) :
    ∃ n : ℕ, ∀ p ∈ xs, proj n univSet ≠ proj n (point p) := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p xs ih =>
    obtain ⟨n,h⟩ := ih
    have d := (point_ne_univ p).symm
    rw [ne_eq,eq_iff] at d
    obtain ⟨m,e⟩ := not_forall.mp d
    refine ⟨max m.succ n,fun a ha same => ?_⟩
    have lower (k : ℕ) (le : k ≤ max m.succ n) :
        proj k univSet = proj k (point a) := by
      rw [← proj_below _ _ _ le,same,proj_below]
    rcases List.mem_cons.mp ha with rfl | old
    · exact e (lower _ (le_max_left ..))
    · exact h a old (lower _ (le_max_right ..))

/-- A marker outside a finite directory. In particular it need not
be a new urelement: an ordinary terminating picture suffices. -/
theorem fresh (xs : List Checked) :
    ∃ p, ¬ member (point p) (point p) ∧ ∀ q ∈ xs, point p ≠ point q := by
  obtain ⟨n,diff⟩ := apart xs
  obtain ⟨p,h,bound⟩ := Frontier.finite_bounded_source n (proj n univSet)
  refine ⟨p,?_,fun q hq e => diff q hq (h.symm.trans (congrArg (proj n) e))⟩
  intro self
  exact Frontier.eventual_bound_precludes_loop bound
    ((membership_eq_true p p).mp ((Partition.finite_test p p).mpr self))

/-- The extra marker prevents the new root from coinciding with any
named point. The marker is not a self-member, hence the root cannot
coincide with it either. -/
theorem generic (avoid required : List Checked)
    (all : ∀ a ∈ required, a ∈ avoid) (b : Bool) :
    ∃ p : Checked, (member (point p) (point p) ↔ b = true) ∧
       (∀ a ∈ avoid, point p ≠ point a) ∧
       ∀ a ∈ avoid, member (point a) (point p) ↔ ∃ z ∈ required, point z = point a := by
  obtain ⟨m,acyclic,distinct⟩ := fresh (avoid ++ avoid.flatMap children)
  obtain ⟨p,law⟩ := gather (m :: required) b
  have added : member (point m) (point p) :=
    (law _).mpr (Or.inl ⟨m,List.mem_cons_self,rfl⟩)
  have different (a) (ha : a ∈ avoid) : point p ≠ point a := by
    intro e
    rw [e,member_point] at added
    obtain ⟨c,hc,links⟩ := added
    exact distinct c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,hc⟩)) links.symm
  refine ⟨p,?_,different,?_⟩
  · rw [law]
    refine ⟨?_,fun yes => Or.inr ⟨yes,rfl⟩⟩
    rintro (⟨a,ha,eq⟩|⟨yes,_⟩)
    · rcases List.mem_cons.mp ha with rfl | old
      · exact (acyclic (eq.symm ▸ added)).elim
      · exact (different a (all a old) eq.symm).elim
    · exact yes
  · intro a ha
    rw [law]
    refine ⟨?_,fun ⟨z,hz,eq⟩ => Or.inl ⟨z,List.mem_cons_of_mem _ hz,eq⟩⟩
    rintro (⟨z,hz,eq⟩|⟨_,eq⟩)
    · rcases List.mem_cons.mp hz with rfl | old
      · exact (distinct a (List.mem_append_left _ ha) eq).elim
      · exact ⟨z,old,eq⟩
    · exact (different a ha eq).elim

/-- The finite vocabulary may be chosen before the observed point. -/
def SameAt (xs : List Checked) (x y : N) : Prop :=
  (member x x ↔ member y y) ∧
  ∀ p ∈ xs, (x = point p ↔ y = point p) ∧ (member (point p) x ↔ member (point p) y)

theorem realize_finitely (xs : List Checked) (x : N) :
    ∃ p, SameAt xs x (point p) := by
  classical
  by_cases represented : ∃ p : Checked, point p = x
  · obtain ⟨p,rfl⟩ := represented
    exact ⟨p,Iff.rfl,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  let chosen := xs.filter fun a => decide (member (point a) x)
  obtain ⟨p,self,avoids,selects⟩ := generic xs chosen
    (fun _ h => (List.mem_filter.mp h).1) (decide (member x x))
  refine ⟨p,by rw [self,decide_eq_true_eq],fun a ha => ?_⟩
  refine ⟨iff_of_false (fun h => represented ⟨a,h.symm⟩) (avoids a ha),?_⟩
  rw [selects a ha]
  constructor
  · exact fun h => ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true h⟩,rfl⟩
  · rintro ⟨z,hz,e⟩
    rw [← e]
    exact of_decide_eq_true (List.mem_filter.mp hz).2

def mentions : Class → List Checked
  | .all | .self => []
  | .equal p | .contains p => [p]
  | .inside p => children p
  | .both a b | .either a b => mentions a ++ mentions b

theorem SameAt.restrict {xs ys : List Checked} {x y : N}
    (h : SameAt xs x y) (sub : ys ⊆ xs) : SameAt ys x y :=
  ⟨h.1,fun p hp => h.2 p (sub hp)⟩

theorem respects (q : Class) {x y : N} (h : SameAt (mentions q) x y) :
    member x (extension q) ↔ member y (extension q) := by
  induction q with
  | all => simp [mem_extension,formula,realize]
  | self => rw [mem_extension,mem_extension]; exact h.1
  | equal a => rw [mem_extension,mem_extension]; exact (h.2 a List.mem_cons_self).1
  | contains a => rw [mem_extension,mem_extension]; exact (h.2 a List.mem_cons_self).2
  | inside a =>
    rw [mem_extension,mem_extension]
    change member x (point a) ↔ member y (point a)
    rw [member_point,member_point]
    exact exists_congr fun p => and_congr_right fun hp =>
      eq_comm.trans (((h.2 p hp).1).trans eq_comm)
  | both a b left right =>
    rw [mem_both,mem_both]
    exact and_congr (left (h.restrict (List.subset_append_left ..)))
      (right (h.restrict (List.subset_append_right ..)))
  | either a b left right =>
    rw [mem_either,mem_either]
    exact or_congr (left (h.restrict (List.subset_append_left ..)))
      (right (h.restrict (List.subset_append_right ..)))

theorem finite_separation (a b : Class) :
    extension a = extension b ↔ ∀ p : Checked, decideAt p a = decideAt p b := by
  constructor
  · intro eq p
    rw [Bool.eq_iff_iff,decideAt_iff,decideAt_iff,eq]
  · intro answers
    apply member_ext
    intro x
    obtain ⟨p,h⟩ := realize_finitely (mentions a ++ mentions b) x
    rw [respects a (h.restrict (List.subset_append_left ..)),
        respects b (h.restrict (List.subset_append_right ..)),← decideAt_iff,← decideAt_iff,answers]

/-- The finite-parameter boundary matters. Naming the universal
point makes its singleton distinguishable from the empty set, but
not by testing any finite picture for membership. -/
theorem beyond_finite_parameters :
    let a := value (.collect (.equal (.collect .all)))
    a ≠ emptySet ∧ ∀ p : Checked, (member (point p) a ↔ member (point p) emptySet) := by
  intro a
  have law (x : N) : member x a ↔ x = univSet := by
    change member x (value (.collect _)) ↔ _
    rw [collect_iff,formula,realize,universal]
  constructor
  · intro eq
    exact member_empty _ (eq ▸ (law _).mpr rfl)
  · intro p
    rw [law]
    exact iff_of_false (point_ne_univ p) (member_empty _)

end Mettapedia.SetTheory.Hyperuniverse.PositiveTests.Separation
