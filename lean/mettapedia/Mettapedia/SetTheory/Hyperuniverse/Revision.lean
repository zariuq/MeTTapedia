module

public import Mettapedia.SetTheory.Hyperuniverse.ObservableQuestions
public import Mettapedia.Data.SupportRevision

/-!
# Revalidate a whole membership view using the old frontier

For arbitrary replacement of edges along a proposed map of vertices, compare
old and new successor supports using only old depth-n colours. This
is exact for retaining the views at depth n+1 of *all* the vertices.
A query about one designated vertex may require less.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.Revision

open Set TopologicalSpace
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations

universe u v w

variable {A : Type u} {B : Type v} (r : A → A → Prop) (s : B → B → Prop) (f : B → A)

noncomputable def colour (n : ℕ) (x : A) := shadowAt (HSet.decorate r x) n

theorem successors (n : ℕ) (x : A) :
    (colour r (n+1) x : Set (Stage n)) = Partition.children r (colour r n) x := by
  ext t
  rw [colour,mem_shadowAt]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨v,hv,rfl⟩ := HSet.mem_decorate.mp hy
    exact ⟨v,hv,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,HSet.mem_decorate.mpr ⟨v,hv,rfl⟩,rfl⟩

theorem restrict (n : ℕ) (x : A) :
    bond n (colour r (n+1) x) = colour r n x :=
  shadowAt_compat _ _

/-- Each new vertex proposes one old vertex as a source of answers.
There is no requirement that the map be injective or surjective. -/
def Preserves (n : ℕ) := ∀ y, colour r n (f y) = colour s n y

def Unchanged (n : ℕ) :=
  ∀ y, Partition.children r (colour r n) (f y) =
       Partition.children s (colour r n ∘ f) y

theorem lower (n : ℕ) (ok : Unchanged r s f (n+1)) :
    Unchanged r s f n := by
  intro y
  have before : bond n '' Partition.children r (colour r (n+1)) (f y) =
        Partition.children r (colour r n) (f y) := by
    simp only [Partition.children,image_image,restrict]
  have after : bond n '' Partition.children s (colour r (n+1) ∘ f) y =
        Partition.children s (colour r n ∘ f) y := by
    simp only [Partition.children,image_image,Function.comp_apply,restrict]
  rw [← before,ok,after]

theorem reuse_iff (n : ℕ) :
    Preserves r s f (n+1) ↔ Unchanged r s f n := by
  constructor
  · intro h y
    have all : colour r n ∘ f = colour s n := by
      funext z
      exact (restrict r n (f z)).symm.trans ((congrArg (bond n) (h z)).trans (restrict s n z))
    rw [← successors,h,successors,all]
  · induction n with
    | zero =>
      intro ok y
      have all : colour r 0 ∘ f = colour s 0 := funext fun _ => Subsingleton.elim _ _
      apply Compacts.ext
      rw [successors,successors,ok,all]
    | succ n ih =>
      intro ok y
      have all : colour r (n+1) ∘ f = colour s (n+1) := funext (ih (lower r s f n ok))
      apply Compacts.ext
      rw [successors,successors,ok,all]

/-- Only one row changes. Its new edge must reproduce an old colour. -/
def returning (a x y : A) := r x y ∨ x = a ∧ y = a

theorem return_iff (n : ℕ) (a : A) :
    Preserves r (returning r a) id (n+1) ↔
      colour r n a ∈ (colour r (n+1) a : Set (Stage n)) := by
  rw [reuse_iff,successors]
  simp only [Unchanged, Function.comp_id, id_eq]
  constructor
  · intro ok
    rw [ok]
    exact ⟨a,Or.inr ⟨rfl,rfl⟩,rfl⟩
  · intro hit x
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,Or.inl hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      rcases (show r x v ∨ x = a ∧ v = a from hv) with old | ⟨rfl,rfl⟩
      · exact ⟨v,old,rfl⟩
      · exact hit

/-- A finite view never *forces* self-membership. When it cannot rule
it out, both answers are witnessed by finite presentations. -/
theorem self_possible_iff (n : ℕ) (v : Stage (n+1)) :
    (∃ p : Checked, shadowAt (material p) (n+1) = v ∧ membership p p = true) ↔
      bond n v ∈ (v : Set (Stage n)) := by
  constructor
  · rintro ⟨p,rfl,e⟩
    rw [shadowAt_compat,mem_shadowAt]
    exact ⟨_,(membership_eq_true p p).mp e,rfl⟩
  · intro test
    obtain ⟨p,hp⟩ := Frontier.finite_source (n+1) v
    let a := root p
    have old : colour (edge p) (n+1) a = v := hp
    have ok := (return_iff (edge p) n a).mpr (by rw [← restrict (edge p) n,old]; exact test)
    obtain ⟨q,hq⟩ := Numbering.realizable (returning (edge p) a) a
    refine ⟨q,?_,(membership_eq_true q q).mpr ?_⟩
    · rw [hq]
      exact (ok a).symm.trans hp
    · rw [hq]
      exact HSet.mem_decorate.mpr ⟨a,Or.inr ⟨rfl,rfl⟩,rfl⟩

theorem self_negative (n : ℕ) (v : Stage n) :
    ∃ p : Checked, shadowAt (material p) n = v ∧ membership p p = false := by
  obtain ⟨p,h,terminal⟩ := Frontier.finite_bounded_source n v
  refine ⟨p,h,?_⟩
  exact Bool.eq_false_iff.mpr fun yes =>
    Frontier.eventual_bound_precludes_loop terminal ((membership_eq_true p p).mp yes)

/-- At positive depth, the same finite condition detects compatibility
with self-membership in arbitrary, even infinitely branching, hypersets. -/
theorem self_possible_material (n : ℕ) (v : Stage (n+1)) :
    (∃ x : HSet.{0}, shadowAt x (n+1) = v ∧ x ∈ x) ↔
      (∃ p : Checked, shadowAt (material p) (n+1) = v ∧ membership p p = true) := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    rw [self_possible_iff,shadowAt_compat,mem_shadowAt]
    exact ⟨x,hx,rfl⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨material p,hp,(membership_eq_true p p).mp e⟩
private theorem move {U V : Type*} (p : A → U) (q : A → V)
    (law : ∀ x a b, r x a → p a = p b → q a = q b) (y : B)
    (eq : Partition.children r p (f y) = Partition.children s (p ∘ f) y) :
    Partition.children r q (f y) = Partition.children s (q ∘ f) y := by
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    have inside : p a ∈ Partition.children s (p ∘ f) y := eq ▸
      (show p a ∈ Partition.children r p (f y) from ⟨a,ha,rfl⟩)
    obtain ⟨b,hb,e⟩ := inside
    exact ⟨b,hb,(law (f y) a (f b) ha e.symm).symm⟩
  · rintro ⟨b,hb,rfl⟩
    have inside : p (f b) ∈ Partition.children r p (f y) := eq.symm ▸
      (show p (f b) ∈ Partition.children s (p ∘ f) y from ⟨b,hb,rfl⟩)
    obtain ⟨a,ha,e⟩ := inside
    exact ⟨a,ha,law (f y) a (f b) ha e⟩


/-- A private numbering need only reflect and preserve equality of the
old readings. It need not agree with the new world's own numbering. -/
theorem reuse_codes {C : Type w} (n : ℕ) (c : A → C)
    (labels : ∀ x a b, r x a → (c a = c b ↔ colour r n a = colour r n b)) :
    Preserves r s f (n+1) ↔
      ∀ y, Partition.children r c (f y) = Partition.children s (c ∘ f) y := by
  rw [reuse_iff]
  exact ⟨fun h y => move r s f _ _ (fun x a b hx => (labels x a b hx).mpr) y (h y),
    fun h y => move r s f _ _ (fun x a b hx => (labels x a b hx).mp) y (h y)⟩

theorem reuse_refinement {C : Type w} {c : ℕ → A → C} (n : ℕ)
    (valid : Partition.Refinement r c) :
    Preserves r s f (n+1) ↔
      ∀ y, Partition.children r (c n) (f y) = Partition.children s (c n ∘ f) y :=
  reuse_codes r s f n (c n) (fun _ a b _ => valid.stage n a b)

open Mettapedia.Data.SupportRevision

/-- All labels not visible at the end of any old edge may coalesce.
An unused vertex in a visible class must keep the class. -/
theorem reuse_tag (n : ℕ) :
    let k := tag r (colour r n)
    Preserves r s f (n+1) ↔
      ∀ y, Partition.children r k (f y) = Partition.children s (k ∘ f) y := by
  apply reuse_codes
  intro x a b ha
  have seen : Seen r (colour r n) (colour r n a) := ⟨x,a,ha,rfl⟩
  exact ⟨recover r _ seen,fun eq => by unfold tag; rw [eq]⟩

/-- Necessary even if the receiver may apply arbitrary postprocessing
to the new row images. Testing all replacements on the old vertices
alone suffices for necessity. -/
theorem least_labels (n : ℕ) {C : Type w} (d : A → C) :
    (∃ test : (A → Set C) → Prop, ∀ t : A → A → Prop,
      test (view d t) ↔ Preserves r t id (n+1)) ↔
    ∀ a b, d a = d b → tag r (colour r n) a = tag r (colour r n) b := by
  simp_rw [reuse_iff]
  exact sufficient_iff r (colour r n) d

end Mettapedia.SetTheory.Hyperuniverse.Revision
