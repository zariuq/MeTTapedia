module

public import Mettapedia.SetTheory.Hyperuniverse.Observation
public import Mettapedia.SetTheory.Profiles.ProfileGraphReadoutPresentations

/-!
# Explaining a material comparison by partitions

A classifier need not number its classes canonically. One round interns
the *sets* of successor classes. Its equality kernel, not its numbering,
computes a stage of the compact observation. A positive witness needs
only a stable refinement, not a greatest partition. The two forms of
evidence have different validation obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.Partition

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Set TopologicalSpace

universe u v
variable {A : Type u} {C : Type v} {r : A → A → Prop}

/-- Only the image is relevant: the same class can occur repeatedly. -/
def children (r : A → A → Prop) (c : A → C) (x : A) : Set C :=
  c '' {y | r x y}

def Stable (r : A → A → Prop) (c : A → C) : Prop :=
  ∀ x y, c x = c y → children r c x = children r c y

theorem Stable.sound {c : A → C} (h : Stable r c) {a b : A} (e : c a = c b) :
    HSet.decorate r a = HSet.decorate r b := by
  apply HSet.bisimilar_iff_decorate_eq.mp
  refine ⟨fun x y => c x = c y, ?_, e⟩
  intro x y he
  constructor
  · intro z hz
    have mem : c z ∈ children r c y := h x y he ▸
      (show c z ∈ children r c x from ⟨z, hz, rfl⟩)
    obtain ⟨w, hw, same⟩ := mem
    exact ⟨w, hw, same.symm⟩
  · intro w hw
    have mem : c w ∈ children r c x := (h x y he).symm ▸
      (show c w ∈ children r c y from ⟨w, hw, rfl⟩)
    exact mem

theorem Stable.member {c : A → C} (h : Stable r c) {a b : A}
    (hit : c a ∈ children r c b) : HSet.decorate r a ∈ HSet.decorate r b := by
  obtain ⟨z, hz, same⟩ := hit
  exact HSet.mem_decorate.mpr ⟨z, hz, h.sound same⟩

structure Refinement (r : A → A → Prop) (c : ℕ → A → C) : Prop where
  start : ∀ a b, c 0 a = c 0 b
  step : ∀ n a b, c (n+1) a = c (n+1) b ↔ children r (c n) a = children r (c n) b

variable {c : ℕ → A → C}

private theorem child_map {D : Type*} (f : A → C) (g : A → D)
    (keep : ∀ a b, f a = f b → g a = g b) {a b : A}
    (same : children r f a = children r f b) :
    children r g a ⊆ children r g b := by
  rintro _ ⟨x, hx, rfl⟩
  have h : f x ∈ children r f a := ⟨x, hx, rfl⟩
  rw [same] at h
  obtain ⟨y, hy, eq⟩ := h
  exact ⟨y, hy, keep _ _ eq⟩

private theorem next (a : A) (n : ℕ) :
    (shadowAt (HSet.decorate r a) (n+1) : Set (Stage n)) =
      children r (fun x => shadowAt (HSet.decorate r x) n) a := by
  ext s
  rw [mem_shadowAt]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨b, hb, rfl⟩ := HSet.mem_decorate.mp hy
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, HSet.mem_decorate.mpr ⟨b, hb, rfl⟩, rfl⟩


/-- Walking a common unary prefix consumes exactly one level per edge.
The singleton condition concerns successor support, not port numbers. -/
theorem unary (n : ℕ) {x y a b : A}
    (left : ∀ t, r x t ↔ t = a) (right : ∀ t, r y t ↔ t = b) :
    shadowAt (HSet.decorate r x) (n+1) = shadowAt (HSet.decorate r y) (n+1) ↔
      shadowAt (HSet.decorate r a) n = shadowAt (HSet.decorate r b) n := by
  have one {s t : A} (h : ∀ w, r s w ↔ w = t) :
      (shadowAt (HSet.decorate r s) (n+1) : Set (Stage n)) =
        {shadowAt (HSet.decorate r t) n} := by
    rw [next]
    have singleton : {w | r s w} = {t} := Set.ext h
    rw [children, singleton, Set.image_singleton]
  constructor
  · intro eq
    have same := one left
    rw [eq, one right] at same
    exact (Set.singleton_eq_singleton_iff.mp same).symm
  · intro eq
    apply Compacts.ext
    rw [one left, one right, eq]

theorem dead_end (n : ℕ) (x : A) :
    (shadowAt (HSet.decorate r x) (n+1) : Set (Stage n)) = ∅ ↔ ¬ ∃ y, r x y := by
  rw [next, children, Set.image_eq_empty]
  exact Set.eq_empty_iff_forall_notMem.trans not_exists.symm

theorem Refinement.stage (h : Refinement r c) (n : ℕ) (x y : A) :
    c n x = c n y ↔
      shadowAt (HSet.decorate r x) n = shadowAt (HSet.decorate r y) n := by
  induction n generalizing x y with
  | zero => exact iff_of_true (h.start x y) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [h.step]
    constructor
    · intro same
      apply Compacts.ext
      rw [next, next]
      exact Subset.antisymm (child_map _ _ (fun a b => (ih a b).mp) same)
        (child_map _ _ (fun a b => (ih a b).mp) same.symm)
    · intro e
      have same := congrArg (fun t : Stage (n+1) => (t : Set (Stage n))) e
      rw [next, next] at same
      exact Subset.antisymm (child_map _ _ (fun a b => (ih a b).mpr) same)
        (child_map _ _ (fun a b => (ih a b).mpr) same.symm)


theorem Refinement.stopped (h : Refinement r c) {n : ℕ} (fixed : c (n+1) = c n) :
    Stable r (c n) := by
  intro a b e
  apply (h.step n a b).mp
  rwa [fixed]

theorem Refinement.complete (h : Refinement r c) {n : ℕ} (fixed : c (n+1) = c n)
    (a b : A) : c n a = c n b ↔ HSet.decorate r a = HSet.decorate r b :=
  ⟨(h.stopped fixed).sound, fun e => (h.stage n a b).mpr (congrArg (fun x => shadowAt x n) e)⟩

theorem Refinement.missing (h : Refinement r c) {n : ℕ} {a b : A}
    (miss : c n a ∉ children r (c n) b) : HSet.decorate r a ∉ HSet.decorate r b := by
  intro mem
  obtain ⟨z, hz, eq⟩ := HSet.mem_decorate.mp mem
  exact miss ⟨z, hz, (h.stage n z a).mpr (congrArg (fun x => shadowAt x n) eq)⟩

theorem Refinement.member_iff (h : Refinement r c) {n : ℕ} (fixed : c (n+1) = c n)
    (a b : A) : c n a ∈ children r (c n) b ↔ HSet.decorate r a ∈ HSet.decorate r b := by
  refine ⟨(h.stopped fixed).member, ?_⟩
  intro mem
  obtain ⟨z, hz, eq⟩ := HSet.mem_decorate.mp mem
  exact ⟨z, hz, (h.complete fixed z a).mpr eq⟩


/-- The accessibility iteration from the empty set computes exactly
which queries are already isolated against arbitrary completions. -/
def ready (r : A → A → Prop) : ℕ → A → Prop
  | 0, _ => False
  | n+1, a => ∀ b, r a b → ready r n b

theorem ready_iff (n : ℕ) (a : A) :
    ready r n a ↔ IdentifiedAt n (HSet.decorate r a) := by
  induction n generalizing a with
  | zero => exact iff_of_false id (not_identifiedAt_zero _)
  | succ n ih =>
    rw [ready, identifiedAt_succ]
    constructor
    · intro h z hz
      obtain ⟨b,hb,rfl⟩ := HSet.mem_decorate.mp hz
      exact (ih b).mp (h b hb)
    · intro h b hb
      exact (ih b).mpr (h _ (HSet.mem_decorate.mpr ⟨b,hb,rfl⟩))

theorem ready_exact (n : ℕ) (a : A) :
    ready r n a ↔ ∀ x : HSet.{u}, shadowAt (HSet.decorate r a) n ∈
      (shadowAt x (n+1) : Set (Stage n)) ↔ HSet.decorate r a ∈ x :=
  (ready_iff n a).trans (tests_membership_at_iff ..).symm

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations

/-- Agreement of the independent, pair-removal decision procedure with
the compact reading on validated finite graphs, including cycles. -/
theorem finite_test (x y : Checked) :
    membership x y = true ↔ member (shadow (material x)) (shadow (material y)) := by
  rw [membership_eq_true]
  constructor
  · exact member_shadow_of_mem
  · intro test
    rw [show material x = HSet.decorate (edge x) (root x) from rfl,
        show material y = HSet.decorate (edge y) (root y) from rfl,
        shadow_decorate, shadow_decorate] at test
    obtain ⟨z, hz, bis⟩ := member_approx_iff_bisimilar.mp test
    exact HSet.mem_decorate.mpr ⟨z, hz, HSet.bisimilar_iff_decorate_eq.mp bis.symm⟩

end Mettapedia.SetTheory.Hyperuniverse.Partition

end
