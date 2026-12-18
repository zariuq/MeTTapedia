module

public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Traversal of occurrences and equivalence classes

A typed member is observed at its instantiated sort. A bag or vector
visits every occurrence. A set retains a representative of every class
of the declared equality. Replacing the representatives in a universal
test requires that test to respect the equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PremiseValues

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

structure Classes (α : Type) where
  relation : Setoid α
  same : α → α → Bool
  compares : ∀ a b, same a b ↔ relation.r a b

namespace Classes

variable {α : Type} (C : Classes α)

def equality [DecidableEq α] : Classes α :=
  ⟨⟨Eq,eq_equivalence⟩,fun a b => decide (a = b),fun _ _ => decide_eq_true_iff⟩

/-- Retain the final occurrence of a class. A caller selecting a
particular position sees an actual occurrence of the supplied list. -/
def distinct : List α → List α
  | [] => []
  | x :: xs =>
    let ys := distinct xs
    if ys.any (C.same x) then ys else x :: ys

def visits (k : CollType) (xs : List α) : List α :=
  if k == .hashSet then C.distinct xs else xs

theorem sublist (xs : List α) : (C.distinct xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih.cons _
    · exact ih.cons_cons _

theorem unique (xs : List α) :
    (C.distinct xs).Pairwise (fun a b => ¬ C.relation.r a b) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i no
      exact .cons (fun y mem same => no (List.any_eq_true.mpr ⟨y,mem,(C.compares _ _).mpr same⟩)) ih

theorem classes (xs : List α) (x : α) (h : x ∈ xs) :
    ∃ y ∈ C.distinct xs, C.relation.r x y := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    rw [distinct]
    rcases List.mem_cons.mp h with rfl | inside
    · split
      · rename_i some
        obtain ⟨y,m,eq⟩ := List.any_eq_true.mp some
        exact ⟨y,m,(C.compares _ _).mp eq⟩
      · exact ⟨_,List.mem_cons_self,C.relation.iseqv.refl _⟩
    · obtain ⟨y,m,eq⟩ := ih inside
      split
      · exact ⟨y,m,eq⟩
      · exact ⟨y,List.mem_cons_of_mem _ m,eq⟩

theorem universal (k : CollType) (xs : List α) (P : α → Prop)
    (respects : ∀ x y, C.relation.r x y → P y → P x) :
    (∀ x ∈ C.visits k xs, P x) ↔ (∀ x ∈ xs, P x) := by
  unfold visits
  split
  · constructor
    · intro seen x h
      obtain ⟨y,m,eq⟩ := C.classes xs x h
      exact respects _ _ eq (seen _ m)
    · exact fun seen x h => seen _ ((C.sublist xs).subset h)
  · exact Iff.rfl

theorem set (x : α) : C.visits .hashSet [x,x] = [x] := by
  have same := (C.compares x x).mpr (C.relation.iseqv.refl _)
  simp [visits,distinct,same]

theorem bag (xs : List α) : C.visits .hashBag xs = xs := rfl
theorem vector (xs : List α) : C.visits .vec xs = xs := rfl

/-- If two different elements are identified, an observation which
asks for one specific representative need not be well defined on
classes. -/
theorem distinguishing {x y : α} (same : C.relation.r x y) (different : x ≠ y) :
    (∀ a ∈ C.visits .hashSet [x,y], a = y) ∧ ¬ (∀ a ∈ [x,y], a = y) := by
  have e := (C.compares _ _).mpr same
  simp [visits,distinct,e,different]

/-- For the representative traversal on sets, permutation invariance over all lists is
equivalent to the tested predicate respecting the declared equality. -/
theorem permutation_iff_respects (P : α → Prop) :
    (∀ xs ys : List α, xs.Perm ys →
      ((∀ a ∈ C.visits .hashSet xs, P a) ↔ (∀ a ∈ C.visits .hashSet ys, P a))) ↔
    (∀ x y, C.relation.r x y → P y → P x) := by
  constructor
  · intro h x y e
    have xy := (C.compares x y).mpr e
    have yx := (C.compares y x).mpr (C.relation.iseqv.symm e)
    simpa [visits, distinct, xy, yx] using (h [x, y] [y, x] (.swap _ _ _)).mp
  · intro respects xs ys perm
    rw [C.universal .hashSet xs P respects, C.universal .hashSet ys P respects]
    simp only [perm.mem_iff]

/-- Lists with the same represented classes have the same verdict under `visits .hashSet`
if and only if the tested predicate respects the declared equality. -/
theorem extensional_iff_respects (P : α → Prop) :
    (∀ xs ys : List α,
      (∀ a, (∃ x ∈ xs, C.relation.r a x) ↔ (∃ y ∈ ys, C.relation.r a y)) →
      ((∀ a ∈ C.visits .hashSet xs, P a) ↔ (∀ a ∈ C.visits .hashSet ys, P a))) ↔
    (∀ x y, C.relation.r x y → P y → P x) := by
  constructor
  · intro h
    apply (C.permutation_iff_respects P).mp
    intro xs ys perm
    exact h xs ys (fun _ => by simp only [perm.mem_iff])
  · intro respects xs ys eq
    rw [C.universal .hashSet xs P respects, C.universal .hashSet ys P respects]
    constructor
    · intro h y hy
      obtain ⟨x, hx, e⟩ := (eq y).mpr ⟨y, hy, C.relation.iseqv.refl y⟩
      exact respects y x e (h x hx)
    · intro h x hx
      obtain ⟨y, hy, e⟩ := (eq x).mp ⟨x, hx, C.relation.iseqv.refl x⟩
      exact respects x y e (h y hy)

/-- Transporting `Classes.distinct` along any map that preserves and reflects equivalence. -/
theorem distinct_map {β : Type} (D : Classes β) (f : α → β)
    (hPres : ∀ x y, D.relation.r (f x) (f y) ↔ C.relation.r x y) (xs : List α) :
    D.distinct (xs.map f) = (C.distinct xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, Classes.distinct, ih]
      have hAny : ((C.distinct xs).map f).any (D.same (f x)) = (C.distinct xs).any (C.same x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_map, D.compares, C.compares]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hR⟩
          exact ⟨y, hy, (hPres x y).mp hR⟩
        · rintro ⟨y, hy, hR⟩
          exact ⟨f y, ⟨y, hy, rfl⟩, (hPres x y).mpr hR⟩
      rw [hAny]
      split <;> simp

theorem visits_map {β : Type} (D : Classes β) (f : α → β)
    (hPres : ∀ x y, D.relation.r (f x) (f y) ↔ C.relation.r x y) (k : CollType) (xs : List α) :
    D.visits k (xs.map f) = (C.visits k xs).map f := by
  unfold Classes.visits
  split
  · exact C.distinct_map D f hPres xs
  · rfl

/-- Taking the image of a set of representatives and deduplicating in the target agrees with
mapping the original list and deduplicating there for every input if and only if the map
preserves the declared equivalence. -/
theorem image_iff_preserves {β : Type} (D : Classes β) (f : α → β) :
    (∀ xs, D.distinct ((C.distinct xs).map f) = D.distinct (xs.map f)) ↔
      (∀ x y, C.relation.r x y → D.relation.r (f x) (f y)) := by
  constructor
  · intro step x y h
    by_contra no
    have e := (C.compares _ _).mpr h
    have d := mt (D.compares _ _).mp no
    simpa [Classes.distinct, e, d] using step [x, y]
  · intro pres xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Classes.distinct, List.map_cons]
      split
      · rename_i h
        obtain ⟨y, mem, eq⟩ := List.any_eq_true.mp h
        have hy : y ∈ xs := (C.sublist xs).subset mem
        obtain ⟨z, hz, hzy⟩ := D.classes (xs.map f) (f y) (List.mem_map.mpr ⟨_, hy, rfl⟩)
        have hit := List.any_eq_true.mpr ⟨z, hz, (D.compares _ _).mpr
          (D.relation.iseqv.trans (pres x y ((C.compares _ _).mp eq)) hzy)⟩
        rw [ih, Classes.distinct, ite_eq_left hit]
      · simp only [List.map_cons, Classes.distinct, ih]

/-- Mapping the original representatives and keeping exactly their ordered slots works for
every input if and only if the map both preserves and reflects equivalence. -/
theorem exact_visits_iff {β : Type} (D : Classes β) (f : α → β) :
    (∀ xs, D.distinct (xs.map f) = (C.distinct xs).map f) ↔
      (∀ x y, D.relation.r (f x) (f y) ↔ C.relation.r x y) := by
  refine ⟨?_, fun h => C.distinct_map D f h⟩
  intro step x y
  have n := congrArg List.length (step [x, y])
  constructor
  · intro h
    by_contra no
    have d := (D.compares _ _).mpr h
    have e := mt (C.compares _ _).mp no
    simp [Classes.distinct, e, d] at n
  · intro h
    by_contra no
    have e := (C.compares _ _).mpr h
    have d := mt (D.compares _ _).mp no
    simp [Classes.distinct, e, d] at n

end Classes

#print axioms Classes.permutation_iff_respects
#print axioms Classes.extensional_iff_respects
#print axioms Classes.image_iff_preserves
#print axioms Classes.exact_visits_iff

end Mettapedia.GSLT.Compilation.Correctness.PremiseValues
