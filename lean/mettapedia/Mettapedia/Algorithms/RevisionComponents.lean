module

public import Mettapedia.Algorithms.RevisionPacking

/-!
# Disconnected components of a weighted evidence problem

Keeping a maximal family for every possible future withdrawal may cost
exponential space even when all offers are compatible. With disjoint
support alphabets, select the local winners before taking the product.
The observation retains all tied occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.RevisionPacking.Policy

variable {α ι : Type*}

def cross (left right : List (List α)) :=
  left.flatMap fun xs => right.map (xs ++ ·)

theorem mem_cross (left right : List (List α)) (zs : List α) :
    zs ∈ cross left right ↔ ∃ xs ∈ left, ∃ ys ∈ right, xs ++ ys = zs := by
  simp [cross]

theorem filter_cross (left right : List (List α)) (f g h : List α → Bool)
    (distribution : ∀ xs ∈ left, ∀ ys ∈ right, f (xs ++ ys) = (g xs && h ys)) :
    (cross left right).filter f = cross (left.filter g) (right.filter h) := by
  induction left with
  | nil => simp [cross]
  | cons xs rest ih =>
    have step := ih fun x hx => distribution x (by simp [hx])
    simp only [cross,List.flatMap_cons,List.filter_append,List.filter_map,
      List.filter_cons] at step ⊢
    rw [step]
    have fpart := List.filter_congr (l := right)
      (p := f ∘ (xs ++ ·)) (q := fun ys => g xs && h ys)
      fun ys hy => distribution xs List.mem_cons_self ys hy
    rw [fpart]
    by_cases keep : g xs = true <;> simp [keep]

variable [DecidableEq ι] (p : Policy α ι)

theorem support_append (xs ys : List α) :
    p.support (xs ++ ys) = p.support xs ∪ p.support ys := by
  ext i
  simp [mem_support, or_and_right, exists_or]

omit [DecidableEq ι] in
theorem mass_append (xs ys : List α) :
    p.mass (xs ++ ys) = p.mass xs + p.mass ys := by
  simp [mass]

theorem grow_cross (a : α) (left right : List (List α))
    (ok : ∀ ys ∈ right, Disjoint (p.needs a) (p.support ys)) :
    p.grow a (cross left right) = cross (p.grow a left) right := by
  have lift := filter_cross left right (p.permit a) (p.permit a) (fun _ => true) (by
    intro xs _ ys hy
    simp [permit,support_append,ok ys hy])
  simp only [List.filter_true] at lift
  rw [grow,lift,grow]
  simp [cross,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem all_components (left right : List α) (ok : Disjoint (p.support left) (p.support right)) :
    p.all (left ++ right) = cross (p.all left) (p.all right) := by
  induction left with
  | nil => simp [all,cross]
  | cons a xs ih =>
    rw [support_cons,Finset.disjoint_union_left] at ok
    rw [List.cons_append,all,all,ih ok.2]
    apply grow_cross
    intro ys mem
    have sub := ((p.admissible ..).mp mem).1
    apply ok.1.mono_right
    intro i hi
    obtain ⟨b,hb,h⟩ := (p.mem_support ..).mp hi
    exact (p.mem_support ..).mpr ⟨b,sub.subset hb,h⟩

theorem winners_cross (left right : List (List α)) (live : Finset ι) :
    p.winners (cross left right) live = cross (p.winners left live) (p.winners right live) := by
  apply filter_cross
  intro xs hx ys hy
  rw [Bool.eq_iff_iff, Bool.and_eq_true, wins_iff, wins_iff, wins_iff, support_append,
    Finset.union_subset_iff, mass_append]
  constructor
  · rintro ⟨⟨sx,sy⟩,best⟩
    refine ⟨⟨sx,?_⟩,⟨sy,?_⟩⟩
    · intro zs hz sub
      have h := best (zs++ys) ((mem_cross ..).mpr ⟨zs,hz,ys,hy,rfl⟩) (by
        rw [support_append]; exact Finset.union_subset sub sy)
      simpa [mass_append] using h
    · intro zs hz sub
      have h := best (xs++zs) ((mem_cross ..).mpr ⟨xs,hx,zs,hz,rfl⟩) (by
        rw [support_append]; exact Finset.union_subset sx sub)
      simpa [mass_append] using h
  rintro ⟨⟨sx,bx⟩,⟨sy,by'⟩⟩
  refine ⟨⟨sx,sy⟩,?_⟩
  intro zs hz sub
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_cross ..).mp hz
  rw [support_append,Finset.union_subset_iff] at sub
  rw [mass_append]
  exact add_le_add (bx u hu sub.1) (by' v hv sub.2)

theorem factor (left right : List α) (live : Finset ι)
    (ok : Disjoint (p.support left) (p.support right)) :
    p.winners (p.build (left ++ right)) live =
      cross (p.winners (p.build left) live) (p.winners (p.build right) live) := by
  simp only [exact_winners, all_components p left right ok, winners_cross]

theorem cardinality (offers : List α) (ok : offers.Pairwise p.separate) :
    (p.all offers).length = 2 ^ offers.length := by
  induction offers with
  | nil => simp [all]
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ok
    have same : (p.all xs).filter (p.permit a) = p.all xs := by
      apply List.filter_eq_self.mpr
      intro ys member
      apply decide_eq_true
      exact (p.compatible ..).mpr fun y hy =>
        first y (((p.admissible ..).mp member).1.subset hy)
    simp [all,grow,same,ih rest,pow_succ,Nat.mul_two]

end Mettapedia.Algorithms.RevisionPacking.Policy
