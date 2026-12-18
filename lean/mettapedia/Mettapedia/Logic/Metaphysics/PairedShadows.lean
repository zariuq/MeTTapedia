module

public import Mettapedia.Logic.Metaphysics.UltrainfiniteInnerDiversity
public import Mettapedia.Logic.Metaphysics.UltrainfiniteShadowsCantor

/-! # What two paths disclose without names

A single change of coordinates acts on both paths. At fixed lengths their
common prefix is a complete invariant. The constructive direction builds
the relabelling, rather than enumerating all tree permutations.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.PairedShadows
open Ultrainfinite

abbrev Path := List Bool

def common : Path → Path → ℕ
  | i :: x, j :: y => if i = j then common x y + 1 else 0
  | _, _ => 0

def graft (bit : Bool) (f g : Path → Bool) : Path → Bool
  | [] => bit
  | i :: xs => if i then g xs else f xs

theorem single (x y : Path) (h : x.length = y.length) :
    ∃ s, swapAt s x = y := by
  induction x generalizing y with
  | nil => exact ⟨fun _ => false, by simpa [swapAt] using h.symm⟩
  | cons i x ih =>
    cases y with
    | nil => simp at h
    | cons j y =>
      obtain ⟨s,e⟩ := ih y (by simpa using h)
      exact ⟨graft (i ^^ j) s s, by cases i <;> cases j <;> simp [swapAt,graft,e]⟩

theorem align (x y u v : Path) (hx : x.length = u.length)
    (hy : y.length = v.length) (h : common x y = common u v) :
    ∃ s, swapAt s x = u ∧ swapAt s y = v := by
  induction x generalizing y u v with
  | nil =>
    obtain rfl : u = [] := by simpa using hx.symm
    obtain ⟨s,e⟩ := single y v hy
    exact ⟨s,rfl,e⟩
  | cons i x ih =>
    cases u with
    | nil => simp at hx
    | cons a u =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      cases y with
      | nil =>
        obtain rfl : v = [] := by simpa using hy.symm
        obtain ⟨s,e⟩ := single (i::x) (a::u) (by simp [hx])
        exact ⟨s,e,rfl⟩
      | cons j y =>
        cases v with
        | nil => simp at hy
        | cons b v =>
          simp only [List.length_cons, Nat.succ.injEq] at hy
          by_cases eq : i = j
          · subst j
            obtain rfl : a = b := by by_contra ne; simp [common,ne] at h
            obtain ⟨s,e,f⟩ := ih y u v hx hy (by simpa [common] using h)
            exact ⟨graft (i ^^ a) s s, by cases i <;> cases a <;> simp [swapAt,graft,e,f]⟩
          · have ne : a ≠ b := by intro e; simp [common,e,eq] at h
            obtain ⟨s,e⟩ := single x u hx
            obtain ⟨t,f⟩ := single y v hy
            refine ⟨graft (i ^^ a) (if i then t else s) (if i then s else t), ?_⟩
            cases i <;> cases j <;> cases a <;> cases b <;>
              simp_all only [swapAt, graft, Bool.false_eq_true, Bool.true_eq_false,
                ne_eq, not_true_eq_false, Bool.false_xor, Bool.xor_false, Bool.true_xor,
                Bool.not_true, ite_true, ite_false, and_self]

theorem common_swap (s : Path → Bool) (x y : Path) :
    common (swapAt s x) (swapAt s y) = common x y := by
  induction x generalizing s y with
  | nil => simp [common, swapAt]
  | cons i x ih =>
    cases y with
    | nil => simp [common, swapAt]
    | cons j y =>
      by_cases h : i = j
      · subst j; simp [common, swapAt, ih]
      · have ne : (i ^^ s []) ≠ (j ^^ s []) := by
          intro e
          apply h
          simpa only [xor_xor_cancel] using congrArg (· ^^ s []) e
        simp [common,swapAt,ne,h]

/-- Images of the two children determine the swap at a node. -/
theorem relabel (π : Equiv.Perm Path) (aut : π ∈ treeAut) :
    ∃ s, ∀ x, π x = swapAt s x := by
  have edges (p : Path) (b : Bool) : ∃ c, π (p ++ [b]) = π p ++ [c] :=
    (aut p _).mp ⟨b, rfl⟩
  choose edge eq using edges
  refine ⟨fun p => edge p false, ?_⟩
  intro x
  induction x using List.reverseRecOn with
  | nil =>
    change π [] = []
    have root (y : Path) (h : π [] = y) : y = [] := by
      induction y using List.reverseRecOn with
      | nil => rfl
      | append_singleton p b _ =>
        obtain ⟨q,r⟩ := π.surjective p
        have := (aut q []).mpr ⟨b, by rw [r,h]⟩
        obtain ⟨_,bad⟩ := this
        simp at bad
    exact root _ rfl
  | append_singleton p b ih =>
    have diff : edge p true ≠ edge p false := by
      intro h
      have := π.injective ((eq p true).trans ((congrArg (fun c => π p ++ [c]) h).trans
        (eq p false).symm))
      simp at this
    rw [eq, swapAt_append, ih]
    cases b
    · simp
    · cases e : edge p true <;> cases f : edge p false <;> simp_all

theorem orbit_iff (x y u v : Path) (hx : x.length = u.length) (hy : y.length = v.length) :
    (∃ π ∈ treeAut, π x = u ∧ π y = v) ↔ common x y = common u v := by
  constructor
  · rintro ⟨π,h,rfl,rfl⟩
    obtain ⟨s,e⟩ := relabel π h
    rw [e, e, common_swap]
  · intro h
    obtain ⟨s,a,b⟩ := align x y u v hx hy h
    exact ⟨swapPerm s, swapPerm_mem_treeAut s, a, b⟩

theorem prefix_matters :
    ¬ ∃ π ∈ treeAut, π [false,false] = [false,false] ∧ π [false,true] = [true,false] := by
  rw [orbit_iff [false,false] [false,true] [false,false] [true,false] rfl rfl]
  decide

theorem common_le (x y : Path) : common x y ≤ x.length := by
  induction x generalizing y with
  | nil => simp [common]
  | cons i x ih =>
    cases y with
    | nil => simp [common]
    | cons j y => simp [common]; split <;> simp [ih]

def sample (k : ℕ) (f : ℕ → Bool) : Path := List.ofFn (depth k f)

theorem sample_take (m n : ℕ) (h : m ≤ n) (f : ℕ → Bool) :
    (sample n f).take m = sample m f := by
  apply List.ext_getElem
  · simp [sample,h]
  · intros; simp [sample,depth]

theorem truncate_common (m : ℕ) (x y : Path) :
    common (x.take m) (y.take m) = min m (common x y) := by
  induction m generalizing x y with
  | zero => simp [common]
  | succ m ih =>
    cases x <;> cases y <;> simp [common,ih]
    split <;> omega

theorem coherent (m n : ℕ) (h : m ≤ n) (f g : ℕ → Bool) :
    common (sample m f) (sample m g) = min m (common (sample n f) (sample n g)) := by
  rw [← truncate_common, sample_take m n h, sample_take m n h]

abbrev Twins (k : ℕ) := {z : Path × Path // z.1.length = k ∧ z.2.length = k}

def rank {k : ℕ} (p : Twins k) : Fin (k+1) :=
  ⟨common p.val.1 p.val.2, Nat.lt_succ_of_le ((common_le ..).trans_eq p.property.1)⟩

theorem onto (k : ℕ) (i : Fin (k+1)) : ∃ p : Twins k, rank p = i := by
  induction k with
  | zero =>
    exact ⟨⟨([],[]),rfl,rfl⟩, Fin.ext (by omega)⟩
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      let x := List.replicate k false
      exact ⟨⟨(false :: x, true :: x), by simp [x]⟩, rfl⟩
    | succ i =>
      obtain ⟨⟨⟨x,y⟩,hx,hy⟩,e⟩ := ih i
      refine ⟨⟨(false :: x, false :: y), ?_⟩, ?_⟩
      · exact ⟨congrArg Nat.succ hx, congrArg Nat.succ hy⟩
      · exact Fin.ext (congrArg Nat.succ (congrArg Fin.val e))

theorem exact_key {k : ℕ} (x y : Twins k) :
    rank x = rank y ↔
      ∃ π ∈ treeAut, π x.val.1 = y.val.1 ∧ π x.val.2 = y.val.2 := by
  rw [orbit_iff _ _ _ _ (x.property.1.trans y.property.1.symm)
    (x.property.2.trans y.property.2.symm)]
  exact Fin.ext_iff

/-- Only renaming-invariant clients can use an unnamed orbit table. -/
theorem compress_iff {k : ℕ} {V : Type*} (p : Twins k → V) :
    (∃! f : Fin (k+1) → V, ∀ x, f (rank x) = p x) ↔
      ∀ x y, (∃ π ∈ treeAut, π x.val.1 = y.val.1 ∧ π x.val.2 = y.val.2) →
        p x = p y := by
  constructor
  · rintro ⟨f,h,_⟩ x y e
    rw [← h, ← h y, (exact_key x y).mpr e]
  · intro inv
    choose rep h using onto k
    refine ⟨fun i => p (rep i), fun x => inv _ _ ((exact_key ..).mp (h _)), ?_⟩
    intro g eq
    funext i
    exact (congrArg g (h i).symm).trans (eq _)

end Mettapedia.Logic.Metaphysics.PairedShadows
