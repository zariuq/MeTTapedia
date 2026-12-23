module

public import Mettapedia.SetTheory.Hyperuniverse.Finite
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# All one-step refinements of a finite membership report

The inverse image of a *direct image* on sets is a family of
nonempty subsets of fibres. In the compact membership tower this
classifies the next reports, including splits of one visible child.
It is not enough to pick one lift of each child.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.RefinementChoices

open Set TopologicalSpace TopologicalSpace.Compacts

section Image
variable {A B : Type*} (f : A → B) (s : Set B)

abbrev Over (b : B) := {a : A // f a = b}
abbrev Part (b : B) := {u : Set (Over f b) // u ≠ ∅}
abbrev Lift := {t : Set A // f '' t = s}

def split (t : Lift f s) (b : s) : Part f b.val :=
  ⟨{a | a.val ∈ t.val}, by
    have mem : b.val ∈ f '' t.val := t.property.symm ▸ b.property
    obtain ⟨a,ha,e⟩ := mem
    exact Set.nonempty_iff_ne_empty.mp ⟨⟨a,e⟩,ha⟩⟩

def join (parts : (b : s) → Part f b.val) : Lift f s :=
  ⟨{a | ∃ b : s, ∃ x ∈ (parts b).val, x.val = a}, by
    ext b
    constructor
    · rintro ⟨a,⟨c,x,_,rfl⟩,rfl⟩
      exact x.property.symm ▸ c.property
    · intro hb
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (parts ⟨b,hb⟩).property
      exact ⟨_,⟨⟨b,hb⟩,x,hx,rfl⟩,x.property⟩⟩

def choices : Lift f s ≃ ((b : s) → Part f b.val) where
  toFun := split f s
  invFun := join f s
  left_inv t := by
    apply Subtype.ext
    ext a
    constructor
    · rintro ⟨b,x,h,rfl⟩
      exact h
    · intro h
      have ha : f a ∈ s := t.property ▸ mem_image_of_mem f h
      exact ⟨⟨f a,ha⟩,⟨a,rfl⟩,h,rfl⟩
  right_inv parts := by
    funext b
    apply Subtype.ext
    ext a
    constructor
    · rintro ⟨c,x,h,e⟩
      have bc : c = b := Subtype.ext (x.property.symm.trans ((congrArg f e).trans a.property))
      subst c
      exact (Subtype.ext e : x = a) ▸ h
    · exact fun h => ⟨b,a,h,rfl⟩

theorem count_part [Finite A] (b : B) :
    Nat.card (Part f b) = 2 ^ Nat.card (Over f b) - 1 := by
  classical
  let _ := Fintype.ofFinite (Over f b)
  unfold Part
  simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_set]

end Image

abbrev Next (n : ℕ) (s : Stage n) := Over (bond n) s

/-- Each combinatorial lift is realized by a coherent thread.
Conversely no coherent observation can move to another fibre. -/
theorem realizable {n : ℕ} (s : Stage n) (t : Stage (n+1)) :
    bond n t = s ↔ ∃ p, proj n p = s ∧ proj (n+1) p = t := by
  constructor
  · intro h
    let p := stagePoint (n+1) t
    have e : proj (n+1) p = t := stagePoint_proj _ _
    exact ⟨p, (p.compat n).symm.trans ((congrArg (bond n) e).trans h), e⟩
  · rintro ⟨p,rfl,rfl⟩
    exact p.compat n

def readLift (n : ℕ) (s : Stage (n+1)) :
    Next (n+1) s ≃ Lift (bond n) (s : Set (Stage n)) where
  toFun t := ⟨(t.val : Set (Stage (n+1))), by
    change (↑(bond (n+1) t.val) : Set (Stage n)) = _
    rw [t.property]⟩
  invFun u := ⟨⟨u.val,(Set.toFinite _).isCompact⟩, Compacts.ext u.property⟩
  left_inv _ := Subtype.ext (Compacts.ext rfl)
  right_inv _ := Subtype.ext rfl

noncomputable def refine (n : ℕ) (s : Stage (n+1)) :
    Next (n+1) s ≃ ((a : ↥(s : Set (Stage n))) → Part (bond n) a.val) :=
  (readLift n s).trans (choices (bond n) _)

noncomputable def count (n : ℕ) (s : Stage n) : ℕ := Nat.card (Next n s)

theorem count_zero (s : Stage 0) : count 0 s = 2 := by
  let e : Next 0 s ≃ Stage 1 :=
    ⟨Subtype.val, fun x => ⟨x,Subsingleton.elim _ _⟩,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype (Stage 1) := fintypeStage 1
  rw [count, Nat.card_congr e, Nat.card_eq_fintype_card, stage_card_succ 0]
  have h : Fintype.card (Stage 0) = 1 := Fintype.card_unique
  rw [h,pow_one]

open scoped Classical in
theorem count_succ (n : ℕ) (s : Stage (n+1)) :
    count (n+1) s = ∏ a : ↥(s : Set (Stage n)), (2 ^ count n a.val - 1) := by
  rw [count, Nat.card_congr (refine n s), Nat.card_pi]
  exact Finset.prod_congr rfl fun a _ => count_part (bond n) a.val

end Mettapedia.SetTheory.Hyperuniverse.RefinementChoices
