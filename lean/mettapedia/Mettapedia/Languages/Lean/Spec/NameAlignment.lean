module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Lean.Data.Name

/-!
# Aligning local name dictionaries across environments

Permute the receiving dictionary on a finite set of codes. The code
for the anonymous name stays fixed. A text lookup is unaffected.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

structure Dictionary (Code : Type) (reserved : Code) where
  name : Code → Lean.Name
  name_inj : Function.Injective name
  name_reserved : name reserved = .anonymous
  text : String → String

namespace Dictionary
variable {Code : Type} {reserved : Code}

/-- A finite family of names can have the same codes in both readings
precisely when each requested name is present in the receiver. The designated
code remains reserved for the anonymous name. -/
theorem align_iff (h j : Dictionary Code reserved) {used : Set Code} (finite : used.Finite) :
    (∃ σ : Equiv.Perm Code, σ reserved = reserved ∧ ∀ i ∈ used, j.name (σ i) = h.name i) ↔
      ∀ i ∈ used, ∃ d, j.name d = h.name i := by
  classical
  constructor
  · rintro ⟨σ, _, same⟩ i hi
    exact ⟨σ i, same i hi⟩
  intro present
  let S := insert (reserved : Code) used
  have : Finite S := (finite.insert _).to_subtype
  have choice : ∀ i : S, ∃ d, j.name d = h.name i.val := by
    rintro ⟨i, hi⟩
    rcases Set.mem_insert_iff.mp hi with same | actual
    · subst i
      exact ⟨reserved, j.name_reserved.trans h.name_reserved.symm⟩
    exact present i actual
  choose send means using choice
  have one : Function.Injective send := by
    intro a b same
    apply Subtype.ext
    apply h.name_inj
    rw [← means a, ← means b, same]
  obtain ⟨σ, agree⟩ := Equiv.Perm.exists_extending_pair
    (fun x : S => x.val) send Subtype.val_injective one
  have atCode (i : Code) (hi : i ∈ S) : j.name (σ i) = h.name i :=
    (congrArg j.name (agree ⟨i, hi⟩)).trans (means ⟨i, hi⟩)
  refine ⟨σ, j.name_inj ?_, fun i hi => atCode i (Set.mem_insert_of_mem _ hi)⟩
  exact (atCode reserved (Set.mem_insert _ _)).trans (h.name_reserved.trans j.name_reserved.symm)

/-- Read the same dictionary at new indices. -/
def relabel (j : Dictionary Code reserved) (σ : Equiv.Perm Code) (fixed : σ reserved = reserved) : Dictionary Code reserved :=
  { j with
    name := j.name ∘ σ
    name_inj := j.name_inj.comp σ.injective
    name_reserved := by simp [fixed, j.name_reserved] }

/-- Reversing the change of indices restores the entire host. -/
theorem relabel_inverse (j : Dictionary Code reserved) (σ : Equiv.Perm Code) (fixed : σ reserved = reserved) :
    relabel (relabel j σ fixed) σ.symm (σ.symm_apply_eq.mpr fixed.symm) = j := by
  cases j
  simp [relabel, Function.comp_def]

/-- Dependence on finite portions of both lookup tables. -/
def FiniteRead {α : Type} (f : Dictionary Code reserved → α) : Prop :=
  ∃ (names : Finset Code) (texts : Finset String), ∀ h j : Dictionary Code reserved,
    (∀ i ∈ names, h.name i = j.name i) → (∀ i ∈ texts, h.text i = j.text i) → f h = f j

namespace FiniteRead

theorem map {α β : Type} {f : Dictionary Code reserved → α} (a : FiniteRead f) (op : α → β) :
    FiniteRead (fun h => op (f h)) := by
  obtain ⟨N, S, agree⟩ := a
  exact ⟨N, S, fun h j hn hs => congrArg op (agree h j hn hs)⟩

theorem combine [DecidableEq Code] {α β : Type} {f : Dictionary Code reserved → α} {g : Dictionary Code reserved → β}
    (a : FiniteRead f) (b : FiniteRead g) : FiniteRead (fun h => (f h, g h)) := by
  obtain ⟨s,t,first⟩ := a
  obtain ⟨u,v,second⟩ := b
  refine ⟨s ∪ u, t ∪ v, ?_⟩
  intro h j symbols strings
  exact Prod.ext
    (first h j (fun i hi => symbols i (Finset.mem_union_left _ hi))
      (fun i hi => strings i (Finset.mem_union_left _ hi)))
    (second h j (fun i hi => symbols i (Finset.mem_union_right _ hi))
      (fun i hi => strings i (Finset.mem_union_right _ hi)))

/-- One permutation suffices for all parts of a finite reading. -/
theorem align {α : Type} {f : Dictionary Code reserved → α} (a : FiniteRead f) :
    ∃ (N : Finset Code) (S : Finset String), ∀ h j : Dictionary Code reserved,
      (∀ i ∈ N, ∃ d, j.name d = h.name i) →
      (∀ i ∈ S, h.text i = j.text i) →
      ∃ (σ : Equiv.Perm Code) (fixed : σ reserved = reserved), f h = f (relabel j σ fixed) := by
  obtain ⟨N, S, agree⟩ := a
  refine ⟨N, S, ?_⟩
  intro h j names texts
  obtain ⟨σ, fixed, same⟩ := (align_iff h j N.finite_toSet).mpr names
  exact ⟨σ, fixed, agree h (relabel j σ fixed) (fun i hi => (same i hi).symm) texts⟩

end FiniteRead


theorem unavailable (h j : Dictionary Code reserved) {i : Code}
    (absent : ∀ d, j.name d ≠ h.name i) :
    ¬ ∃ σ : Equiv.Perm Code, σ reserved = reserved ∧ j.name (σ i) = h.name i := by
  rintro ⟨σ, _, found⟩
  exact absent _ found

#print axioms align_iff
#print axioms FiniteRead.align
#print axioms unavailable
end Dictionary
end Mettapedia.Languages.Lean.Spec
