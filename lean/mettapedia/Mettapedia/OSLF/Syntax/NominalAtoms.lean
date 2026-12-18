module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Atoms, permutations, support and freshness

The nominal treatment of names, after Gabbay and Pitts. Atoms are sorted: atoms of different sorts
are different, and each sort has countably many atoms. A variable is identified by its name together
with its sort, as a HOL variable is by its name and type. Permutations act sort by sort, so a
swapping exchanges two atoms of one sort and leaves every atom of every other sort alone. Swapping
atoms of different sorts would also rename unrelated variables that share a name, and the swapping
definition of alpha-equivalence would then disagree with the nameless terms.

* `Perm σ` is the group of sort-preserving permutations of atoms, presented sort by sort
  (`Perm.toAtomPerm_injective`, `Perm.exists_toAtomPerm_eq`). Its finitely supported elements form
  the subgroup `Perm.finitary`, which is Pitts' group of finite permutations of atoms.
* `Perm.swap s m n` is the swapping of the atoms `⟨s, m⟩` and `⟨s, n⟩`.
* `Supports A x`: swapping two atoms outside `A` fixes `x`. Equivalently, every finitely supported
  permutation fixing `A` pointwise fixes `x` (`supports_iff`).
* `supp x`, the support: the atoms lying in every finite support. It is a support
  (`supports_supp`), it is finite when `x` has a finite support, and it is contained in each
  finite support (`supp_subset`). Two finite supports intersect in a support (`Supports.inter`).
* `a # x`, freshness: `a ∉ supp x`. Two fresh atoms of one sort can be swapped without changing
  `x` (`swap_smul_eq_of_fresh`). Support and freshness are equivariant (`mem_supp_smul`,
  `fresh_smul_iff`). Every sort has fresh atoms (`exists_fresh`), and the freshness quantifier
  satisfies the some/any property (`fresh_some_any`).
* `Atom` itself: the support of an atom is that atom (`supp_atom`).
* Name abstraction: the relation `AbsEq`, which identifies `(a, x)` and `(b, y)` when cofinitely
  many fresh `c` give `(a c) • x = (b c) • y`, is an equivalence (`AbsEq.equivalence`). One fresh
  witness suffices (`absEq_iff_exists_fresh`).

## References

* M. J. Gabbay and A. M. Pitts, *A New Approach to Abstract Syntax with Variable Binding*, Formal
  Aspects of Computing 13 (2002) 341–363. Support defined by swappings; the freshness
  quantifier И; abstraction.
* A. M. Pitts, *Nominal Logic, a First Order Theory of Names and Binding*, Information and
  Computation 186 (2003) 165–193. Many-sorted atoms, with swapping within a sort.
* A. M. Pitts, *Nominal Sets: Names and Symmetry in Computer Science*, Cambridge University
  Press (2013), chapters 1–4. Finite permutations, support, the least support, freshness, the
  freshness quantifier and name abstraction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Nominal

/-- An **atom**: the atom named `name` of sort `sort`. Atoms of distinct sorts are distinct, and every
sort has the countably many atoms `⟨s, 0⟩, ⟨s, 1⟩, …`, one atom sort for each sort that can be
bound (Pitts 2003). -/
structure Atom (σ : Type) where
  sort : σ
  name : ℕ
  deriving DecidableEq

variable {σ : Type}

namespace Atom

/-- A name above every atom name of a finite set: an atom of any sort with this name, or with any
larger name, is outside the set. Fresh atoms are thus computed, not chosen. -/
def freshName (A : Finset (Atom σ)) : ℕ := A.sup Atom.name + 1

theorem name_lt_freshName {A : Finset (Atom σ)} {a : Atom σ} (h : a ∈ A) :
    a.name < freshName A :=
  Nat.lt_succ_of_le (Finset.le_sup (f := Atom.name) h)

theorem notMem_of_freshName_le {A : Finset (Atom σ)} {a : Atom σ} (h : freshName A ≤ a.name) :
    a ∉ A :=
  fun hm => absurd (name_lt_freshName hm) (Nat.not_lt.mpr h)

/-- Every sort has an atom outside a given finite set. -/
theorem exists_notMem (A : Finset (Atom σ)) (s : σ) : ∃ n, (⟨s, n⟩ : Atom σ) ∉ A :=
  ⟨freshName A, notMem_of_freshName_le le_rfl⟩

/-- Renaming an atom by a family of maps on names, one per sort. -/
def rename (f : σ → ℕ → ℕ) (a : Atom σ) : Atom σ := ⟨a.sort, f a.sort a.name⟩

@[simp] theorem rename_mk (f : σ → ℕ → ℕ) (s : σ) (n : ℕ) :
    rename f ⟨s, n⟩ = ⟨s, f s n⟩ := rfl

end Atom

/-! ## Sort-preserving permutations -/

/-- **Sort-preserving permutations of atoms**, given sort by sort: `π s` permutes the names of the
atoms of sort `s`. These are exactly the permutations of `Atom σ` that preserve sorts
(`Perm.toAtomPerm_injective`, `Perm.exists_toAtomPerm_eq`). -/
abbrev Perm (σ : Type) : Type := σ → Equiv.Perm ℕ

instance : MulAction (Perm σ) (Atom σ) where
  smul π a := ⟨a.sort, π a.sort a.name⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

namespace Perm

theorem smul_def (π : Perm σ) (a : Atom σ) : π • a = ⟨a.sort, π a.sort a.name⟩ := rfl

@[simp] theorem smul_mk (π : Perm σ) (s : σ) (n : ℕ) :
    π • (⟨s, n⟩ : Atom σ) = ⟨s, π s n⟩ := rfl

@[simp] theorem sort_smul (π : Perm σ) (a : Atom σ) : (π • a).sort = a.sort := rfl

@[simp] theorem name_smul (π : Perm σ) (a : Atom σ) : (π • a).name = π a.sort a.name := rfl

/-- The action of a permutation on atoms is renaming by its underlying maps. -/
theorem smul_eq_rename (π : Perm σ) (a : Atom σ) : π • a = a.rename (fun s => π s) := rfl

/-- A sort-preserving permutation, read as a permutation of all atoms. -/
def toAtomPerm : Perm σ →* Equiv.Perm (Atom σ) := MulAction.toPermHom (Perm σ) (Atom σ)

@[simp] theorem toAtomPerm_apply (π : Perm σ) (a : Atom σ) : toAtomPerm π a = π • a := rfl

/-- Reading a sort-preserving permutation as a permutation of atoms loses nothing. -/
theorem toAtomPerm_injective : Function.Injective (toAtomPerm (σ := σ)) := by
  intro π π' h
  funext s
  ext n
  have := congrArg Atom.name (Equiv.congr_fun h ⟨s, n⟩)
  simpa using this

/-- Every permutation of atoms that preserves sorts arises from a sort-preserving permutation. -/
theorem exists_toAtomPerm_eq (f : Equiv.Perm (Atom σ)) (hf : ∀ a, (f a).sort = a.sort) :
    ∃ π : Perm σ, toAtomPerm π = f := by
  have hinv : ∀ a, (f.symm a).sort = a.sort := fun a => by
    have := hf (f.symm a)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hf' : ∀ s n, f ⟨s, n⟩ = ⟨s, (f ⟨s, n⟩).name⟩ := fun s n => by
    conv_lhs => rw [show f ⟨s, n⟩ = ⟨(f ⟨s, n⟩).sort, (f ⟨s, n⟩).name⟩ from rfl]
    rw [hf]
  have hinv' : ∀ s n, f.symm ⟨s, n⟩ = ⟨s, (f.symm ⟨s, n⟩).name⟩ := fun s n => by
    conv_lhs => rw [show f.symm ⟨s, n⟩ = ⟨(f.symm ⟨s, n⟩).sort, (f.symm ⟨s, n⟩).name⟩ from rfl]
    rw [hinv]
  refine ⟨fun s => ⟨fun n => (f ⟨s, n⟩).name, fun n => (f.symm ⟨s, n⟩).name, ?_, ?_⟩, ?_⟩
  · intro n
    dsimp only
    rw [← hf' s n, Equiv.symm_apply_apply]
  · intro n
    dsimp only
    rw [← hinv' s n, Equiv.apply_symm_apply]
  · apply Equiv.ext
    rintro ⟨s, n⟩
    exact (hf' s n).symm

/-! ### Finitely supported permutations -/

/-- The atoms a permutation moves. -/
def moved (π : Perm σ) : Set (Atom σ) := {a | π • a ≠ a}

theorem mem_moved {π : Perm σ} {a : Atom σ} : a ∈ π.moved ↔ π • a ≠ a := Iff.rfl

theorem moved_mul_subset (π π' : Perm σ) : (π * π').moved ⊆ π.moved ∪ π'.moved := by
  intro a ha
  by_contra h
  simp only [Set.mem_union, mem_moved, not_or, not_not] at h
  exact ha (by rw [mul_smul, h.2, h.1])

theorem moved_inv (π : Perm σ) : π⁻¹.moved = π.moved := by
  ext a
  simp only [mem_moved, ne_eq]
  constructor
  · intro h e
    exact h (by rw [inv_smul_eq_iff, e])
  · intro h e
    have := congrArg (π • ·) e
    simp only [smul_inv_smul] at this
    exact h this.symm

/-- **Finitely supported permutations**: those moving finitely many atoms. This is Pitts' group of
finite permutations of atoms (Pitts 2013, ch. 1). -/
def finitary (σ : Type) : Subgroup (Perm σ) where
  carrier := {π | π.moved.Finite}
  one_mem' := by
    show (moved (1 : Perm σ)).Finite
    have : moved (1 : Perm σ) = ∅ := by
      ext a
      simp [mem_moved]
    rw [this]
    exact Set.finite_empty
  mul_mem' {π π'} hπ hπ' := (hπ.union hπ').subset (moved_mul_subset π π')
  inv_mem' {π} hπ := by
    show (moved π⁻¹).Finite
    rw [moved_inv]
    exact hπ

theorem mem_finitary {π : Perm σ} : π ∈ finitary σ ↔ π.moved.Finite := Iff.rfl

/-! ### Swapping -/

variable [DecidableEq σ]

/-- The **swapping** `(⟨s, m⟩ ⟨s, n⟩)` of two atoms of one sort (Gabbay–Pitts 2002; Pitts 2003). It fixes every atom of every other sort. -/
def swap (s : σ) (m n : ℕ) : Perm σ := Pi.mulSingle s (Equiv.swap m n)

theorem swap_apply_same (s : σ) (m n : ℕ) : swap s m n s = Equiv.swap m n :=
  Pi.mulSingle_eq_same s _

theorem swap_apply_of_ne {s t : σ} (h : t ≠ s) (m n : ℕ) : swap s m n t = 1 :=
  Pi.mulSingle_eq_of_ne h _

theorem swap_smul_mk (s t : σ) (m n k : ℕ) :
    swap s m n • (⟨t, k⟩ : Atom σ) = ⟨t, if t = s then Equiv.swap m n k else k⟩ := by
  by_cases h : t = s
  · subst h
    simp [swap_apply_same]
  · simp [h, swap_apply_of_ne h]

@[simp] theorem swap_smul_left (s : σ) (m n : ℕ) :
    swap s m n • (⟨s, m⟩ : Atom σ) = ⟨s, n⟩ := by
  simp only [swap_smul_mk, ↓reduceIte, Equiv.swap_apply_left]

@[simp] theorem swap_smul_right (s : σ) (m n : ℕ) :
    swap s m n • (⟨s, n⟩ : Atom σ) = ⟨s, m⟩ := by
  simp only [swap_smul_mk, ↓reduceIte, Equiv.swap_apply_right]

theorem swap_smul_of_ne {s : σ} {m n : ℕ} {a : Atom σ} (hm : a ≠ ⟨s, m⟩) (hn : a ≠ ⟨s, n⟩) :
    swap s m n • a = a := by
  obtain ⟨t, k⟩ := a
  rw [swap_smul_mk]
  by_cases h : t = s
  · subst h
    have hkm : k ≠ m := fun e => hm (by rw [e])
    have hkn : k ≠ n := fun e => hn (by rw [e])
    simp [Equiv.swap_apply_of_ne_of_ne hkm hkn]
  · simp [h]

@[simp] theorem swap_self (s : σ) (m : ℕ) : swap s m m = 1 := by
  simp [swap, Equiv.swap_self, Equiv.Perm.one_def]

theorem swap_comm (s : σ) (m n : ℕ) : swap s m n = swap s n m := by
  simp [swap, Equiv.swap_comm]

@[simp] theorem swap_mul_self (s : σ) (m n : ℕ) : swap s m n * swap s m n = 1 := by
  rw [swap, ← Pi.mulSingle_mul, Equiv.swap_mul_self, Pi.mulSingle_one]

@[simp] theorem swap_inv (s : σ) (m n : ℕ) : (swap s m n)⁻¹ = swap s m n :=
  inv_eq_of_mul_eq_one_right (swap_mul_self s m n)

/-- Swapping twice is the identity, on anything permutations act on. -/
@[simp] theorem swap_smul_swap_smul {X : Type*} [MulAction (Perm σ) X] (s : σ) (m n : ℕ) (x : X) :
    swap s m n • swap s m n • x = x := by
  rw [← mul_smul, swap_mul_self, one_smul]

/-- Conjugating a swapping by a permutation swaps the images. -/
theorem mul_swap_eq_swap_mul (π : Perm σ) (s : σ) (m n : ℕ) :
    π * swap s m n = swap s (π s m) (π s n) * π := by
  funext t
  by_cases h : t = s
  · subst h
    simp only [Pi.mul_apply, swap_apply_same]
    exact Equiv.mul_swap_eq_swap_mul (π t) m n
  · simp [Pi.mul_apply, swap_apply_of_ne h]

/-- A permutation carries a swapping to the swapping of the images, on anything permutations act
on. This is the equivariance of swapping. -/
theorem smul_swap_smul {X : Type*} [MulAction (Perm σ) X] (π : Perm σ) (s : σ) (m n : ℕ) (x : X) :
    π • swap s m n • x = swap s (π s m) (π s n) • π • x := by
  rw [← mul_smul, mul_swap_eq_swap_mul, mul_smul]

/-- Three swappings through a third atom make the swapping of two distinct atoms. The hypothesis
`m ≠ n` is needed: for `m = n` the left side is the identity and the right side is `(m k)`
(`Controls.swap_cube_ne_one`). -/
theorem swap_eq_conj (s : σ) {m n k : ℕ} (hmn : m ≠ n) (hkn : k ≠ n) :
    swap s m n = swap s m k * swap s n k * swap s m k := by
  simp only [swap, ← Pi.mulSingle_mul]
  congr 1
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem swap_mem_finitary (s : σ) (m n : ℕ) : swap s m n ∈ finitary σ := by
  refine (Set.toFinite ({⟨s, m⟩, ⟨s, n⟩} : Set (Atom σ))).subset ?_
  intro a ha
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact ha (swap_smul_of_ne h.1 h.2)

end Perm

/-! ## Support and freshness -/

section Support

variable [DecidableEq σ] {X : Type*} [MulAction (Perm σ) X]

/-- `A` **supports** `x` when swapping any two atoms outside `A` fixes `x` (Gabbay–Pitts 2002).
Equivalently every finitely supported permutation fixing `A` pointwise fixes `x` (`supports_iff`,
which is Pitts' definition). -/
def Supports (A : Set (Atom σ)) (x : X) : Prop :=
  ∀ (s : σ) (m n : ℕ), (⟨s, m⟩ : Atom σ) ∉ A → (⟨s, n⟩ : Atom σ) ∉ A → Perm.swap s m n • x = x

/-- `x` has a finite support. Elements of nominal sets are those with this property. -/
def FinitelySupported (x : X) : Prop := ∃ A : Finset (Atom σ), Supports (↑A : Set (Atom σ)) x

theorem Supports.mono {A B : Set (Atom σ)} {x : X} (hAB : A ⊆ B) (h : Supports A x) :
    Supports B x :=
  fun s m n hm hn => h s m n (fun e => hm (hAB e)) (fun e => hn (hAB e))

/-- A support is fixed by every finitely supported permutation that fixes it pointwise. The
permutation is taken apart into swappings of atoms outside the support, one moved atom at a time. -/
theorem Supports.smul_eq {A : Set (Atom σ)} {x : X} (hA : Supports A x) {π : Perm σ}
    (hπ : π ∈ Perm.finitary σ) (hfix : ∀ a ∈ A, π • a = a) : π • x = x := by
  suffices key : ∀ (F : Finset (Atom σ)) (π : Perm σ), π.moved ⊆ ↑F →
      (∀ a ∈ A, π • a = a) → π • x = x from
    key (Perm.mem_finitary.mp hπ).toFinset π (by simp) hfix
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro π hmoved hfix
    by_cases hid : ∃ a : Atom σ, π • a ≠ a
    · obtain ⟨a, ha⟩ := hid
      have haF : a ∈ F := hmoved ha
      -- `b`, the image of `a`, has the sort of `a`; the swapping `τ = (a b)` undoes `π` at `a`.
      let τ : Perm σ := Perm.swap a.sort a.name (π a.sort a.name)
      have hb : π • (π • a) ≠ π • a := fun e => ha (smul_left_cancel π e)
      have haA : a ∉ A := fun h => ha (hfix a h)
      have hbA : π • a ∉ A := fun h => hb (hfix _ h)
      have hτa : τ • (π • a) = a := by
        obtain ⟨s, k⟩ := a
        simp only [τ, Perm.smul_mk]
        exact Perm.swap_smul_right s k (π s k)
      have hτ : ∀ c : Atom σ, π • c = c → τ • c = c := by
        intro c hc
        refine Perm.swap_smul_of_ne ?_ ?_
        · intro e
          subst e
          exact ha hc
        · intro e
          apply hb
          have e' : c = π • a := by rw [e]; rfl
          rw [← e', hc]
      have hmoved' : (τ * π).moved ⊆ ↑(F.erase a) := by
        intro c hc
        rw [Perm.mem_moved, mul_smul] at hc
        rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨hmoved fun e => hc (by rw [e, hτ c e]), fun e => ?_⟩
        subst e
        exact hc hτa
      have hfix' : ∀ c ∈ A, (τ * π) • c = c := by
        intro c hc
        rw [mul_smul, hfix c hc, hτ c (hfix c hc)]
      have hrest := ih (F.erase a) (Finset.erase_ssubset haF) (τ * π) hmoved' hfix'
      have hπ : π = τ * (τ * π) := by rw [← mul_assoc, Perm.swap_mul_self, one_mul]
      rw [hπ, mul_smul, hrest]
      refine hA a.sort a.name (π a.sort a.name) haA hbA
    · push Not at hid
      have : π = 1 := by
        funext s
        ext n
        have := congrArg Atom.name (hid ⟨s, n⟩)
        simpa using this
      rw [this, one_smul]

/-- **Two definitions of support agree**: swappings outside `A` fix `x` exactly when every finitely
supported permutation fixing `A` pointwise fixes `x` (Pitts 2013, ch. 2). -/
theorem supports_iff {A : Set (Atom σ)} {x : X} :
    Supports A x ↔ ∀ π ∈ Perm.finitary σ, (∀ a ∈ A, π • a = a) → π • x = x := by
  refine ⟨fun h π hπ hfix => h.smul_eq hπ hfix, fun h s m n hm hn => ?_⟩
  refine h _ (Perm.swap_mem_finitary s m n) fun a ha => Perm.swap_smul_of_ne ?_ ?_
  · rintro rfl
    exact hm ha
  · rintro rfl
    exact hn ha

/-- **Supports are equivariant**: if `A` supports `x`, then the image of `A` under `π` supports
`π • x`. -/
theorem Supports.smul {A : Set (Atom σ)} {x : X} (h : Supports A x) (π : Perm σ) :
    Supports ((π • ·) '' A) (π • x) := by
  intro s m n hm hn
  have hm' : (⟨s, (π s)⁻¹ m⟩ : Atom σ) ∉ A := fun e => hm ⟨_, e, by simp⟩
  have hn' : (⟨s, (π s)⁻¹ n⟩ : Atom σ) ∉ A := fun e => hn ⟨_, e, by simp⟩
  have := congrArg (π • ·) (h s _ _ hm' hn')
  simp only [Perm.smul_swap_smul] at this
  simpa using this

theorem Supports.of_smul {A : Set (Atom σ)} {x : X} (π : Perm σ)
    (h : Supports ((π • ·) '' A) (π • x)) : Supports A x := by
  have := h.smul π⁻¹
  simpa only [Set.image_image, inv_smul_smul, Set.image_id', smul_smul, inv_mul_cancel, one_smul]
    using this

theorem supports_smul_iff {A : Set (Atom σ)} {x : X} (π : Perm σ) :
    Supports ((π • ·) '' A) (π • x) ↔ Supports A x :=
  ⟨Supports.of_smul π, fun h => h.smul π⟩

/-- **Finite supports intersect in a support** (Pitts 2013, ch. 2): a swapping of two atoms
outside `A ∩ B` is a product of three swappings through an atom outside `A ∪ B`, each of which one of
the two supports fixes. -/
theorem Supports.inter {A B : Finset (Atom σ)} {x : X} (hA : Supports (↑A : Set (Atom σ)) x)
    (hB : Supports (↑B : Set (Atom σ)) x) : Supports ((↑A : Set (Atom σ)) ∩ ↑B) x := by
  intro s m n hm hn
  by_cases hmn : m = n
  · subst hmn
    rw [Perm.swap_self, one_smul]
  let k := Atom.freshName (A ∪ B ∪ {⟨s, m⟩, ⟨s, n⟩})
  have hk : ∀ a ∈ A ∪ B ∪ {⟨s, m⟩, ⟨s, n⟩}, a.name < k := fun a ha => Atom.name_lt_freshName ha
  have hkA : (⟨s, k⟩ : Atom σ) ∉ A := fun e => absurd (hk ⟨s, k⟩ (by simp [e])) (lt_irrefl _)
  have hkB : (⟨s, k⟩ : Atom σ) ∉ B := fun e => absurd (hk ⟨s, k⟩ (by simp [e])) (lt_irrefl _)
  have hkm : k ≠ m := fun e => absurd (hk ⟨s, m⟩ (by simp)) (by simp [e])
  have hkn : k ≠ n := fun e => absurd (hk ⟨s, n⟩ (by simp)) (by simp [e])
  have hthrough : ∀ j, (⟨s, j⟩ : Atom σ) ∉ (↑A : Set (Atom σ)) ∩ ↑B →
      Perm.swap s j k • x = x := by
    intro j hj
    rw [Set.mem_inter_iff, not_and_or] at hj
    rcases hj with hj | hj
    · exact hA s j k hj hkA
    · exact hB s j k hj hkB
  rw [Perm.swap_eq_conj s hmn hkn, mul_smul, mul_smul, hthrough m hm, hthrough n hn,
    hthrough m hm]

/-! ### The support -/

/-- The **support** of `x`: the atoms lying in every finite support of `x` (Pitts 2013, ch. 2). When
`x` has no finite support this is every atom. -/
def supp (x : X) : Set (Atom σ) := {a | ∀ A : Finset (Atom σ), Supports (↑A : Set (Atom σ)) x → a ∈ A}

theorem mem_supp {x : X} {a : Atom σ} :
    a ∈ supp (σ := σ) x ↔ ∀ A : Finset (Atom σ), Supports (↑A : Set (Atom σ)) x → a ∈ A := Iff.rfl

/-- The support lies inside every finite support. -/
theorem supp_subset {A : Finset (Atom σ)} {x : X} (h : Supports (↑A : Set (Atom σ)) x) :
    supp (σ := σ) x ⊆ ↑A :=
  fun _ ha => ha A h

/-- **The support is a support**: it is the least finite support of a finitely supported element
(Pitts 2013, ch. 2). -/
theorem supports_supp (x : X) : Supports (supp (σ := σ) x) x := by
  intro s m n hm hn
  simp only [mem_supp, not_forall] at hm hn
  obtain ⟨A, hA, hmA⟩ := hm
  obtain ⟨B, hB, hnB⟩ := hn
  exact (hA.inter hB) s m n (fun e => hmA e.1) (fun e => hnB e.2)

theorem supp_finite {x : X} (h : FinitelySupported (σ := σ) x) : (supp (σ := σ) x).Finite := by
  obtain ⟨A, hA⟩ := h
  exact A.finite_toSet.subset (supp_subset hA)

/-- The support of a finitely supported element is its least finite support. -/
theorem supp_least {x : X} (h : FinitelySupported (σ := σ) x) :
    (supp (σ := σ) x).Finite ∧ Supports (supp (σ := σ) x) x ∧
      ∀ A : Finset (Atom σ), Supports (↑A : Set (Atom σ)) x → supp (σ := σ) x ⊆ ↑A :=
  ⟨supp_finite h, supports_supp (σ := σ) x, fun _ hA => supp_subset hA⟩

/-- A permutation that fixes the support pointwise and is finitely supported fixes the element. -/
theorem smul_eq_of_fixes_supp {x : X} {π : Perm σ} (hπ : π ∈ Perm.finitary σ)
    (hfix : ∀ a ∈ supp (σ := σ) x, π • a = a) : π • x = x :=
  (supports_supp (σ := σ) x).smul_eq hπ hfix

theorem finitelySupported_smul {x : X} (π : Perm σ) (h : FinitelySupported (σ := σ) x) :
    FinitelySupported (σ := σ) (π • x) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A.image (π • ·), ?_⟩
  rw [Finset.coe_image]
  exact hA.smul π

/-- **The support is equivariant**: `a` is in the support of `π • x` exactly when `π⁻¹ • a` is in the
support of `x`. -/
theorem mem_supp_smul {x : X} (π : Perm σ) (a : Atom σ) :
    a ∈ supp (σ := σ) (π • x) ↔ π⁻¹ • a ∈ supp (σ := σ) x := by
  constructor
  · intro ha A hA
    have hA' : Supports (↑(A.image (π • ·)) : Set (Atom σ)) (π • x) := by
      rw [Finset.coe_image]
      exact hA.smul π
    have := ha _ hA'
    rw [Finset.mem_image] at this
    obtain ⟨b, hb, rfl⟩ := this
    rwa [inv_smul_smul]
  · intro ha B hB
    have hB' : Supports (↑(B.image (π⁻¹ • ·)) : Set (Atom σ)) x := by
      rw [Finset.coe_image]
      have := hB.smul π⁻¹
      rwa [inv_smul_smul] at this
    have := ha _ hB'
    rw [Finset.mem_image] at this
    obtain ⟨b, hb, e⟩ := this
    rwa [← smul_left_cancel_iff π⁻¹ |>.mp e]

/-! ### Freshness -/

/-- **Freshness** `a # x`: the atom `a` is not in the support of `x` (Gabbay–Pitts 2002; Pitts 2013, ch. 3). -/
def Fresh (a : Atom σ) (x : X) : Prop := a ∉ supp (σ := σ) x

@[inherit_doc] scoped infix:50 " # " => Fresh

/-- An atom is fresh for a finitely supported element exactly when some finite support of it
omits the atom. -/
theorem fresh_iff {a : Atom σ} {x : X} :
    a # x ↔ ∃ A : Finset (Atom σ), Supports (↑A : Set (Atom σ)) x ∧ a ∉ A := by
  simp only [Fresh, mem_supp, not_forall, exists_prop]

/-- **Swapping fresh atoms**: two atoms of one sort fresh for `x` can be exchanged without changing
`x` (Pitts 2013, ch. 3). -/
theorem swap_smul_eq_of_fresh {x : X} {s : σ} {m n : ℕ} (hm : (⟨s, m⟩ : Atom σ) # x)
    (hn : (⟨s, n⟩ : Atom σ) # x) : Perm.swap s m n • x = x :=
  supports_supp (σ := σ) x s m n hm hn

/-- **Freshness is equivariant.** -/
theorem fresh_smul_iff {a : Atom σ} {x : X} (π : Perm σ) : (π • a) # (π • x) ↔ a # x := by
  simp only [Fresh, mem_supp_smul, inv_smul_smul]

/-- **Every sort has fresh atoms** for a finitely supported element. -/
theorem exists_fresh {x : X} (h : FinitelySupported (σ := σ) x) (s : σ) : ∃ n, (⟨s, n⟩ : Atom σ) # x := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨n, hn⟩ := Atom.exists_notMem A s
  exact ⟨n, fun e => hn (supp_subset hA e)⟩

/-- **Some/any** for the freshness quantifier (Gabbay–Pitts 2002; Pitts 2013, ch. 3):
for an equivariant property, holding at one fresh atom of a sort means holding at every fresh atom of
that sort. -/
theorem fresh_some_any {x : X} {P : Atom σ → X → Prop}
    (hP : ∀ (π : Perm σ) a y, P (π • a) (π • y) ↔ P a y) {s : σ} {m n : ℕ}
    (hm : (⟨s, m⟩ : Atom σ) # x) (hn : (⟨s, n⟩ : Atom σ) # x) (h : P ⟨s, m⟩ x) : P ⟨s, n⟩ x := by
  have := (hP (Perm.swap s m n) ⟨s, m⟩ x).mpr h
  rwa [Perm.swap_smul_left, swap_smul_eq_of_fresh hm hn] at this

/-! ### Atoms and pairs as nominal sets -/

/-- An atom is supported by itself. -/
theorem supports_atom (a : Atom σ) : Supports ({a} : Set (Atom σ)) a := by
  intro s m n hm hn
  exact Perm.swap_smul_of_ne (fun e => hm (by simp [e])) (fun e => hn (by simp [e]))

/-- **The support of an atom is that atom** (Pitts 2013, ch. 2). -/
theorem supp_atom (a : Atom σ) : supp (σ := σ) a = {a} := by
  apply Set.Subset.antisymm
  · have := supp_subset (A := {a}) (x := a) (by simpa using supports_atom a)
    simpa using this
  · intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    intro A hA
    by_contra hbA
    obtain ⟨s, m⟩ := b
    let k := Atom.freshName (insert ⟨s, m⟩ A)
    have hk : (⟨s, k⟩ : Atom σ) ∉ insert ⟨s, m⟩ A := Atom.notMem_of_freshName_le le_rfl
    have hkA : (⟨s, k⟩ : Atom σ) ∉ A := fun e => hk (Finset.mem_insert_of_mem e)
    have hkm : (⟨s, k⟩ : Atom σ) ≠ ⟨s, m⟩ := fun e => hk (by rw [e]; exact Finset.mem_insert_self _ _)
    have := hA s m k hbA hkA
    rw [Perm.swap_smul_left] at this
    exact hkm this

theorem fresh_atom_iff {a b : Atom σ} : a # b ↔ a ≠ b := by
  simp [Fresh, supp_atom]

/-- Pairs: a set supports a pair exactly when it supports both components. -/
theorem supports_prod_iff {Y : Type*} [MulAction (Perm σ) Y] {A : Set (Atom σ)} {x : X} {y : Y} :
    Supports A (x, y) ↔ Supports A x ∧ Supports A y := by
  constructor
  · intro h
    exact ⟨fun s m n hm hn => congrArg Prod.fst (h s m n hm hn),
      fun s m n hm hn => congrArg Prod.snd (h s m n hm hn)⟩
  · rintro ⟨hx, hy⟩ s m n hm hn
    exact Prod.ext (hx s m n hm hn) (hy s m n hm hn)

/-! ## Name abstraction -/

/-- **Equality of name abstractions** `[⟨s, m⟩]x = [⟨s, n⟩]y` (Gabbay–Pitts 2002; Pitts 2013, ch. 4): for cofinitely many names `c`, the freshness quantifier И, swapping `m` with `c` in `x` and `n`
with `c` in `y` gives the same element. -/
def AbsEq (s : σ) (p q : ℕ × X) : Prop :=
  ∃ L : Finset ℕ, ∀ c ∉ L, Perm.swap s p.1 c • p.2 = Perm.swap s q.1 c • q.2

/-- Abstraction equality is an equivalence relation: the cofinite quantifier makes transitivity
immediate, by intersecting the two cofinite sets. -/
theorem AbsEq.equivalence (s : σ) : Equivalence (AbsEq (X := X) s) where
  refl _ := ⟨∅, fun _ _ => rfl⟩
  symm := fun ⟨L, h⟩ => ⟨L, fun c hc => (h c hc).symm⟩
  trans := fun ⟨L, h⟩ ⟨L', h'⟩ =>
    ⟨L ∪ L', fun c hc => by
      rw [Finset.mem_union, not_or] at hc
      exact (h c hc.1).trans (h' c hc.2)⟩

/-- **One fresh witness suffices** for abstraction equality: the some/any property of И. -/
theorem absEq_iff_exists_fresh {s : σ} {m n : ℕ} {x y : X} (hx : FinitelySupported (σ := σ) x)
    (hy : FinitelySupported (σ := σ) y) :
    AbsEq s (m, x) (n, y) ↔
      ∃ c, (⟨s, c⟩ : Atom σ) # x ∧ (⟨s, c⟩ : Atom σ) # y ∧ c ≠ m ∧ c ≠ n ∧
        Perm.swap s m c • x = Perm.swap s n c • y := by
  obtain ⟨A, hA⟩ := hx
  obtain ⟨B, hB⟩ := hy
  constructor
  · rintro ⟨L, h⟩
    let k := Atom.freshName (A ∪ B ∪ (L.image (fun c => (⟨s, c⟩ : Atom σ))) ∪ {⟨s, m⟩, ⟨s, n⟩})
    have hk : ∀ a ∈ A ∪ B ∪ (L.image (fun c => (⟨s, c⟩ : Atom σ))) ∪ {⟨s, m⟩, ⟨s, n⟩},
        a.name < k := fun a ha => Atom.name_lt_freshName ha
    have hkA : (⟨s, k⟩ : Atom σ) ∈ A → False :=
      fun e => absurd (hk ⟨s, k⟩ (by simp [e])) (lt_irrefl _)
    have hkB : (⟨s, k⟩ : Atom σ) ∈ B → False :=
      fun e => absurd (hk ⟨s, k⟩ (by simp [e])) (lt_irrefl _)
    refine ⟨k, fun e => hkA (supp_subset hA e), fun e => hkB (supp_subset hB e),
      fun e => absurd (hk ⟨s, m⟩ (by simp)) (by simp [e]),
      fun e => absurd (hk ⟨s, n⟩ (by simp)) (by simp [e]), h k fun e => ?_⟩
    exact absurd (hk ⟨s, k⟩ (by simp [e])) (lt_irrefl _)
  · rintro ⟨c, hcx, hcy, hcm, hcn, h⟩
    refine ⟨(A ∪ B).image Atom.name ∪ {c, m, n}, fun d hd => ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_exists, not_and] at hd
    have hdx : (⟨s, d⟩ : Atom σ) # x := fun e => hd.1 ⟨s, d⟩ (Or.inl (supp_subset hA e)) rfl
    have hdy : (⟨s, d⟩ : Atom σ) # y := fun e => hd.1 ⟨s, d⟩ (Or.inr (supp_subset hB e)) rfl
    -- Swap `c` with `d` on both sides; both are fresh for `x` and for `y`.
    have key : ∀ (k : ℕ) (z : X), k ≠ c → k ≠ d → (⟨s, c⟩ : Atom σ) # z → (⟨s, d⟩ : Atom σ) # z →
        Perm.swap s c d • Perm.swap s k c • z = Perm.swap s k d • z := by
      intro k z hkc hkd hcz hdz
      rw [Perm.smul_swap_smul, swap_smul_eq_of_fresh hcz hdz]
      congr 2
      · simp [Perm.swap_apply_same, Equiv.swap_apply_of_ne_of_ne hkc hkd]
      · simp [Perm.swap_apply_same]
    have := congrArg (Perm.swap s c d • ·) h
    rw [key m x (Ne.symm hcm) (Ne.symm hd.2.2.1) hcx hdx,
      key n y (Ne.symm hcn) (Ne.symm hd.2.2.2) hcy hdy] at this
    exact this

end Support

end Mettapedia.OSLF.Binding.Nominal
