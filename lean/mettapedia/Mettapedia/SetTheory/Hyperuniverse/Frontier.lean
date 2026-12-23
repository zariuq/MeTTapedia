module

public import Mettapedia.SetTheory.Hyperuniverse.Observation
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Canonical sharing of finite membership observations

At a given distance from the root, name just the distinct remaining
observations that can be reached. A name refers to a row of child
names at the next distance. At the horizon all names coalesce.
Distinct sources may share this description without sharing a node.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.Frontier

open Set TopologicalSpace TopologicalSpace.Compacts

abbrev Row := List ℕ
abbrev Level := List Row
abbrev Diagram := List Level

def key (r : Row) : ℕ ×ₗ List ℕ := toLex (r.length,r)

def ordered (rs : Level) := (rs.map key).Pairwise (· < ·)

def front (d : Diagram) : Level := d.headD []

def atRow (d : Diagram) (i : ℕ) : Row := let rs := front d; rs[i]?.getD []

/-- There are no empty levels inside a diagram and no skipped or
unused names. If a level has no live names, the diagram ends. -/
def Canonical : ℕ → List ℕ → Diagram → Prop
  | 0, ids, d => d = [] ∧ ∀ i ∈ ids, i = 0
  | n+1, ids, d =>
    (front d = [] → d = []) ∧ ordered (front d) ∧
    (∀ row ∈ front d, row.Pairwise (· < ·)) ∧
    (∀ i ∈ ids, i < (front d).length) ∧
    (∀ i ∈ List.range (front d).length, i ∈ ids) ∧
    Canonical n (front d).flatten d.tail

instance orderedDec (rs : Level) : Decidable (ordered rs) := by
  unfold ordered; infer_instance

instance canonicalDec (n : ℕ) (ids : List ℕ) (d : Diagram) :
    Decidable (Canonical n ids d) := by
  induction n generalizing ids d with
  | zero => rw [Canonical]; infer_instance
  | succ n ih =>
    rw [Canonical]
    let _ := ih (front d).flatten d.tail
    infer_instance

/-- Only indices in the current frontier are observed. -/
noncomputable def read : (n : ℕ) → Diagram → ℕ → Stage n
  | 0, _, _ => PUnit.unit
  | n+1, d, i =>
    ⟨{x | ∃ j ∈ atRow d i, read n d.tail j = x}, (Set.toFinite _).isCompact⟩

theorem mem_read {n : ℕ} {d : Diagram} {i : ℕ} {x : Stage n} :
    x ∈ (read (n+1) d i : Set (Stage n)) ↔ ∃ j ∈ atRow d i, read n d.tail j = x := by
  rw [read]; rfl

variable {n : ℕ} {d e : Diagram} {xs ys : List ℕ} {i j : ℕ}

theorem Canonical.present (h : Canonical (n+1) xs d) : i ∈ xs ↔ i < (front d).length := by
  rw [Canonical] at h
  exact ⟨h.2.2.2.1 i, fun hi => h.2.2.2.2.1 _ (List.mem_range.mpr hi)⟩

theorem Canonical.rows (h : Canonical (n+1) xs d) (r : Row) :
    r ∈ front d ↔ ∃ k ∈ xs, atRow d k = r := by
  constructor
  · intro mem
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem mem
    exact ⟨k,h.present.mpr hk,by simp [atRow,hk,eq]⟩
  · rintro ⟨k,hk,rfl⟩
    have lt := h.present.mp hk
    simp [atRow,lt]

theorem Canonical.deeper (h : Canonical (n+1) xs d) :
    Canonical n (front d).flatten d.tail := by
  rw [Canonical] at h
  exact h.2.2.2.2.2

theorem Canonical.below (h : Canonical (n+1) xs d) (hi : i ∈ xs) (hj : j ∈ atRow d i) :
    j ∈ (front d).flatten :=
  List.mem_flatten.mpr ⟨_,(h.rows _).mpr ⟨i,hi,rfl⟩,hj⟩

theorem Canonical.sorted (h : Canonical (n+1) xs d) (hi : i ∈ xs) :
    (atRow d i).Pairwise (· < ·) := by
  have mem := (h.rows _).mpr ⟨i,hi,rfl⟩
  rw [Canonical] at h
  exact h.2.2.1 _ mem

private theorem key_injective : Function.Injective key := by
  intro r s e
  exact congrArg (fun p : ℕ ×ₗ List ℕ => (ofLex p).2) e

theorem Canonical.distinct (h : Canonical (n+1) xs d)
    (hi : i ∈ xs) (hj : j ∈ xs) (eq : atRow d i = atRow d j) : i = j := by
  have li := h.present.mp hi
  have lj := h.present.mp hj
  rw [Canonical] at h
  have nd := h.2.1.nodup
  have nodup : (front d).Nodup := nd.of_map _
  exact nodup.getElem_inj_iff (i := i) (j := j) (hi := li) (hj := lj) |>.mp
    (by simpa [atRow,li,lj] using eq)

def Separates (n : ℕ) (d : Diagram) (xs : List ℕ) : Prop :=
  ∀ ⦃i⦄, i ∈ xs → ∀ ⦃j⦄, j ∈ xs → read n d i = read n d j → i = j

private theorem matching (h : Canonical (n+1) xs d) (g : Canonical (n+1) ys e)
    (same : d.tail = e.tail)
    (inj : Separates n d.tail (front d).flatten)
    (hi : i ∈ xs) (hj : j ∈ ys)
    (eq : read (n+1) d i = read (n+1) e j)
    (covers : ∀ b ∈ atRow e j, b ∈ (front d).flatten) :
    atRow d i = atRow e j := by
  apply (h.sorted hi).eq_of_mem_iff (g.sorted hj)
  intro k
  constructor
  · intro hk
    have mem : read n d.tail k ∈ (read (n+1) d i : Set (Stage n)) :=
      mem_read.mpr ⟨_,hk,rfl⟩
    rw [eq,mem_read,← same] at mem
    obtain ⟨b,hb,e⟩ := mem
    exact inj (covers b hb) (h.below hi hk) e ▸ hb
  · intro hk
    have mem : read n e.tail k ∈ (read (n+1) e j : Set (Stage n)) :=
      mem_read.mpr ⟨_,hk,rfl⟩
    rw [← eq,mem_read,← same] at mem
    obtain ⟨b,hb,e⟩ := mem
    exact inj (h.below hi hb) (covers k hk) e ▸ hb

theorem Canonical.separates (h : Canonical n xs d) : Separates n d xs := by
  induction n generalizing xs d with
  | zero =>
    rw [Canonical] at h
    exact fun i hi j hj _ => (h.2 i hi).trans (h.2 j hj).symm
  | succ n ih =>
    intro i hi j hj eq
    exact h.distinct hi hj (matching h h rfl (ih h.deeper) hi hj eq (fun _ => h.below hj))

theorem Canonical.matches (h : Canonical (n+1) xs d) (g : Canonical (n+1) ys e)
    (same : d.tail = e.tail)
    (hi : i ∈ xs) (hj : j ∈ ys)
    (eq : read (n+1) d i = read (n+1) e j) :
    atRow d i = atRow e j := by
  apply matching h g same h.deeper.separates hi hj eq
  intro b hb
  have test : read n e.tail b ∈ (read (n+1) e j : Set (Stage n)) :=
    mem_read.mpr ⟨_,hb,rfl⟩
  rw [← eq,mem_read,← same] at test
  obtain ⟨k,hk,eqk⟩ := test
  have a := h.below hi hk
  have c := g.below hj hb
  cases n with
  | zero =>
    have l := h.deeper
    have r := g.deeper
    rw [Canonical] at l r
    rwa [r.2 b c,← l.2 k a]
  | succ n =>
    exact h.deeper.present.mpr (same.symm ▸ g.deeper.present.mp c)

def Includes (n : ℕ) (d : Diagram) (xs : List ℕ) (e : Diagram) (ys : List ℕ) : Prop :=
  ∀ i ∈ xs, ∃ j ∈ ys, read n d i = read n e j

theorem Includes.deeper (same : Includes (n+1) d xs e ys)
    (h : Canonical (n+1) xs d) (g : Canonical (n+1) ys e) :
    Includes n d.tail (front d).flatten e.tail (front e).flatten := by
  intro k hk
  obtain ⟨r,hr,inrow⟩ := List.mem_flatten.mp hk
  obtain ⟨i,hi,rfl⟩ := (h.rows _).mp hr
  obtain ⟨j,hj,eq⟩ := same i hi
  have mem : read n d.tail k ∈ (read (n+1) d i : Set (Stage n)) :=
    mem_read.mpr ⟨_,inrow,rfl⟩
  rw [eq,mem_read] at mem
  obtain ⟨b,hb,eb⟩ := mem
  exact ⟨b,g.below hj hb,eb.symm⟩

theorem Includes.rows (same : Includes (n+1) d xs e ys)
    (h : Canonical (n+1) xs d) (g : Canonical (n+1) ys e)
    (lower : d.tail = e.tail) : front d ⊆ front e := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := (h.rows r).mp hr
  obtain ⟨j,hj,eq⟩ := same i hi
  exact (g.rows _).mpr ⟨j,hj,(h.matches g lower hi hj eq).symm⟩

theorem unique (h : Canonical n xs d) (g : Canonical n ys e)
    (forward : Includes n d xs e ys) (backward : Includes n e ys d xs) :
    d = e := by
  induction n generalizing xs ys d e with
  | zero =>
    rw [Canonical] at h g
    exact h.1.trans g.1.symm
  | succ n ih =>
    have lower := ih h.deeper g.deeper (forward.deeper h g) (backward.deeper g h)
    have inc := forward.rows h g lower
    have rev := backward.rows g h lower.symm
    rw [Canonical] at h g
    have eq : front d = front e := by
      apply List.map_injective_iff.mpr key_injective
      exact List.Subset.antisymm_of_pairwise h.2.1 g.2.1
        (List.map_subset _ inc) (List.map_subset _ rev)
    cases d with
    | nil => exact (g.1 eq.symm).symm
    | cons hd td =>
      cases e with
      | nil => exact h.1 eq
      | cons he te => exact congrArg₂ List.cons eq lower

/-- No independent numbering choice is visible in a rooted report. -/
theorem read_eq_iff (h : Canonical n [0] d) (g : Canonical n [0] e) :
    read n d 0 = read n e 0 ↔ d = e := by
  constructor
  · intro eq
    exact unique h g (by simpa [Includes] using eq) (by simpa [Includes] using eq.symm)
  · rintro rfl; rfl

/-- Keeping a spare child code and keeping a duplicate reference are
two different ways of leaking distinctions absent from the stage. -/
theorem duplicate_and_spare :
    let a : Diagram := [[[0]], [[]]]
    let b : Diagram := [[[0,0]], [[]]]
    let c : Diagram := [[[0]], [[],[0]]]
    Canonical 2 [0] a ∧ ¬ Canonical 2 [0] b ∧ ¬ Canonical 2 [0] c ∧
      read 2 a 0 = read 2 b 0 ∧ read 2 a 0 = read 2 c 0 ∧ a ≠ b ∧ a ≠ c := by
  intro a b c
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel⟩
  · apply Compacts.ext
    ext x
    rw [mem_read,mem_read]
    simp [a,b,atRow,front]
  · apply Compacts.ext
    ext x
    rw [mem_read,mem_read]
    simp only [a,c,atRow,front,List.headD_cons,List.getElem?_cons_zero,
      Option.getD_some,List.mem_singleton,List.tail_cons,exists_eq_left]
    have same : read 1 [[[]]] 0 = read 1 [[[],[0]]] 0 := by
      apply Compacts.ext
      ext t
      rw [mem_read,mem_read]
      simp [atRow,front]
    rw [same]

end Mettapedia.SetTheory.Hyperuniverse.Frontier
