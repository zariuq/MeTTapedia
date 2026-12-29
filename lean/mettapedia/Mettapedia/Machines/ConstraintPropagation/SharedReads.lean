module

public import Mettapedia.Machines.ConstraintPropagation.DistinctDomains

/-!
# Distinct consumers and possibly shared readers

Each port has a finite menu of physical occurrences. Consumers must
choose distinct occurrences. Readers can share with other readers but
not with a consumer. We can group readers by a proposed equality of
their chosen occurrences. Each class contributes one port whose menu
is the intersection, not the union, of its members' menus.

Every allocation induces such a partition. Conversely a matching of
the compressed menus realizes the proposed equality pattern exactly.
For a family of disjoint minimal read menus the classes can instead
be fixed once, without enumerating partitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.SharedReads

open DistinctDomains

variable {T R V : Type*} [DecidableEq V] (consume : T → Finset V) (read : R → Finset V)

structure Allocation where
  take : T → V
  keep : R → V
  distinct : Function.Injective take
  takes : ∀ i, take i ∈ consume i
  reads : ∀ j, keep j ∈ read j
  apart : ∀ i j, take i ≠ keep j

/-- A class is named by one of its members, so its intersection can
be computed inside a finite menu even when the class is infinite. -/
structure Grouping (R : Type*) where
  rep : R → R
  fixed : ∀ r, rep (rep r) = rep r

abbrev Grouping.Key (g : Grouping R) := {r : R // g.rep r = r}
def Grouping.key (g : Grouping R) (r : R) : g.Key := ⟨g.rep r, g.fixed r⟩

open Classical in
noncomputable def common (g : Grouping R) (r : g.Key) :=
  (read r.val).filter fun v => ∀ j, g.rep j = r.val → v ∈ read j

noncomputable def domains (g : Grouping R) : T ⊕ g.Key → Finset V :=
  Sum.elim consume (common read g)

omit [DecidableEq V] in
theorem matching_iff (g : Grouping R) :
    (Solutions (domains consume read g)).Nonempty ↔
      ∃ a : Allocation consume read, ∀ i j, a.keep i = a.keep j ↔ g.rep i = g.rep j := by
  classical
  constructor
  · rintro ⟨matchAt, inj, fits⟩
    refine ⟨⟨fun i => matchAt (.inl i), fun j => matchAt (.inr (g.key j)),
      fun _ _ same => Sum.inl.inj (inj same), fun i => fits (.inl i), ?_,
      fun i j same => by cases inj same⟩, ?_⟩
    · intro j
      exact (Finset.mem_filter.mp (fits (.inr (g.key j)))).2 j rfl
    · intro i j
      change matchAt (Sum.inr (g.key i)) = matchAt (Sum.inr (g.key j)) ↔ _
      rw [inj.eq_iff, Sum.inr.injEq, Subtype.ext_iff]
      rfl
  · rintro ⟨a, classes⟩
    refine ⟨Sum.elim a.take (fun r : g.Key => a.keep r.val), ?_, ?_⟩
    · rintro (i|i) (j|j) eq
      · exact congrArg Sum.inl (a.distinct eq)
      · exact (a.apart i j.val eq).elim
      · exact (a.apart j i.val eq.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (i.property.symm.trans
          (((classes i.val j.val).mp eq).trans j.property)))
    · rintro (i|j)
      · exact a.takes i
      · change a.keep j.val ∈ common read g j
        apply Finset.mem_filter.mpr
        exact ⟨a.reads _, fun k same =>
          (classes k j.val).mpr (same.trans j.property.symm) ▸ a.reads k⟩

/-- The actual read choices supply their own grouping. -/
theorem admits_iff :
    Nonempty (Allocation consume read) ↔
      ∃ g : Grouping R, ∀ s, ¬ Shortage (domains consume read g) s := by
  classical
  have criterion g : (Solutions (domains consume read g)).Nonempty ↔
      ∀ s, ¬ Shortage (domains consume read g) s := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, impossible_iff, not_exists]
  constructor
  · rintro ⟨a⟩
    let choose (v : Set.range a.keep) := Classical.choose v.property
    have correct (v : Set.range a.keep) : a.keep (choose v) = v.val :=
      Classical.choose_spec v.property
    let rep (j : R) := choose ⟨a.keep j,j,rfl⟩
    have same (j : R) : a.keep (rep j) = a.keep j := correct _
    have agree (i j : R) : a.keep i = a.keep j ↔ rep i = rep j := by
      exact ⟨fun h => congrArg choose (Subtype.ext h),
        fun h => (same i).symm.trans ((congrArg a.keep h).trans (same j))⟩
    let g : Grouping R := ⟨rep, fun j => (agree _ _).mp (same j)⟩
    exact ⟨g, (criterion g).mp ((matching_iff consume read g).mpr ⟨a,agree⟩)⟩
  · rintro ⟨g, fits⟩
    obtain ⟨a,_⟩ := (matching_iff consume read g).mp ((criterion g).mpr fits)
    exact ⟨a⟩

omit [DecidableEq V] in
/-- Disjoint representative read domains meeting every read by
containment give a single exact test. This applies in particular to
repetitions of pairwise disjoint nonempty fibres. -/
theorem basis_iff {B : Type*} (key : B → R)
    (apart : ∀ i j, i ≠ j → Disjoint (read (key i)) (read (key j)))
    (cover : ∀ r, ∃ i, read (key i) ⊆ read r) :
    Nonempty (Allocation consume read) ↔
      (Solutions (Sum.elim consume (read ∘ key))).Nonempty := by
  constructor
  · rintro ⟨a⟩
    refine ⟨Sum.elim a.take (a.keep ∘ key), ?_, ?_⟩
    · rintro (i|i) (j|j) eq
      · exact congrArg Sum.inl (a.distinct eq)
      · exact (a.apart i (key j) eq).elim
      · exact (a.apart j (key i) eq.symm).elim
      · apply congrArg Sum.inr
        by_contra different
        change a.keep (key i) = a.keep (key j) at eq
        exact Finset.disjoint_left.mp (apart i j different) (a.reads _) (eq.symm ▸ a.reads (key j))
    · rintro (i|j)
      · exact a.takes i
      · exact a.reads (key j)
  · rintro ⟨f,inj,ok⟩
    choose seat holds using cover
    exact ⟨⟨fun i => f (.inl i), fun r => f (.inr (seat r)),
      fun _ _ h => Sum.inl.inj (inj h), fun i => ok (.inl i),
      fun r => holds r (ok (.inr (seat r))), fun i j h => by cases inj h⟩⟩

variable {consume read}

/-- A conservative projection can overestimate the true menus. The
cardinality of a common upper bound still limits every covered group. -/
theorem take_bound (a : Allocation consume read) (jobs : Finset T) (pool : Finset V)
    (within : ∀ i ∈ jobs, consume i ⊆ pool) :
    jobs.card ≤ pool.card := by
  rw [← Finset.card_image_of_injective jobs a.distinct]
  apply Finset.card_le_card
  intro v mem
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
  exact within i hi (a.takes i)

theorem survivor_bound (a : Allocation consume read) (jobs : Finset T) (pool : Finset V)
    (within : ∀ i ∈ jobs, consume i ⊆ pool)
    (r : R) (held : read r ⊆ pool) :
    jobs.card + 1 ≤ pool.card := by
  have unused : a.keep r ∉ jobs.image a.take := by
    intro mem
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp mem
    exact a.apart i r same
  rw [← Finset.card_image_of_injective jobs a.distinct, ← Finset.card_insert_of_notMem unused]
  apply Finset.card_le_card
  intro v mem
  rcases Finset.mem_insert.mp mem with rfl|rest
  · exact held (a.reads r)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp rest
    exact within i hi (a.takes i)

/-- For a homogeneous class with at least one reader the bound is sharp,
even with infinitely many readers. They can all use the one spare copy. -/
theorem one_pool_iff (jobs : ℕ) (readers : Type*) [Nonempty readers] (pool : Finset V) :
    Nonempty (Allocation (fun _ : Fin jobs => pool) (fun _ : readers => pool)) ↔
      jobs + 1 ≤ pool.card := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨r⟩ := ‹Nonempty readers›
    simpa using survivor_bound a Finset.univ pool (fun _ _ => le_rfl) r le_rfl
  · intro enough
    obtain ⟨f⟩ : Nonempty (Fin (jobs + 1) ↪ ↥pool) :=
      Function.Embedding.nonempty_iff_card_le.mpr (by simpa)
    refine ⟨⟨fun i => (f i.succ).val, fun _ => (f 0).val, ?_,
      fun i => (f _).property, fun _ => (f _).property, ?_⟩⟩
    · exact fun _ _ h => Fin.succ_injective _ (f.injective (Subtype.ext h))
    · exact fun i _ h => Fin.succ_ne_zero i (f.injective (Subtype.ext h))

/-- Allocating all readers separately would reject even this instance.
Counting a reader as a reusable consumer would incorrectly admit the
second one. -/
theorem sharing_boundary :
    Nonempty (Allocation (fun _ : Fin 1 => ({0,1} : Finset ℕ)) (fun _ : Bool => ({0,1} : Finset ℕ))) ∧
    ¬ Nonempty (Allocation (fun _ : Fin 2 => ({0,1} : Finset ℕ)) (fun _ : Bool => ({0,1} : Finset ℕ))) := by
  rw [one_pool_iff, one_pool_iff]
  decide

end Mettapedia.Machines.ConstraintPropagation.SharedReads
