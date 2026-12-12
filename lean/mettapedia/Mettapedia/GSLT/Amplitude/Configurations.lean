module

public import Mettapedia.GSLT.Amplitude.Completion
public import Mettapedia.GSLT.Amplitude.GradedDenotation

@[expose] public section

/-!
# Configurations, their candidates, and their columns

A configuration of the parallel fragment is a bag of occurrences: messages and receipts. Parallel
composition is commutative and associative, so a configuration is a `Multiset` of atoms
(Meredith, *Finding Mind*, Definition 14.12: candidates are indexed by occurrences, not terms).
A `Site` records a configuration as a list of occurrences together with its candidates
(Definition 14.12): for each candidate, the occurrences it consumes (its receipt and its data),
its clause value (Definition 14.13) and what its continuation emits.

## The column of a configuration

* The outcome of a maximal matching (`Site.outcome`) is the bag of the occurrences no candidate
  of the matching consumes, together with everything its candidates emit; all of them fire
  (Proposition 14.4).
* The column (`Site.column`) is the superposition of the outcomes of the maximal matchings, each
  with the product of its candidates' clause values: the graded match over the maximal matchings
  (`Site.column_eq_gmatch`, the graded where-clause of `GradedWhere`).
* Its Born norm is the completion readout (`Site.bornNorm_column`), so Proposition 39.2 applies
  to it.
* **Components tensor** (`Site.column_eq_prod`): when the outcome of a maximal matching is an
  injective function of the outcomes of its restrictions to the contention components, the
  configuration's column is the tensor product of the components' columns. This is the
  necessity half of Proposition 39.2: under it the operator is the tensor product of the
  components' operators. Its ingredients are reindexing (`columnState_congr_bij`) and the
  tensor product of independent families (`columnState_pi`).
* **Spectators ride along** (`Site.column_addIdle`): occurrences that no candidate consumes are
  added to every outcome and change no amplitude.
* **Normal forms are absorbing by construction** (`Site.column_of_isEmpty`): a configuration with
  no candidates has one maximal matching, the empty one, and its column is the configuration
  itself. This is the absorbing convention of Definition 14.14, which Proposition 39.3 shows is
  not unitary.

## Born norms of superpositions

`bornNorm ψ` is the sum of the Born weights of the coefficients of `ψ`. The column of a family
of alternatives (`columnState`) has the fibre readout as Born norm (`bornNorm_columnState`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Ans)
open Mettapedia.Languages.MeTTa.GradedWhere (gmatch annotate plain annotate_map annotate_apply)
open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude born)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns.AmplitudeRuns
  (fiber endReadout born_zero)

/-! ## Born norms -/

/-- **The Born norm of a superposition**: the sum of the Born weights of its coefficients. -/
noncomputable def bornNorm {X : Type*} (ψ : Ans Amplitude X) : ℚ := ψ.sum fun _ a => born a

theorem bornNorm_single {X : Type*} (x : X) (a : Amplitude) :
    bornNorm (Finsupp.single x a) = born a :=
  Finsupp.sum_single_index born_zero

theorem bornNorm_eq_sum {X : Type*} (ψ : Ans Amplitude X) (S : Finset X) (h : ψ.support ⊆ S) :
    bornNorm ψ = ∑ x ∈ S, born (ψ x) :=
  Finsupp.sum_of_support_subset ψ h (fun _ a => born a) fun _ _ => born_zero

theorem bornNorm_single_add_single {X : Type*} [DecidableEq X] {x y : X} (hxy : x ≠ y)
    (a b : Amplitude) : bornNorm (Finsupp.single x a + Finsupp.single y b) = born a + born b := by
  rw [bornNorm_eq_sum _ {x, y} ((Finsupp.support_add).trans (Finset.union_subset
    (Finsupp.support_single_subset.trans (by simp)) (Finsupp.support_single_subset.trans
      (by simp)))), Finset.sum_pair hxy]
  simp [hxy, Ne.symm hxy]

/-- **The column of a family of alternatives**: each alternative contributes its amplitude at
its end. -/
noncomputable def columnState {β E : Type*} (ends : β → E) (amp : β → Amplitude) (B : Finset β) :
    Ans Amplitude E :=
  annotate (B.val.map fun b => (ends b, amp b))

theorem columnState_apply {β E : Type*} [DecidableEq E] (ends : β → E) (amp : β → Amplitude)
    (B : Finset β) (e : E) : columnState ends amp B e = ∑ b ∈ fiber ends B e, amp b := by
  rw [columnState, annotate_apply, Multiset.filter_map, Multiset.map_map]
  rfl

/-- **The column is the graded match** over the alternatives, with the amplitude as clause and
the end as template. -/
theorem columnState_eq_gmatch {β E : Type*} (ends : β → E) (amp : β → Amplitude)
    (B : Finset β) :
    columnState ends amp B = gmatch (plain B.val) Ans.pure amp fun b => Ans.pure (ends b) :=
  annotate_map B.val ends amp

/-- **The Born norm of a column is the fibre readout.** -/
theorem bornNorm_columnState {β E : Type*} [DecidableEq E] (ends : β → E) (amp : β → Amplitude)
    (B : Finset β) : bornNorm (columnState ends amp B) = endReadout ends amp B := by
  unfold bornNorm endReadout
  rw [Finsupp.sum]
  refine Finset.sum_subset (fun e he => ?_) (fun e _ he => ?_) |>.trans
    (Finset.sum_congr rfl fun e _ => by rw [columnState_apply])
  · rw [Finsupp.mem_support_iff, columnState_apply] at he
    obtain ⟨b, hb, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨hbB, hbe⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_image.mpr ⟨b, hbB, hbe⟩
  · rw [Finsupp.notMem_support_iff.mp he, born_zero]

/-- **Reindexing keeps the column.** A bijection between two families that matches amplitudes
and maps ends injectively carries the column along the map of ends. -/
theorem columnState_congr_bij {β β' E E' : Type*} [DecidableEq E] [DecidableEq E']
    (ends : β → E) (amp : β → Amplitude) (B : Finset β) (ends' : β' → E')
    (amp' : β' → Amplitude) (B' : Finset β') (g : E → E') (g_inj : Function.Injective g)
    (i : ∀ b ∈ B, β') (hi : ∀ b hb, i b hb ∈ B') (i_inj : ∀ a ha b hb, i a ha = i b hb → a = b)
    (i_surj : ∀ b' ∈ B', ∃ b hb, i b hb = b')
    (h_ends : ∀ b hb, ends' (i b hb) = g (ends b)) (h_amp : ∀ b hb, amp' (i b hb) = amp b)
    (e : E) : columnState ends' amp' B' (g e) = columnState ends amp B e := by
  rw [columnState_apply, columnState_apply]
  refine (Finset.sum_bij (fun b hb => i b (Finset.mem_filter.mp hb).1) ?_ ?_ ?_ ?_).symm
  · intro b hb
    obtain ⟨hbB, hbe⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hi b hbB, by rw [h_ends, hbe]⟩
  · intro a ha b hb h
    exact i_inj a _ b _ h
  · intro b' hb'
    obtain ⟨hb'B, hb'e⟩ := Finset.mem_filter.mp hb'
    obtain ⟨b, hb, rfl⟩ := i_surj b' hb'B
    refine ⟨b, Finset.mem_filter.mpr ⟨hb, g_inj ?_⟩, rfl⟩
    rw [← h_ends b hb, hb'e]
  · intro b hb
    exact (h_amp b _).symm

/-- **Independent families tensor.** The column of a step choosing one alternative in each of
several families is the tensor product of their columns. -/
theorem columnState_pi {J : Type*} [Fintype J] [DecidableEq J] {β E : J → Type*}
    [∀ j, DecidableEq (E j)] (B : ∀ j, Finset (β j)) (ends : ∀ j, β j → E j)
    (amp : ∀ j, β j → Amplitude) (e : ∀ j, E j) :
    columnState (fun m : ∀ j, β j => fun j => ends j (m j)) (fun m => ∏ j, amp j (m j))
        (Fintype.piFinset B) e =
      ∏ j, columnState (ends j) (amp j) (B j) (e j) := by
  rw [columnState_apply, fiber_pi B ends e]
  simp only [columnState_apply]
  exact (Finset.prod_univ_sum (fun j => fiber (ends j) (B j) (e j)) fun j b => amp j b).symm

/-! ## Sites -/

/-- **A configuration with its candidates**: the occurrences of the term, and for each candidate
the occurrences it consumes, its clause value and what its continuation emits. -/
structure Site (Occ Cand Atom : Type*) where
  /-- The atom at each occurrence. -/
  atom : Occ → Atom
  /-- The occurrences a candidate consumes: its receipt and its data. -/
  uses : Cand → Finset Occ
  /-- The clause value of a candidate. -/
  value : Cand → Amplitude
  /-- What a candidate's continuation emits. -/
  emits : Cand → Multiset Atom

namespace Site

variable {Occ Cand Atom : Type*} [Fintype Occ] [DecidableEq Occ] [Fintype Cand] [DecidableEq Cand]
  (P : Site Occ Cand Atom)

/-- The configuration, up to structural congruence: the bag of its occurrences. -/
def term : Multiset Atom := (Finset.univ : Finset Occ).val.map P.atom

/-- **The outcome of a matching**: the occurrences none of its candidates consumes, and what they
emit. -/
def outcome (M : Finset Cand) : Multiset Atom :=
  ((Finset.univ.filter fun i => ∀ σ ∈ M, i ∉ P.uses σ).val.map P.atom) + ∑ σ ∈ M, P.emits σ

/-- **The column of the configuration**: the superposition of the outcomes of its maximal
matchings. -/
noncomputable def column : Ans Amplitude (Multiset Atom) :=
  columnState P.outcome (matchingWeight P.value) (maximalMatchings (conflict P.uses))

/-- The column is the graded match over the maximal matchings. -/
theorem column_eq_gmatch :
    P.column = gmatch (plain (maximalMatchings (conflict P.uses)).val) Ans.pure
      (matchingWeight P.value) fun M => Ans.pure (P.outcome M) :=
  columnState_eq_gmatch _ _ _

/-- **The Born norm of the column is the completion readout** of Proposition 39.2. -/
theorem bornNorm_column [DecidableEq Atom] :
    bornNorm P.column = completionReadout (conflict P.uses) P.value P.outcome :=
  bornNorm_columnState _ _ _

omit [Fintype Occ] in
/-- With no candidates, the only maximal matching is the empty one. -/
theorem maximalMatchings_of_isEmpty [IsEmpty Cand] :
    maximalMatchings (conflict P.uses) = {∅} := by
  ext M
  simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, isMaximalMatching_iff]
  constructor
  · intro _
    exact Finset.eq_empty_of_forall_notMem fun σ => isEmptyElim σ
  · rintro rfl
    exact ⟨fun σ => isEmptyElim σ, fun σ => isEmptyElim σ⟩

/-- **Normal forms are absorbing by construction**: a configuration with no candidates steps to
itself with amplitude one. -/
theorem column_of_isEmpty [IsEmpty Cand] : P.column = Ans.pure P.term := by
  rw [column, columnState, maximalMatchings_of_isEmpty]
  simp only [Finset.singleton_val, Multiset.map_singleton, annotate, Multiset.sum_singleton]
  have out : P.outcome ∅ = P.term := by
    simp only [outcome, Finset.notMem_empty, IsEmpty.forall_iff,
      Finset.filter_true, Finset.sum_empty, add_zero, term]
  rw [out, matchingWeight, Finset.prod_empty]
  rfl

/-- **Idle occurrences**: the configuration together with occurrences no candidate consumes
(spectators that no firing emits onto). -/
def addIdle {Occ' : Type*} (idle : Occ' → Atom) : Site (Occ ⊕ Occ') Cand Atom where
  atom := Sum.elim P.atom idle
  uses σ := (P.uses σ).map Function.Embedding.inl
  value := P.value
  emits := P.emits

omit [Fintype Occ] [DecidableEq Occ] [Fintype Cand] [DecidableEq Cand] in
theorem conflict_addIdle {Occ' : Type*} (idle : Occ' → Atom) :
    conflict (P.addIdle idle).uses = conflict P.uses := by
  ext σ τ
  simp only [conflict_adj, addIdle, Finset.disjoint_map]

/-- Idle occurrences ride along in every outcome. -/
theorem outcome_addIdle {Occ' : Type*} [Fintype Occ'] [DecidableEq Occ'] (idle : Occ' → Atom)
    (M : Finset Cand) :
    (P.addIdle idle).outcome M = P.outcome M + (Finset.univ : Finset Occ').val.map idle := by
  have key : (Finset.univ.filter fun i : Occ ⊕ Occ' => ∀ σ ∈ M, i ∉ (P.addIdle idle).uses σ) =
      (Finset.univ.filter fun j : Occ => ∀ σ ∈ M, j ∉ P.uses σ).disjSum Finset.univ := by
    ext i
    cases i <;> simp [addIdle]
  rw [outcome, outcome, key, Finset.val_disjSum, Multiset.map_disjSum]
  simp only [addIdle, Sum.elim_inl, Sum.elim_inr]
  abel

/-- **Idle occurrences do not change the column**: the configuration with them reaches every
outcome with them, with the same amplitude. -/
theorem column_addIdle [DecidableEq Atom] {Occ' : Type*} [Fintype Occ'] [DecidableEq Occ']
    (idle : Occ' → Atom)
    (e : Multiset Atom) :
    (P.addIdle idle).column (e + (Finset.univ : Finset Occ').val.map idle) = P.column e := by
  have same : maximalMatchings (conflict (P.addIdle idle).uses) =
      maximalMatchings (conflict P.uses) := by
    ext M
    simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and,
      isMaximalMatching_iff, conflict_adj]
    simp [addIdle, Finset.disjoint_map]
  rw [column, column, columnState_apply, columnState_apply, same]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext M
  simp only [fiber, Finset.mem_filter, outcome_addIdle, add_left_inj]

/-- **The configuration's operator is the tensor product of its components'** (state-space
factorization). If the outcome of every maximal matching is an injective function `g` of the
outcomes of its restrictions to the components, the column at `g e` is the product of the
components' columns at the coordinates of `e`. -/
theorem column_eq_prod [DecidableEq Atom] {C : Type*} [Fintype C] [DecidableEq C]
    {E : C → Type*} [∀ j, DecidableEq (E j)] {comp : Cand → C}
    (respects : Respects (conflict P.uses) comp) (outC : ∀ j, Finset Cand → E j)
    (g : (∀ j, E j) → Multiset Atom) (g_inj : Function.Injective g)
    (factor : ∀ M, IsMaximalMatching (conflict P.uses) M →
      P.outcome M = g fun j => outC j (M.filter fun σ => comp σ = j)) (e : ∀ j, E j) :
    P.column (g e) =
      ∏ j, columnState (outC j) (matchingWeight P.value)
        (maximalMatchingsWithin (conflict P.uses) (block comp j)) (e j) := by
  rw [← columnState_pi]
  unfold column
  refine columnState_congr_bij (fun m : C → Finset Cand => fun j => outC j (m j))
    (fun m => ∏ j, matchingWeight P.value (m j))
    (Fintype.piFinset fun j => maximalMatchingsWithin (conflict P.uses) (block comp j)) P.outcome
    (matchingWeight P.value) (maximalMatchings (conflict P.uses)) g g_inj
    (fun N _ => Finset.univ.biUnion N) ?_ ?_ ?_ ?_ ?_ e
  · intro N hN
    have hN' := Fintype.mem_piFinset.mp hN
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN'
    simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isMaximalMatching_iff_blocks respects]
    intro j
    rw [filter_biUnion N (fun i => (hN' i).1.1)]
    exact hN' j
  · intro N hN N' hN' h
    have hN1 := Fintype.mem_piFinset.mp hN
    have hN2 := Fintype.mem_piFinset.mp hN'
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN1 hN2
    funext j
    rw [← filter_biUnion N (fun i => (hN1 i).1.1) j, ← filter_biUnion N' (fun i => (hN2 i).1.1) j,
      h]
  · intro M hM
    simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    refine ⟨fun j => M.filter fun σ => comp σ = j, ?_, biUnion_filter comp M⟩
    refine Fintype.mem_piFinset.mpr fun j => ?_
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isMaximalMatching_iff_blocks respects M).mp hM j
  · intro N hN
    have hN' := Fintype.mem_piFinset.mp hN
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN'
    have mem : Finset.univ.biUnion N ∈ maximalMatchings (conflict P.uses) := by
      simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [isMaximalMatching_iff_blocks respects]
      intro j
      rw [filter_biUnion N (fun i => (hN' i).1.1)]
      exact hN' j
    simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at mem
    rw [factor _ mem]
    congr 1
    funext j
    rw [filter_biUnion N (fun i => (hN' i).1.1)]
  · intro N hN
    have hN' := Fintype.mem_piFinset.mp hN
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN'
    unfold matchingWeight
    refine Finset.prod_biUnion fun i _ j _ hij => ?_
    refine Finset.disjoint_left.mpr fun σ hσi hσj => hij ?_
    rw [← (mem_block comp i σ).mp ((hN' i).1.1 hσi), (mem_block comp j σ).mp ((hN' j).1.1 hσj)]

end Site

end Mettapedia.GSLT.Amplitude

end
