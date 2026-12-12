module

import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mettapedia.Combinatorics.Matching.GraphFactorization

@[expose] public section

open SimpleGraph

namespace GraphWeightedMatching

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Serving one colour needs only one perfect matching. -/
theorem serves_one_of_isPerfectMatching
    {G : SimpleGraph V} {D : ℕ} (_hD : 1 ≤ D)
    {M : Subgraph G} (hM : M.IsPerfectMatching) (c : Fin D) :
    ∃ W : WeightSystem G D, serves W {c} := by
  classical
  set W : WeightSystem G D := fun e i j =>
    if (e : Sym2 V) ∈ M.edgeSet ∧ i = c ∧ j = c then 1 else 0 with hWdef
  set F : Finset G.edgeSet := edgeFinsetOfSubgraph M with hFdef
  have memF : ∀ e : G.edgeSet, e ∈ F ↔ (e : Sym2 V) ∈ M.edgeSet := fun e => by
    simp [hFdef]
  have hPMF : isPerfectMatching G F := hFdef ▸ isPMFinset_edgeFinsetOfSubgraph hM
  have hsub_eq : ∀ M' : Finset G.edgeSet, isPerfectMatching G M' →
      (∀ e ∈ M', (e : Sym2 V) ∈ M.edgeSet) → M' = F := by
    intro M' hPM' hsub
    ext e
    constructor
    · exact fun he => (memF e).2 (hsub e he)
    · intro heF
      have hvmem : (e : Sym2 V).inf ∈ (e : Sym2 V) :=
        mem_iff_eq_inf_or_sup.2 (Or.inl rfl)
      obtain ⟨e', ⟨he'M', hve'⟩, _⟩ := hPM' (e : Sym2 V).inf
      obtain ⟨e'', _, huniqF⟩ := hPMF (e : Sym2 V).inf
      have h1 : e' = e'' := huniqF e' ⟨(memF e').2 (hsub e' he'M'), hve'⟩
      have h2 : e = e'' := huniqF e ⟨heF, hvmem⟩
      rw [h2, ← h1]
      exact he'M'
  refine ⟨W, fun c' hc' => ?_, fun ι hι => ?_⟩
  · rw [Finset.mem_singleton] at hc'
    subst hc'
    have hFmem : F ∈ Finset.univ.filter
        (fun M'' : Finset G.edgeSet => isPerfectMatching G M'') := by
      simp [hPMF]
    simp only [pmSum]
    rw [Finset.sum_eq_single_of_mem F hFmem]
    · exact Finset.prod_eq_one fun e heF => by
        simp [edgeWeight, hWdef, (memF e).1 heF]
    · intro M' hM'mem hne
      have hPM' : isPerfectMatching G M' := (Finset.mem_filter.1 hM'mem).2
      by_cases hsub : ∀ e ∈ M', (e : Sym2 V) ∈ M.edgeSet
      · exact absurd (hsub_eq M' hPM' hsub) hne
      · push Not at hsub
        obtain ⟨e, heM', hnot⟩ := hsub
        exact Finset.prod_eq_zero heM' (by simp [edgeWeight, hWdef, hnot])
  · have hne : ∃ v, ι v ≠ c := by
      by_contra h
      push Not at h
      exact hι ⟨c, Finset.mem_singleton_self c, funext h⟩
    obtain ⟨v, hv⟩ := hne
    simp only [pmSum]
    refine Finset.sum_eq_zero fun M' hM'mem => ?_
    have hPM' : isPerfectMatching G M' := (Finset.mem_filter.1 hM'mem).2
    obtain ⟨e, ⟨heM', hve⟩, _⟩ := hPM' v
    refine Finset.prod_eq_zero heM' ?_
    rcases mem_iff_eq_inf_or_sup.1 hve with h | h
    · simp [edgeWeight, hWdef, ← h, hv]
    · simp [edgeWeight, hWdef, ← h, hv]

/-- Serving a colour exposes a perfect matching with nonzero diagonal
weights in that colour. -/
lemma exists_pm_diag_nonzero_of_serves
    {G : SimpleGraph V} {D : ℕ} {W : WeightSystem G D} {C : Finset (Fin D)}
    (h : serves W C) {c : Fin D} (hc : c ∈ C) :
    ∃ M : Finset G.edgeSet, isPerfectMatching G M ∧ ∀ e ∈ M, W e c c ≠ 0 := by
  classical
  have hne : pmSum W (fun _ => c) ≠ 0 := by
    rw [h.1 c hc]
    exact one_ne_zero
  simp only [pmSum] at hne
  obtain ⟨M, hMmem, hMne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨M, (Finset.mem_filter.1 hMmem).2, fun e heM => ?_⟩
  have hfac := Finset.prod_ne_zero_iff.1 hMne e heM
  simpa [edgeWeight] using hfac

end GraphWeightedMatching
