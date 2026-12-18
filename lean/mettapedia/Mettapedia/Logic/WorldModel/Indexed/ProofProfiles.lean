module

public import Mettapedia.Logic.WorldModel.Indexed.SourceExample
public import Mettapedia.GSLT.Dynamics.SupportCounts

/-!
# Completion of positive proof counts over an open source alphabet

A question at W chooses the permitted live tokens inside W. Its answer
counts proof occurrences whose entire footprint fits. Local coherence
and realizability at every finite world reconstruct a unique, possibly
infinite, histogram. Existence of a *finite* history has an additional
criterion: the observed counts are uniformly bounded. None of these
readings recovers the original internal derivations or their order.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Opposite

namespace Mettapedia.Logic.WorldModel.Indexed.ProofProfiles

open Mettapedia.GSLT.Dynamics.SupportProfiles

variable {P : Type} [DecidableEq P]

abbrev Query (W : Finset P) := {s : Finset P // s ⊆ W}
abbrev Histogram (P : Type) := Finset P → ℕ

def questions : Finset P ⥤ Type where
  obj := Query
  map f := ↾(fun s => ⟨s.1,s.2.trans (leOfHom f)⟩)
  map_id _ := by apply ConcreteCategory.hom_ext; intro; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro; rfl

def count (m : Histogram P) (s : Finset P) : ℕ := ∑ t ∈ s.powerset, m t

def answer (W : Finset P) : Histogram P →+ (Query W → ℕ) where
  toFun m s := count m s
  map_zero' := by ext; simp [count]
  map_add' m n := by ext; simp [count, Finset.sum_add_distrib]

abbrev profiles : (Finset P)ᵒᵖ ⥤ AddCommMonCat :=
  profileFunctor questions Sources.counts

def model (W : Finset P) : Over (profiles.obj (op W)) :=
  Over.mk (AddCommMonCat.ofHom (answer W) :
    AddCommMonCat.of (Histogram P) ⟶ profiles.obj (op W))

omit [DecidableEq P] in
theorem restrict {W V : Finset P} (h : W ⟶ V) (m : Histogram P) :
    restrictProfile questions Sources.counts h (answer V m) = answer W m := by
  funext q
  rfl

def expand {W V : Finset P} (h : W ⟶ V) :
    Total.mk profiles W (model W) ⟶ Total.mk profiles V (model V) :=
  homOver profiles h (X := model W) (Y := model V) (𝟙 _)
    ((overArrow_iff questions Sources.counts h (model W) (model V) (𝟙 _)).2
      (fun (m : Histogram P) q => congrFun (restrict h m) q))

/-- The diagonal entry can be isolated from smaller subsets. -/
theorem local_unique {m n : Histogram P} (s : Finset P)
    (test : ∀ t ⊆ s, count m t = count n t) : m s = n s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have inside : s ∈ s.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have rest : ∑ t ∈ s.powerset.erase s, m t = ∑ t ∈ s.powerset.erase s, n t := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ne,sub⟩ := Finset.mem_erase.mp ht
      have le := Finset.mem_powerset.mp sub
      exact ih t (lt_of_le_of_ne le ne) fun u h => test u (h.trans le)
    have eq := test s (Finset.Subset.refl _)
    unfold count at eq
    rw [← Finset.add_sum_erase _ m inside, ← Finset.add_sum_erase _ n inside, rest] at eq
    exact Nat.add_right_cancel eq

theorem finite_resolution (W : Finset P) (m n : Histogram P) :
    answer W m = answer W n ↔ ∀ s ⊆ W, m s = n s := by
  constructor
  · intro test s sub
    apply local_unique
    exact fun t le => congrFun test ⟨t,le.trans sub⟩
  · intro same
    funext q
    exact Finset.sum_congr rfl fun t ht => same t ((Finset.mem_powerset.mp ht).trans q.2)

/-- The answers of a finite history are actual counts of viable proofs. -/
theorem counted {D : Type} (uses : D → Finset P) (ds : List D) (s : Finset P) :
    count (multiplicity uses ds) s = (ds.filter fun d => decide (uses d ⊆ s)).length := by
  induction ds with
  | nil => simp [count, multiplicity]
  | cons d ds ih =>
    have split (t : Finset P) : multiplicity uses (d :: ds) t =
        multiplicity uses ds t + if uses d = t then 1 else 0 := by
      by_cases h : uses d = t
      · simp [multiplicity, h]
      · simp [multiplicity, h, List.count_cons_of_ne h]
    unfold count at ih ⊢
    simp_rw [split]
    rw [Finset.sum_add_distrib, ih]
    by_cases h : uses d ⊆ s <;> simp [h]

/-- Materialize only the requested cells. -/
def materialize (m : Histogram P) (cells : List (Finset P)) :=
  cells.flatMap fun s => List.replicate (m s) s

theorem materialized (m : Histogram P) (cells : List (Finset P)) (unique : cells.Nodup)
    (s : Finset P) :
    multiplicity id (materialize m cells) s = if s ∈ cells then m s else 0 := by
  induction cells with
  | nil => simp [materialize,multiplicity]
  | cons a rest ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp unique
    specialize ih tail
    simp [multiplicity, materialize] at ih
    by_cases h : s = a
    · subst s
      simp [materialize, multiplicity, ih, miss]
    · simp [materialize, multiplicity, ih, h, List.count_eq_zero_of_not_mem]

theorem materialize_local (m : Histogram P) (W : Finset P) :
    answer W (multiplicity id (materialize m W.powerset.toList)) = answer W m := by
  rw [finite_resolution]
  intro s sub
  rw [materialized _ _ (Finset.nodup_toList _)]
  simp [sub]

/-- The inverse limit of the *realizable* finite profiles. The displayed
compatibility uses the indexed world's actual restriction of questions. -/
structure Coherent (P : Type) [DecidableEq P] where
  read : ∀ W : Finset P, Query W → ℕ
  restricts : ∀ {W V : Finset P} (h : W ⟶ V),
    restrictProfile questions Sources.counts h (read V) = read W
  localHistory : ∀ W, ∃ ds : List (Finset P), answer W (multiplicity id ds) = read W

def project (m : Histogram P) : Coherent P where
  read W := answer W m
  restricts h := restrict h m
  localHistory W := ⟨_,materialize_local m W⟩

theorem project_injective : Function.Injective (project (P := P)) := by
  intro m n e
  funext s
  exact (finite_resolution s m n).mp (congrArg (fun c : Coherent P => c.read s) e)
    s (Finset.Subset.refl _)

/-- Recover the global weight of a footprint in its *own* finite
world. A larger finite witness produces the same number. -/
theorem project_surjective : Function.Surjective (project (P := P)) := by
  rintro ⟨read,compat,localHist⟩
  obtain ⟨ds, correct⟩ := Classical.axiomOfChoice localHist
  let m := fun s => multiplicity id (ds s) s
  refine ⟨m, ?_⟩
  suffices same : (fun W => answer W m) = read by
    exact (by subst read; rfl)
  funext W
  rw [← correct W]
  apply (finite_resolution ..).mpr
  intro s sub
  have observed : answer s (multiplicity id (ds W)) = answer s (multiplicity id (ds s)) := by
    rw [← restrict (homOfLE sub : s ⟶ W), correct, correct, compat]
  exact ((finite_resolution ..).mp observed s (Finset.Subset.refl _)).symm

/-- This is an equivalence with the completed profiles, not an
enumeration algorithm for all possible source worlds. -/
noncomputable def completion (P : Type) [DecidableEq P] : Histogram P ≃ Coherent P :=
  Equiv.ofBijective project ⟨project_injective,project_surjective⟩

theorem outside_zero {m : Histogram P} {W : Finset P}
    (maximum : ∀ s, count m s ≤ count m W) {t : Finset P} (outside : ¬ t ⊆ W) : m t = 0 := by
  have sub : insert t W.powerset ⊆ (W ∪ t).powerset :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_right,
      Finset.powerset_mono.mpr Finset.subset_union_left⟩
  have bound : ∑ s ∈ insert t W.powerset, m s ≤ count m W :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (maximum _)
  rw [Finset.sum_insert (by simpa using outside)] at bound
  unfold count at bound
  omega

theorem finite_history_iff (m : Histogram P) :
    (∃ ds : List (Finset P), multiplicity id ds = m) ↔
      ∃ bound, ∀ s, count m s ≤ bound := by
  constructor
  · rintro ⟨ds,rfl⟩
    exact ⟨ds.length,fun s => by rw [counted]; exact List.length_filter_le _ _⟩
  · rintro ⟨bound,le⟩
    have bd : BddAbove (Set.range (count m)) := ⟨bound, by rintro _ ⟨s,rfl⟩; exact le s⟩
    obtain ⟨W,max⟩ := Nat.sSup_mem (Set.range_nonempty (count m)) bd
    refine ⟨materialize m W.powerset.toList, ?_⟩
    funext t
    rw [materialized _ _ (Finset.nodup_toList _)]
    simp only [Finset.mem_toList, Finset.mem_powerset]
    split
    · rfl
    · rename_i off
      exact (outside_zero (W := W) (fun s => max.symm ▸ le_csSup bd (Set.mem_range_self s)) off).symm

/-- If the visible alphabet omits a name, every realizable profile
admits infinitely many different completions. -/
theorem unseen (W : Finset P) {p : P} (fresh : p ∉ W) (m : Histogram P) :
    ∃ extend : ℕ → Histogram P, Function.Injective extend ∧
      ∀ n, answer W (extend n) = answer W m := by
  let extend := fun n => Function.update m {p} n
  refine ⟨extend, ?_, ?_⟩
  · intro i j h
    simpa [extend] using congrFun h {p}
  · intro n
    apply (finite_resolution ..).mpr
    intro s sub
    exact Function.update_of_ne (by rintro rfl; exact fresh (sub (Finset.mem_singleton_self _))) _ _

namespace Controls

/-- One derivation per finite set, including the empty support. -/
def widespread : Histogram ℕ := fun _ => 1

theorem finite_everywhere_not_finite :
    (∀ W, ∃ ds : List (Finset ℕ), answer W (multiplicity id ds) = answer W widespread) ∧
    ¬ ∃ ds : List (Finset ℕ), multiplicity id ds = widespread := by
  refine ⟨(project widespread).localHistory, ?_⟩
  rw [finite_history_iff]
  rintro ⟨bound,h⟩
  have large := h (Finset.range bound)
  simp [count,widespread] at large
  exact (Nat.lt_two_pow_self (n := bound)).not_ge large

theorem small :
    ∃ ds : List (Finset Bool), multiplicity id ds =
      fun s => if s = {true,false} then 2 else 0 := by
  refine ⟨[{true,false},{true,false}], ?_⟩
  funext s
  by_cases e : s = {true,false}
  · subst s; rfl
  · simp [multiplicity, e, List.count_cons_of_ne (Ne.symm e)]

end Controls
end Mettapedia.Logic.WorldModel.Indexed.ProofProfiles
