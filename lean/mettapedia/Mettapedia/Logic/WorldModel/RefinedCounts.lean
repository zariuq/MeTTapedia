module

public import Mettapedia.Logic.WorldModel.ConditionalCounts
public import Mathlib.Data.Nat.Find

/-!
# When an early observation survives learning

Each occurrence counts once while some compatible world supports it.
A refinement removes worlds; the remaining possibilities need not be
singletons. The observations of absence, a threshold, and the full
count license different early decisions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.ConditionalCounts

open Classical

variable {W : Type*} (rows : Multiset (Set W)) (now : Set W)

private theorem compatible_mono {a b : Set W} (sub : a ⊆ b) :
    rows.filter (fun s => (s ∩ a).Nonempty) ≤ rows.filter (fun s => (s ∩ b).Nonempty) :=
  Multiset.monotone_filter_right rows (fun _ ⟨w,inRow,ha⟩ => ⟨w,inRow,sub ha⟩)

theorem hits_mono {a b : Set W} (sub : a ⊆ b) : hits rows a ≤ hits rows b := by
  simp only [hits,Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (compatible_mono rows sub)

def Stable {A : Type*} (observe : ℕ → A) : Prop :=
  ∀ later : Set W, later ⊆ now → later.Nonempty →
    observe (hits rows later) = observe (hits rows now)

/-- No assumption of finiteness on the space of worlds. -/
theorem threshold (k : ℕ) :
    Stable rows now (fun n => k ≤ n) ↔
      (k ≤ hits rows now → ∀ w ∈ now, k ≤ hits rows {w}) := by
  constructor
  · intro stable yes w hw
    exact (stable {w} (Set.singleton_subset_iff.mpr hw) (Set.singleton_nonempty w)).symm.mp yes
  · rintro enough later sub ⟨w,hw⟩
    exact propext ⟨fun h => h.trans (hits_mono rows sub),
      fun h => (enough h w (sub hw)).trans (hits_mono rows (Set.singleton_subset_iff.mpr hw))⟩

theorem one_world (w : W) : 0 < hits rows {w} ↔ ∃ s ∈ rows, w ∈ s := by
  simp [hits,Multiset.countP_pos]

/-- Absence can be decided now if there is no candidate at all,
or the candidates together cover the admissible worlds. -/
theorem absence :
    Stable rows now (fun n => n = 0) ↔
      hits rows now = 0 ∨ ∀ w ∈ now, ∃ s ∈ rows, w ∈ s := by
  by_cases none : hits rows now = 0
  · have zero (later : Set W) (sub : later ⊆ now) : hits rows later = 0 :=
      Nat.eq_zero_of_le_zero (none ▸ hits_mono rows sub)
    exact ⟨fun _ => .inl none,fun _ later sub _ => by rw [zero later sub,none]⟩
  rw [or_iff_right none]
  constructor
  · intro stable w hw
    apply (one_world rows w).mp
    exact Nat.pos_of_ne_zero (fun eq => none ((stable {w} (Set.singleton_subset_iff.mpr hw)
      (Set.singleton_nonempty w)).mp eq))
  rintro cover later sub ⟨w,hw⟩
  have pos := (one_world rows w).mpr (cover w (sub hw))
  have more := pos.trans_le (hits_mono rows (Set.singleton_subset_iff.mpr hw))
  exact propext ⟨fun h => False.elim (more.ne' h),fun h => False.elim (none h)⟩

theorem exact_count :
    Stable rows now id ↔ ∀ s ∈ rows, (s ∩ now).Nonempty → now ⊆ s := by
  constructor
  · intro stable s member meets w hw
    have le := compatible_mono rows (Set.singleton_subset_iff.mpr hw)
    have size := stable {w} (Set.singleton_subset_iff.mpr hw) (Set.singleton_nonempty w)
    simp only [id,hits,Multiset.countP_eq_card_filter] at size
    have same := Multiset.eq_of_le_of_card_le le size.ge
    have seen : s ∈ rows.filter (fun t => (t ∩ now).Nonempty) :=
      Multiset.mem_filter.mpr ⟨member,meets⟩
    rw [← same] at seen
    obtain ⟨x,yes,hx⟩ := (Multiset.mem_filter.mp seen).2
    exact (Set.mem_singleton_iff.mp hx) ▸ yes
  · rintro cover later sub ⟨w,hw⟩
    simp only [id,hits,Multiset.countP_eq_card_filter]
    refine congrArg Multiset.card (Multiset.filter_congr ?_)
    exact fun s member => ⟨fun ⟨v,hv,h⟩ => ⟨v,hv,sub h⟩,
      fun meets => ⟨w,cover s member meets (sub hw),hw⟩⟩

/-- Two potential witnesses for different worlds justify an early
nonempty verdict, not an early count of two. Removing one witness
makes even the verdict revisable. -/
theorem controls :
    let both : Multiset (Set Bool) := {true} ::ₘ {false} ::ₘ 0
    Stable both Set.univ (fun n => n = 0) ∧ ¬ Stable both Set.univ id ∧
    ¬ Stable ({Set.singleton true} : Multiset (Set Bool)) Set.univ (fun n => n = 0) := by
  intro both
  refine ⟨(absence _ _).mpr (.inr ?_),?_,?_⟩
  · intro w _
    exact ⟨{w},by cases w <;> simp [both],rfl⟩
  · intro stable
    have forced := (exact_count both _).mp stable {true} (by simp [both])
      ⟨true,rfl,Set.mem_univ _⟩ (Set.mem_univ false)
    cases forced
  · intro stable
    rcases (absence _ _).mp stable with no | cover
    · have yes := (one_world ({Set.singleton true} : Multiset (Set Bool)) true).mpr
        ⟨{true},Multiset.mem_singleton_self _,rfl⟩
      exact (yes.trans_le (hits_mono _ (Set.subset_univ _))).ne' no
    obtain ⟨u,mem,absurd⟩ := cover false (Set.mem_univ _)
    cases Multiset.mem_singleton.mp mem
    cases absurd

/-- There is a single most informative counterexample for every
count threshold. The carrier of worlds need not be finite: the
observations are natural numbers. -/
theorem bounds (consistent : now.Nonempty) :
    ∃ w ∈ now, ∀ later : Set W, later ⊆ now → later.Nonempty →
      hits rows {w} ≤ hits rows later ∧ hits rows later ≤ hits rows now := by
  have someCount : ∃ n, ∃ w ∈ now, hits rows {w} = n := by
    obtain ⟨w,ok⟩ := consistent
    exact ⟨_,w,ok,rfl⟩
  obtain ⟨w,ok,same⟩ := Nat.find_spec someCount
  refine ⟨w,ok,?_⟩
  rintro later sub ⟨u,hu⟩
  rw [same]
  exact ⟨(Nat.find_min' someCount ⟨u,sub hu,rfl⟩).trans
    (hits_mono rows (Set.singleton_subset_iff.mpr hu)),hits_mono rows sub⟩

/-- An observer with interval fibres (e.g. zero, a threshold or
the exact count) need only inspect these two attained endpoints. -/
theorem endpoint_test {A : Type*} (observe : ℕ → A)
    (between : ∀ i j k, i ≤ j → j ≤ k → observe i = observe k → observe j = observe k)
    {w : W} (hw : w ∈ now)
    (least : ∀ u ∈ now, hits rows {w} ≤ hits rows {u}) :
    Stable rows now observe ↔ observe (hits rows {w}) = observe (hits rows now) := by
  refine ⟨fun h => h {w} (Set.singleton_subset_iff.mpr hw) (Set.singleton_nonempty w),?_⟩
  rintro equal later sub ⟨u,hu⟩
  exact between _ _ _ ((least u (sub hu)).trans (hits_mono rows
    (Set.singleton_subset_iff.mpr hu))) (hits_mono rows sub) equal

end Mettapedia.Logic.WorldModel.ConditionalCounts
