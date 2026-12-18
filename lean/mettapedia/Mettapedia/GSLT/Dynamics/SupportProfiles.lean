module

public import Mettapedia.Logic.TheoryModel.LiveSupports
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Card

/-!
# The information in positive derivations under arbitrary withdrawal

One derivation has a finite footprint of required tokens. A list retains
alternative derivation occurrences, including repeats. The vocabulary
of tokens can be infinite. A client can withdraw any finite set.
This excludes absence-dependent derivations: removing a premise never
creates a new witness here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.SupportProfiles

open Mettapedia.Logic.TheoryModel.LiveSupports

variable {P D : Type*} [DecidableEq P] (uses : D → Finset P)

/-- Keep occurrences, even those with identical footprints. -/
def retain (removed : Finset P) (ds : List D) : List D :=
  ds.filter fun d => decide (Disjoint (uses d) removed)

theorem mem_retain {removed : Finset P} {ds : List D} {d : D} :
    d ∈ retain uses removed ds ↔ d ∈ ds ∧ Disjoint (uses d) removed := by simp [retain]

theorem sequential (r s : Finset P) (ds : List D) :
    retain uses s (retain uses r ds) = retain uses (r ∪ s) ds := by
  simp [retain, List.filter_filter, Bool.and_comm]

@[simp] theorem unchanged (ds : List D) : retain uses ∅ ds = ds := by
  simp [retain]

def possible (ds : List D) (live : Set P) :=
  ∃ d ∈ ds, (↑(uses d) : Set P) ⊆ live

omit [DecidableEq P] in
/-- A fixed finite proof list may require fewer assumptions than
materializing the least world. -/
theorem stable {K : Set (Set P)} (joint : JointWithdrawal K) (ds : List D) :
    possible uses ds (core K) ↔ ∀ w ∈ K, possible uses ds w := by
  constructor
  · rintro ⟨d,h,sub⟩ _ hw
    exact ⟨d,h,sub.trans (core_le K hw)⟩
  · intro cover
    obtain ⟨d,h,yes⟩ := finite_selection K joint (fun d => (↑(uses d) : Set P))
      {d | d ∈ ds} ds.finite_toSet cover
    exact ⟨d,h,(permanent_iff K _ _).mpr yes⟩

def supports (ds : List D) : Finset (Finset P) := (ds.map uses).toFinset

/-- Keep the inclusion minima, not merely those of least cardinality. -/
def basis (ds : List D) : Finset (Finset P) :=
  (supports uses ds).filter fun s => ∀ t ∈ supports uses ds, t ⊆ s → s ⊆ t

theorem mem_supports {ds : List D} {s : Finset P} :
    s ∈ supports uses ds ↔ ∃ d ∈ ds, uses d = s := by simp [supports]

theorem minimal_below {ds : List D} {s : Finset P} (mem : s ∈ supports uses ds) :
    ∃ t ∈ basis uses ds, t ⊆ s := by
  let below := (supports uses ds).filter (· ⊆ s)
  have ne : below.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨mem, Finset.Subset.refl _⟩⟩
  obtain ⟨t,member,least⟩ := Finset.exists_min_image below Finset.card ne
  obtain ⟨ht,le⟩ := Finset.mem_filter.mp member
  refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩, le⟩
  intro u hu sub
  exact (Finset.eq_of_subset_of_card_le sub
    (least u (Finset.mem_filter.mpr ⟨hu, sub.trans le⟩))).ge

theorem possible_iff (ds : List D) (live : Set P) :
    possible uses ds live ↔ ∃ s ∈ basis uses ds, (s : Set P) ⊆ live := by
  constructor
  · rintro ⟨d,h,l⟩
    obtain ⟨s,m,k⟩ := minimal_below uses ((mem_supports uses).mpr ⟨d,h,rfl⟩)
    exact ⟨s,m,Set.Subset.trans k l⟩
  · rintro ⟨s,hs,sub⟩
    obtain ⟨d,h,rfl⟩ := (mem_supports uses).mp (Finset.mem_filter.mp hs).1
    exact ⟨d,h,sub⟩

theorem mem_basis_iff (ds : List D) (s : Finset P) :
    s ∈ basis uses ds ↔ possible uses ds s ∧
      ∀ t : Finset P, t ⊆ s → possible uses ds t → s ⊆ t := by
  constructor
  · intro h
    obtain ⟨_,min⟩ := Finset.mem_filter.mp h
    refine ⟨(possible_iff uses ds _).mpr ⟨s,h,Set.Subset.rfl⟩, ?_⟩
    rintro t le ⟨d,hd,sub⟩
    have dt : uses d ⊆ t := sub
    exact (min _ ((mem_supports uses).mpr ⟨d,hd,rfl⟩) (dt.trans le)).trans dt
  · rintro ⟨ok,min⟩
    obtain ⟨t,ht,le⟩ := (possible_iff uses ds _).mp ok
    have ts : t ⊆ s := le
    have same := Finset.Subset.antisymm ts
      (min t ts ((possible_iff uses _ _).mpr ⟨t,ht,Set.Subset.rfl⟩))
    exact same ▸ ht

def tokens (ds : List D) : Finset P := (supports uses ds).biUnion id

theorem in_tokens {ds : List D} {d : D} (h : d ∈ ds) : uses d ⊆ tokens uses ds :=
  fun _ m => Finset.mem_biUnion.mpr ⟨uses d,(mem_supports uses).mpr ⟨d,h,rfl⟩,m⟩

theorem simulate (ds : List D) (keep all : Finset P) (covers : tokens uses ds ⊆ all) :
    0 < (retain uses (all \ keep) ds).length ↔ possible uses ds keep := by
  rw [List.length_pos_iff_exists_mem]
  simp only [mem_retain]
  constructor
  · rintro ⟨d,h,dis⟩
    refine ⟨d,h,fun p hp => ?_⟩
    by_contra miss
    exact Finset.disjoint_left.mp dis hp
      (Finset.mem_sdiff.mpr ⟨covers (in_tokens uses h hp),miss⟩)
  · rintro ⟨d,h,sub⟩
    exact ⟨d,h,Finset.disjoint_left.mpr fun _ hp e => (Finset.mem_sdiff.mp e).2 (sub hp)⟩

theorem survives_iff (ds : List D) (r : Finset P) :
    0 < (retain uses r ds).length ↔ possible uses ds (↑r : Set P)ᶜ := by
  rw [List.length_pos_iff_exists_mem]
  simp only [mem_retain, possible, Finset.disjoint_left]
  rfl

/-- Boolean full abstraction, even for an infinite token vocabulary.
Only withdrawals from the finite union of the two footprints are
needed to separate any two different bases. -/
theorem boolean_exact (ds es : List D) :
    (∀ r, 0 < (retain uses r ds).length ↔ 0 < (retain uses r es).length) ↔
      basis uses ds = basis uses es := by
  constructor
  · intro test
    have same (s : Finset P) : possible uses ds s ↔ possible uses es s :=
      (simulate uses ds s _ (Finset.subset_union_left (s₂ := tokens uses es))).symm.trans
        ((test _).trans (simulate uses es s _ Finset.subset_union_right))
    ext s
    simp only [mem_basis_iff, same]
  · intro eq r
    rw [survives_iff, survives_iff, possible_iff, possible_iff, eq]

/-- Retraction never promotes a redundant superset to a minimum. -/
theorem basis_update (r : Finset P) (ds : List D) :
    basis uses (retain uses r ds) = (basis uses ds).filter (Disjoint · r) := by
  have kept (s : Finset P) :
      s ∈ supports uses (retain uses r ds) ↔ s ∈ supports uses ds ∧ Disjoint s r := by
    simp only [mem_supports,mem_retain]
    constructor
    · rintro ⟨d,⟨hd,h⟩,rfl⟩
      exact ⟨⟨_,hd,rfl⟩,h⟩
    · rintro ⟨⟨d,hd,rfl⟩,h⟩
      exact ⟨d,⟨hd,h⟩,rfl⟩
  ext s
  simp only [basis, Finset.mem_filter, kept]
  exact ⟨fun ⟨⟨hs,h⟩,m⟩ => ⟨⟨hs, fun t ht sub => m t ⟨ht, Disjoint.mono_left sub h⟩ sub⟩,h⟩,
    fun ⟨⟨hs,m⟩,h⟩ => ⟨⟨hs,h⟩,fun t ht => m t ht.1⟩⟩

/-- A proof observer can ask for the original list. No loss of proof
identity or of the promised order is sound for this interface. -/
theorem witnesses_exact (ds es : List D) :
    (∀ r, retain uses r ds = retain uses r es) ↔ ds = es := by
  exact ⟨fun h => by simpa using h ∅, fun h _ => by rw [h]⟩

namespace Controls

def first : List (Finset ℕ) := [{0,1},{2,3}]
def second : List (Finset ℕ) := [{0,2},{1,3}]

theorem same_inventory :
    tokens id first = tokens id second ∧ first.length = second.length ∧
    (retain id {0,1} first).length = 1 ∧ (retain id {0,1} second).length = 0 := by
  decide

theorem longer_proof :
    basis id [{0}, {0,1}, ({1,2} : Finset ℕ)] = {{0}, {1,2}} ∧
    retain id {0} [{0}, {0,1}, ({1,2} : Finset ℕ)] = [{1,2}] := by
  decide

end Controls

end Mettapedia.GSLT.Dynamics.SupportProfiles
