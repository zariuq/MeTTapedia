module

public import Mettapedia.Logic.TheoryModel.DisjunctiveAnswers

/-!
# Certainty under withdrawal: which proof can be retained?

Worlds are sets of available premises. Premises may include the
occurrences of correspondences and grants, not just ground facts.
A proof is usable when its complete positive footprint survives.

The characterization is uniform in the rule system. One particular
conclusion may admit a common proof even if the criterion fails. A
negative premise, an order effect or the arrival of a new source cannot
in general be modeled by thinning a fixed list of positive proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TheoryModel.LiveSupports

open Set DisjunctiveAnswers

universe u v

variable {P : Type u} {D : Type v} (K : Set (Set P))

def core : Set P := {p | ∀ w ∈ K, p ∈ w}

def JointWithdrawal :=
  ∀ F : Set P, F.Finite → Disjoint F (core K) → ∃ w ∈ K, Disjoint F w

def usable (uses : D → Set P) (w : Set P) (d : D) := uses d ⊆ w

theorem core_le {w : Set P} (hw : w ∈ K) : core K ⊆ w := fun _ h => h w hw

theorem permanent_iff (uses : D → Set P) (d : D) :
    usable uses (core K) d ↔ ∀ w ∈ K, usable uses w d := by
  constructor
  · exact fun h _ hw => Set.Subset.trans h (core_le K hw)
  · exact fun h _ hp _ hw => h _ hw hp

/-- If no member works permanently, choose one individually dispensable
premise from each proof. One possible world can then defeat them all. -/
theorem finite_selection (joint : JointWithdrawal K) (uses : D → Set P) :
    disjunctionProperty (usable uses) K := by
  intro menu fin cover
  by_contra bad
  have missing : ∀ i : menu, ∃ p ∈ uses i.val, p ∉ core K := by
    intro i
    by_contra! h
    exact bad ⟨i.val, i.property, (permanent_iff K uses _).mp h⟩
  choose p hp off using missing
  have := fin.to_subtype
  obtain ⟨w, hw, none⟩ := joint (Set.range p) (Set.finite_range _) (by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ h
    exact off i h)
  obtain ⟨d,hd,ok⟩ := cover w hw
  exact Set.disjoint_left.mp none (Set.mem_range_self (f := p) ⟨d,hd⟩) (ok (hp ⟨d,hd⟩))

theorem joint_iff :
    JointWithdrawal K ↔ ∀ uses : P → Set P, disjunctionProperty (usable uses) K := by
  refine ⟨finite_selection K, ?_⟩
  intro uniform F fin occasional
  by_contra impossible
  have covers : covers (usable fun p => {p}) K F := by
    intro w hw
    by_contra miss
    apply impossible
    exact ⟨w, hw, Set.disjoint_left.mpr fun p hp pw =>
      miss ⟨p,hp,Set.singleton_subset_iff.mpr pw⟩⟩
  obtain ⟨p,hp,works⟩ := uniform (fun p => {p}) F fin covers
  exact Set.disjoint_left.mp occasional hp
    (Set.singleton_subset_iff.mp ((permanent_iff K _ p).mpr works))

theorem singleton_materialization :
    materializable (usable fun p => ({p} : Set P)) K ↔ core K ∈ K := by
  constructor
  · rintro ⟨w, hw, e⟩
    have eq : w = core K := by
      ext p
      have m := Set.ext_iff.mp e p
      change ({p} : Set P) ⊆ w ↔ ∀ v ∈ K, ({p} : Set P) ⊆ v at m
      simp only [Set.singleton_subset_iff] at m
      exact m
    exact eq ▸ hw
  · intro least
    refine ⟨_, least, ?_⟩
    ext p
    exact permanent_iff K _ p

/-- The extension from finite to arbitrary menus has a strictly stronger
premise: one actual world must realize the common stock. -/
theorem all_iff :
    core K ∈ K ↔ ∀ (uses : P → Set P) (menu : Set P),
      covers (usable uses) K menu → certainMember (usable uses) K menu := by
  constructor
  · intro least uses menu h
    obtain ⟨p,hp,live⟩ := h _ least
    exact ⟨p,hp,(permanent_iff K uses p).mp live⟩
  · intro uniform
    have h := (materializable_iff (usable fun p => ({p} : Set P)) K).mpr
      (uniform (fun p => {p}))
    exact (singleton_materialization K).mp h

/-- An independent conclusion language and an arbitrary monotone
consequence operation. No claim that every one is finitely presented. -/
theorem persistent_le {Q : Type*} (C : Set P → Set Q) (mono : Monotone C) :
    C (core K) ⊆ ⋂ w ∈ K, C w :=
  Set.subset_iInter₂ fun _ hw => mono (core_le K hw)

theorem persistent_eq_of_least {Q : Type*} (C : Set P → Set Q) (mono : Monotone C)
    (least : core K ∈ K) : C (core K) = ⋂ w ∈ K, C w :=
  Set.Subset.antisymm (persistent_le K C mono)
    (Set.iInter₂_subset (core K) least)

/-- Least stock is also necessary for the uniform commutation law.
The separating operation has a single conclusion and a one-premise
certificate for each nonpermanent premise. -/
theorem all_monotone_iff :
    (∀ C : Set P → Set Bool, Monotone C → C (core K) = ⋂ w ∈ K, C w) ↔ core K ∈ K := by
  refine ⟨?_, fun least _ h => persistent_eq_of_least K _ h least⟩
  intro all
  by_contra absent
  let C := fun w : Set P => {b : Bool | b = true ∧ ¬ w ⊆ core K}
  have eq := all C (fun _ _ le _ h => ⟨h.1, fun sub => h.2 (le.trans sub)⟩)
  have impossible : true ∈ C (core K) := by
    rw [eq]
    exact Set.mem_iInter₂.mpr fun w hw =>
      ⟨rfl, fun sub => absent ((Subset.antisymm sub (core_le K hw)) ▸ hw)⟩
  exact impossible.2 (Set.Subset.refl _)

def consequences {Q : Type*} (proofs : Q → Set D) (uses : D → Set P) (w : Set P) : Set Q :=
  {q | ∃ d ∈ proofs q, usable uses w d}

theorem finite_proofs {Q : Type*} (joint : JointWithdrawal K)
    (proofs : Q → Set D) (uses : D → Set P) (fin : ∀ q, (proofs q).Finite) :
    consequences proofs uses (core K) = ⋂ w ∈ K, consequences proofs uses w := by
  ext q
  rw [Set.mem_iInter₂]
  constructor
  · rintro ⟨d,hd,h⟩ w hw
    exact ⟨d, hd, (permanent_iff K uses _).mp h w hw⟩
  · intro cover
    obtain ⟨d,hd,h⟩ := finite_selection K joint uses (proofs q) (fin q) cover
    exact ⟨d, hd, (permanent_iff K uses _).mpr h⟩

/-- Compactness upgrades the finite test when availability of each
individual premise is open on the family of worlds. -/
theorem compact_least [TopologicalSpace (Set P)] (small : IsCompact K)
    (visible : ∀ p : P, IsOpen {w : Set P | p ∈ w}) (joint : JointWithdrawal K) :
    core K ∈ K := by
  let tests : P → Set P := fun p => {p}
  have op : ∀ p, IsOpen {w | usable tests w p} := by
    intro p
    simpa only [usable, tests, Set.singleton_subset_iff] using visible p
  exact (singleton_materialization K).mp
    ((compact_iff small op).mp (finite_selection K joint tests))

namespace Translators

/-- At stage n every translator older than n has retired. -/
def live (n : ℕ) : Set ℕ := {p | n ≤ p}

theorem finite_stage (n : ℕ) : n ∈ live n := Nat.le_refl n

theorem none_permanent : core (range live) = ∅ := by
  ext p
  constructor
  · intro always
    exact (Nat.not_succ_le_self p (always (live (p+1)) (Set.mem_range_self _))).elim
  · simp

theorem retire_together : JointWithdrawal (range live) := by
  intro F fin _
  obtain ⟨n,h⟩ := fin.bddAbove
  exact ⟨live (n+1), Set.mem_range_self _, Set.disjoint_left.mpr
    fun p hp hn => Nat.not_succ_le_self n (le_trans hn (h hp))⟩

theorem no_least : core (range live) ∉ range live := by
  rintro ⟨n,e⟩
  have h := finite_stage n
  rw [e, none_permanent] at h
  exact h

theorem no_finite_menu (F : Set ℕ) (fin : F.Finite) :
    ∃ n, ∀ p ∈ F, p ∉ live n := by
  obtain ⟨_,⟨n,rfl⟩,avoid⟩ := retire_together F fin (by simp [none_permanent])
  exact ⟨n, fun _ hp => Set.disjoint_left.mp avoid hp⟩

theorem discovery_without_retention :
    (∃ f : ℕ → ℕ, ∀ n, f n ∈ live n) ∧
    ¬ ∃ p, ∀ n, p ∈ live n :=
  ⟨⟨id, finite_stage⟩, fun ⟨p,h⟩ => Nat.not_succ_le_self p (h (p+1))⟩

end Translators
end Mettapedia.Logic.TheoryModel.LiveSupports
