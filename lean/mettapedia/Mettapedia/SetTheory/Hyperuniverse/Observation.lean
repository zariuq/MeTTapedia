module

public import Mettapedia.SetTheory.Hyperuniverse.Projection
public import Mettapedia.SetTheory.OpenTower.AntiFounded.Rational

/-!
# When can a finite observation be conclusive?

At depth `n` the identifiable hypersets are **exactly** the embedded
well-founded sets of rank less than `n`. In particular a finite graph
description is not in general a conclusive observation of its own value.
In contrast to identifying the entire object, answering a continuous
discrete-valued question on the compact hyperuniverse only ever needs a
bounded depth, uniform over the possible inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse

open Set Topology TopologicalSpace TopologicalSpace.Compacts
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.SetTheory.OpenTower.AntiFounded
open scoped ZFSet

universe u v

/-- No alternative, including a non-well-founded one, gives this reply. -/
def IdentifiedAt (n : ℕ) (x : HSet.{u}) : Prop :=
  ∀ y, shadowAt y n = shadowAt x n → y = x

theorem not_identifiedAt_zero (x : HSet.{u}) : ¬ IdentifiedAt 0 x := by
  intro h
  have e := (h ∅ (Subsingleton.elim _ _)).trans (h HSet.quineAtom (Subsingleton.elim _ _)).symm
  exact HSet.not_wf_quineAtom (e ▸ HSet.wf_empty)

theorem identifiedAt_succ (n : ℕ) (x : HSet.{u}) :
    IdentifiedAt (n + 1) x ↔ ∀ y ∈ x, IdentifiedAt n y := by
  constructor
  · intro hx y hy z e
    -- Replace one child. Even if the replacement was already present,
    -- recovering the deleted child forces the two to coincide.
    let other := insert z (HSet.sep (· ≠ y) x)
    have same : shadowAt other (n + 1) = shadowAt x (n + 1) := by
      apply Compacts.ext
      ext s
      rw [mem_shadowAt, mem_shadowAt]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases HSet.mem_insert_iff.mp hw with rfl | hw
        · exact ⟨y, hy, e.symm⟩
        · exact ⟨w, (HSet.mem_sep.mp hw).1, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        by_cases h : w = y
        · subst w
          exact ⟨z, HSet.mem_insert_iff.mpr (Or.inl rfl), e⟩
        · exact ⟨w, HSet.mem_insert_iff.mpr (Or.inr (HSet.mem_sep.mpr ⟨hw, h⟩)), rfl⟩
    have inside : y ∈ other := (hx other same).symm ▸ hy
    exact ((HSet.mem_insert_iff.mp inside).resolve_right (fun h => (HSet.mem_sep.mp h).2 rfl)).symm
  · intro known z e
    apply HSet.ext
    intro w
    constructor
    · intro hw
      have h : shadowAt w n ∈ (shadowAt z (n + 1) : Set (Stage n)) :=
        mem_shadowAt.mpr ⟨w, hw, rfl⟩
      rw [e] at h
      obtain ⟨v, hv, eq⟩ := mem_shadowAt.mp h
      exact (known v hv w eq.symm).symm ▸ hv
    · intro hw
      have h : shadowAt w n ∈ (shadowAt x (n + 1) : Set (Stage n)) :=
        mem_shadowAt.mpr ⟨w, hw, rfl⟩
      rw [← e] at h
      obtain ⟨v, hv, eq⟩ := mem_shadowAt.mp h
      exact known w hw v eq ▸ hv

/-- Depth and rank agree with the tower starting at one observation. -/
theorem identifiedAt_iff (n : ℕ) (x : HSet.{u}) :
    IdentifiedAt n x ↔ x ∈ HSet.ofZFSet (V_ (n : Ordinal.{u})) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, ZFSet.vonNeumann_zero, HSet.ofZFSet_empty]
    exact iff_of_false (not_identifiedAt_zero x) (HSet.notMem_empty _)
  | succ n ih =>
    rw [identifiedAt_succ, Nat.cast_succ, ZFSet.vonNeumann_add_one,
      HSet.ofZFSet_powerset, HSet.mem_powerset]
    exact ⟨fun h _ hy => (ih _).mp (h _ hy), fun h _ hy => (ih _).mpr (h hy)⟩

/-- One finite observation suffices precisely on the hereditarily finite sets. -/
theorem exists_identifiedAt_iff (x : HSet.{u}) :
    (∃ n, IdentifiedAt n x) ↔ x ∈ HSet.ofZFSet (V_ Ordinal.omega0) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨w, hw, e⟩ := HSet.mem_ofZFSet_iff.mp ((identifiedAt_iff n x).mp hn)
    exact HSet.mem_ofZFSet_iff.mpr
      ⟨w, ZFSet.mem_vonNeumann.mpr ((ZFSet.mem_vonNeumann.mp hw).trans (Ordinal.natCast_lt_omega0 n)), e⟩
  · intro hx
    obtain ⟨w, hw, e⟩ := HSet.mem_ofZFSet_iff.mp hx
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (ZFSet.mem_vonNeumann.mp hw)
    refine ⟨k + 1, (identifiedAt_iff _ _).mpr (HSet.mem_ofZFSet_iff.mpr ⟨w, ?_, e⟩)⟩
    rw [ZFSet.mem_vonNeumann, hk]
    exact_mod_cast Nat.lt_succ_self k

/-- The one-node loop is determined by all depths together, never at any one depth. -/
theorem quine_depth_gap :
    Determined HSet.quineAtom.{u} ∧ ¬ ∃ n, IdentifiedAt n HSet.quineAtom.{u} := by
  refine ⟨(determined_iff _).mpr (mem_branching.mp quineAtom_mem_branching), fun h => ?_⟩
  obtain ⟨w, _, e⟩ := HSet.mem_ofZFSet_iff.mp ((exists_identifiedAt_iff _).mp h)
  exact HSet.ofZFSet_ne_quineAtom w e

/-- Any open test that accepts a point accepts every alternative
with the same picture at some depth. -/
theorem exists_proj_fibre {s : Set N} {p : N} (hs : IsOpen s) (hp : p ∈ s) :
    ∃ n, ∀ q, proj n q = proj n p → q ∈ s := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hs
  obtain ⟨I, u, hu, sub⟩ := (isOpen_pi_iff.mp hV) (toPi p) hp
  refine ⟨I.sup id, fun q e => sub (a := toPi q) ?_⟩
  intro i hi
  have le : i ≤ I.sup id := Finset.le_sup (f := id) hi
  change proj i q ∈ u i
  rw [← proj_below q _ i le, e, proj_below]
  exact (hu i hi).2

theorem isOpen_proj_fibre (n : ℕ) (p : N) : IsOpen (proj n ⁻¹' {proj n p}) := by
  let _ : DiscreteTopology (Stage n) := Finite.instDiscreteTopology
  exact (isOpen_discrete _).preimage (proj_continuous n)

/-- A finite-depth cylinder is a singleton iff this coordinate identifies
the original hyperset. For the forward implication, the finite graph that
realizes the coordinate is itself determined by all its observations. -/
theorem isolated_at_iff (n : ℕ) (x : HSet.{0}) :
    (∀ q, proj n q = proj n (shadow x) → q = shadow x) ↔ IdentifiedAt n x := by
  constructor
  · intro h
    let a := stageGraph n (proj n (shadow x))
    have fin : FinitePicture (HSet.mk a) := ⟨a, inferInstance, rfl⟩
    have d := (determined_iff _).mpr fin.herSmall
    have at_n : shadowAt (HSet.mk a) n = shadowAt x n := by
      change proj n (shadow (HSet.mk a)) = proj n (shadow x)
      rw [HSet.mk_eq_decorate, shadow_decorate]
      exact stageGraph_approx n _
    have same := h (shadow (HSet.mk a)) at_n
    intro y e
    exact (d y ((h (shadow y) e).trans same.symm)).trans (d x same.symm).symm
  · intro h q eq
    obtain ⟨y, rfl⟩ := shadow_surjective.{0} q
    exact congrArg shadow (h y eq)

theorem isOpen_singleton_shadow_iff (x : HSet.{0}) :
    IsOpen ({shadow x} : Set N) ↔ x ∈ HSet.ofZFSet (V_ Ordinal.omega0) := by
  rw [← exists_identifiedAt_iff]
  constructor
  · intro h
    obtain ⟨n, alone⟩ := exists_proj_fibre h (mem_singleton _)
    exact ⟨n, (isolated_at_iff n x).mp alone⟩
  · rintro ⟨n, h⟩
    have e : proj n ⁻¹' {proj n (shadow x)} = {shadow x} :=
      Subset.antisymm (fun q eq => (isolated_at_iff n x).mpr h q eq)
        (singleton_subset_iff.mpr rfl)
    exact e ▸ isOpen_proj_fibre n (shadow x)

/-- Every isolated point comes from a hereditarily finite set. -/
theorem isOpen_singleton_iff (p : N) :
    IsOpen ({p} : Set N) ↔ decorateN p ∈ HSet.ofZFSet (V_ Ordinal.omega0) := by
  rw [← isOpen_singleton_shadow_iff, shadow_decorateN]

/-- Compactness turns a per-input bound for a discrete observation into
a single sufficient depth. This gives existence, not an algorithm for
extracting the bound from an arbitrary term. -/
theorem continuous_iff_finite_observation {Y : Type v} [TopologicalSpace Y] [DiscreteTopology Y]
    (f : N → Y) : Continuous f ↔ ∃ n, ∃ g : Stage n → Y, f = g ∘ proj n := by
  constructor
  · intro h
    have localDepth (p : N) : ∃ n, ∀ q, proj n q = proj n p → f q = f p :=
      exists_proj_fibre ((isOpen_discrete {f p}).preimage h) (p := p) rfl
    choose depth determines using localDepth
    obtain ⟨t, cover⟩ := isCompact_univ.elim_finite_subcover
      (fun p => proj (depth p) ⁻¹' {proj (depth p) p})
      (fun p => isOpen_proj_fibre _ p)
      (fun p _ => mem_iUnion.mpr ⟨p, rfl⟩)
    let n := t.sup depth
    refine ⟨n, f ∘ stagePoint n, ?_⟩
    funext p
    obtain ⟨q, hq, hp⟩ := mem_iUnion₂.mp (cover (mem_univ p))
    have le : depth q ≤ n := Finset.le_sup hq
    refine (determines q p hp).trans (determines q (stagePoint n (proj n p)) ?_).symm
    rw [← proj_below _ n _ le, stagePoint_proj, proj_below]
    exact hp
  · rintro ⟨n, g, rfl⟩
    let _ : DiscreteTopology (Stage n) := Finite.instDiscreteTopology
    exact continuous_of_discreteTopology.comp (proj_continuous n)

/-- Uniform membership tests at one resolution are possible exactly
when this resolution identifies the queried element. -/
theorem tests_membership_at_iff (n : ℕ) (y : HSet.{u}) :
    (∀ x : HSet.{u}, shadowAt y n ∈ (shadowAt x (n + 1) : Set (Stage n)) ↔ y ∈ x) ↔
      IdentifiedAt n y := by
  constructor
  · intro test z e
    have mem : y ∈ ({z} : HSet.{u}) := (test _).mp
      (mem_shadowAt.mpr ⟨z, HSet.mem_singleton_self _, e⟩)
    exact (HSet.mem_singleton.mp mem).symm
  · intro h x
    rw [mem_shadowAt]
    exact ⟨fun ⟨z, hz, e⟩ => h z e ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩

/-- If the container may have arbitrarily many but finitely many
members, the criterion for correct membership in the limit is a
singleton fibre of the query. -/
theorem tests_finite_membership_iff (y : HSet.{u}) :
    (∀ x : HSet.{u}, SmallMembers Cardinal.aleph0 x →
      (member (shadow y) (shadow x) ↔ y ∈ x)) ↔ Determined y := by
  constructor
  · intro test z e
    have small : SmallMembers Cardinal.aleph0 ({z} : HSet.{u}) :=
      ⟨PUnit, fun _ => z, Cardinal.mk_lt_aleph0, fun w =>
        ⟨fun hw => ⟨PUnit.unit, (HSet.mem_singleton.mp hw).symm⟩,
         fun ⟨_, hw⟩ => HSet.mem_singleton.mpr hw.symm⟩⟩
    have yes : member (shadow y) (shadow ({z} : HSet.{u})) := by
      rw [← e]
      exact member_shadow_of_mem (HSet.mem_singleton_self _)
    exact (HSet.mem_singleton.mp ((test _ small).mp yes)).symm
  · intro det x hx
    refine ⟨fun h => ?_, member_shadow_of_mem⟩
    have same := shadow_children hx (shadow_insert_iff.mpr h).symm
    have seen : shadow y ∈ shadow '' {z | z ∈ x} :=
      same.symm.subset ⟨y, HSet.mem_insert_iff.mpr (Or.inl rfl), rfl⟩
    obtain ⟨z, hz, e⟩ := seen
    exact det z e ▸ hz

/-- Without a branching bound on the container, access to the *whole*
thread gives exactly the same uniformly valid membership queries as
access to a single sufficient stage. The counterexample for each
unidentifiable query is one countable family of impostors. -/
theorem tests_membership_iff (y : HSet.{u}) :
    (∀ x : HSet.{u}, member (shadow y) (shadow x) ↔ y ∈ x) ↔
      ∃ n, IdentifiedAt n y := by
  constructor
  · intro test
    by_contra h
    have alternatives : ∀ n : ℕ, ∃ z, shadowAt z n = shadowAt y n ∧ z ≠ y := by
      intro n
      by_contra no
      exact h ⟨n, fun z e => by_contra fun ne => no ⟨z, e, ne⟩⟩
    choose z agrees differs using alternatives
    let x := HSet.range fun i : ULift.{u} ℕ => HSet.Presentation.choice.graph (z i.down)
    have mem (w : HSet.{u}) : w ∈ x ↔ ∃ n, z n = w := by
      simp only [x, HSet.mem_range, HSet.Presentation.choice.mk_graph]
      exact ⟨fun ⟨i, e⟩ => ⟨i.down, e⟩, fun ⟨n, e⟩ => ⟨⟨n⟩, e⟩⟩
    have predicted : member (shadow y) (shadow x) := by
      rw [member_iff_mem_decode]
      intro n
      exact mem_shadowAt.mpr ⟨z n, (mem _).mpr ⟨n, rfl⟩, agrees n⟩
    obtain ⟨k, hk⟩ := (mem y).mp ((test x).mp predicted)
    exact differs k hk
  · rintro ⟨n, hn⟩ x
    rw [member_iff_mem_decode]
    exact ⟨fun predicted => ((tests_membership_at_iff n y).mpr hn x).mp (predicted n),
      fun h => (member_iff_mem_decode _ _).mp (member_shadow_of_mem h)⟩

end Mettapedia.SetTheory.Hyperuniverse
