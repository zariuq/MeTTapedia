module

public import Mettapedia.SetTheory.Hyperuniverse.Continuation
public import Mettapedia.SetTheory.Hyperuniverse.ContinuousFamily

/-!
# When search and map commute with compact observation

A projected member need not come from any one original witness. Singleton
inputs force the pointwise translation of a query. Subfamilies of the
hosted universal point then test every subset of the observation space,
making the topological conditions necessary, not just sufficient.

These laws compare existence and extensional images, not proof counts,
occurrence positions, or the costs of enumerating answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse

open Set Topology
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.SetTheory.OpenTower.AntiFounded

namespace QueryTransport

/-- Only observations of actual members, before topological closure. -/
noncomputable def reports (x : HSet.{0}) : Set N := shadow '' {y | y ∈ x}

theorem reports_singleton (y : HSet.{0}) : reports {y} = {shadow y} := by
  ext p
  simp [reports, HSet.mem_singleton, eq_comm]

/-- Every subset, even a nonclosed one, can occur before projection. -/
theorem reports_onto : Function.Surjective reports := by
  intro s
  refine ⟨HSet.sep (fun y => shadow y ∈ s) (decorateN univSet), ?_⟩
  ext p
  simp only [reports, Set.mem_image, Set.mem_ofPred_eq, HSet.mem_sep]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy.2
  · intro hp
    refine ⟨decorateN p, ⟨?_, ?_⟩, shadow_decorateN p⟩
    · exact (member_iff_decorateN_mem p univSet).mp (member_univ p)
    · rwa [shadow_decorateN]

/-- The receiving query is evaluated over the members of the projected set. -/
def PreservesSome (P : HSet.{0} → Prop) (q : Set N) : Prop :=
  ∀ x : HSet.{0}, (∃ y ∈ x, P y) ↔ ∃ z, member z (shadow x) ∧ z ∈ q

theorem preservesSome_iff (P : HSet.{0} → Prop) (q : Set N) :
    PreservesSome P q ↔ (∀ y, P y ↔ shadow y ∈ q) ∧ IsOpen q := by
  constructor
  · intro h
    have same (y : HSet.{0}) : P y ↔ shadow y ∈ q := by
      have e := h {y}
      have one (p : N) : member p (shadow ({y} : HSet.{0})) ↔ p = shadow y := by
        rw [member_shadow_iff]
        change p ∈ closure (reports {y}) ↔ _
        rw [reports_singleton, closure_singleton, Set.mem_singleton_iff]
      simp only [one] at e
      simpa [HSet.mem_singleton] using e
    refine ⟨same, isClosed_compl_iff.mp (isClosed_of_closure_subset ?_)⟩
    obtain ⟨x, hx⟩ := reports_onto qᶜ
    intro z hz hq
    rw [← hx] at hz
    obtain ⟨y, hy, hP⟩ := (h x).mpr ⟨z, (member_shadow_iff z x).mpr hz, hq⟩
    have outside : shadow y ∈ reports x := ⟨y, hy, rfl⟩
    rw [hx] at outside
    exact outside ((same y).mp hP)
  · rintro ⟨same, op⟩ x
    constructor
    · rintro ⟨y, hy, hP⟩
      exact ⟨_, member_shadow_of_mem hy, (same y).mp hP⟩
    · rintro ⟨z, hz, hq⟩
      obtain ⟨_, hit, y, hy, rfl⟩ :=
        mem_closure_iff.mp ((member_shadow_iff z x).mp hz) q op hq
      exact ⟨y, hy, (same y).mpr hit⟩

def PreservesAll (P : HSet.{0} → Prop) (q : Set N) : Prop :=
  ∀ x : HSet.{0}, (∀ y ∈ x, P y) ↔ ∀ z, member z (shadow x) → z ∈ q

theorem preservesAll_iff (P : HSet.{0} → Prop) (q : Set N) :
    PreservesAll P q ↔ (∀ y, P y ↔ shadow y ∈ q) ∧ IsClosed q := by
  have neg : PreservesAll P q ↔ PreservesSome (fun y => ¬ P y) qᶜ := by
    apply forall_congr'
    intro x
    conv => rhs; rw [← not_iff_not]
    simp
  rw [neg, preservesSome_iff, isOpen_compl_iff]
  apply and_congr_left'
  exact forall_congr' fun _ => not_iff_not

/-- Both polarities can move across every such query exactly when
one finite observation computes the predicate on both sides. -/
theorem both_iff_finite (P : HSet.{0} → Prop) (q : N → Bool) :
    (PreservesSome P (q ⁻¹' {true}) ∧ PreservesAll P (q ⁻¹' {true})) ↔
      ∃ n, ∃ t : Stage n → Bool, q = t ∘ proj n ∧ ∀ y, P y ↔ t (shadowAt y n) = true := by
  rw [preservesSome_iff, preservesAll_iff]
  constructor
  · rintro ⟨⟨same, op⟩, _, cl⟩
    have cq : Continuous q := (continuous_bool_rng true).mpr ⟨cl, op⟩
    obtain ⟨n,t,rfl⟩ := (continuous_iff_finite_observation q).mp cq
    exact ⟨n,t,rfl,same⟩
  · rintro ⟨n,t,rfl,same⟩
    have cq := (continuous_iff_finite_observation (t ∘ proj n)).mpr ⟨n,t,rfl⟩
    obtain ⟨cl,op⟩ := (continuous_bool_rng true).mp cq
    exact ⟨⟨same, op⟩, same, cl⟩

/-- The extension of a predicate from singletons is not enough:
testing for the infinite loop finds a new match among the limits. -/
theorem loop_not_preserved :
    ¬ PreservesSome (fun y => shadow y = shadow HSet.quineAtom.{0})
        {shadow HSet.quineAtom.{0}} := by
  intro h
  obtain ⟨z,hz,he⟩ := (h chains).mpr ⟨_, chains_new_member.1, rfl⟩
  exact chains_new_member.2 ⟨z, hz, he⟩

/-- The elementwise action followed by observation, versus the
ordinary direct image of the members of the compact point. -/
def PreservesMap (p : HSet.Presentation.{0}) (f : HSet.{0} → HSet.{0}) (g : N → N) : Prop :=
  ∀ x : HSet.{0}, {z | member z (shadow (HSet.image p x (fun y => f y.1)))} =
    g '' {z | member z (shadow x)}

theorem reports_map (p : HSet.Presentation.{0}) (f : HSet.{0} → HSet.{0})
    (x : HSet.{0}) :
    reports (HSet.image p x (fun y => f y.1)) = (shadow ∘ f) '' {y | y ∈ x} := by
  ext z
  simp only [reports, Set.mem_image, Set.mem_ofPred_eq, HSet.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.1, a.2, rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

/-- Naturality of map for *all* source collections forces continuity.
Pointwise agreement is necessary but on its own does not suffice. -/
theorem preservesMap_iff (p : HSet.Presentation.{0}) (f : HSet.{0} → HSet.{0})
    (g : N → N) :
    PreservesMap p f g ↔ shadow ∘ f = g ∘ shadow ∧ Continuous g := by
  have observed (x : HSet.{0}) :
      {z | member z (shadow x)} = closure (reports x) :=
    Set.ext fun z => member_shadow_iff z x
  simp only [PreservesMap, observed, reports_map]
  have commute (h : shadow ∘ f = g ∘ shadow) (x : HSet.{0}) :
      (shadow ∘ f) '' {y | y ∈ x} = g '' reports x := by
    rw [h, reports, image_image]
    rfl
  constructor
  · intro h
    have same : shadow ∘ f = g ∘ shadow := by
      funext y
      have e := h {y}
      rw [reports_singleton, closure_singleton, image_singleton] at e
      have one : {a | a ∈ ({y} : HSet.{0})} = ({y} : Set HSet.{0}) :=
        Set.ext fun _ => HSet.mem_singleton
      rw [one, image_singleton, closure_singleton] at e
      exact Set.singleton_injective e
    refine ⟨same, continuous_iff_image_closure_subset_closure_image.mpr ?_⟩
    intro s
    obtain ⟨x, rfl⟩ := reports_onto s
    rw [← h x, commute same]
  · rintro ⟨same, cg⟩ x
    rw [commute same, cg.isClosedMap.closure_image_eq_of_continuous cg]

/-- Positive case: filling unresolved tips by each answer in turn
commutes with observation, even over infinitely many alternatives. -/
theorem fill_preservesMap (p : HSet.Presentation.{0}) (n : ℕ) (s : Stage n) :
    PreservesMap p (fun y => Continuation.fill y n s) (Continuation.act n s) := by
  refine (preservesMap_iff ..).mpr ⟨?_, Continuation.act_continuous n s⟩
  funext y
  apply N.ext
  funext k
  change proj k (shadow (Continuation.fill y n s)) =
    proj k (shadow (Continuation.fill (decorateN (shadow y)) n s))
  have more := (Continuation.test y (decorateN (shadow y)) k n s).mpr
    (fun _ => congrArg (proj k) (shadow_decorateN (shadow y)).symm)
  have le : k ≤ k + n := Nat.le_add_right _ _
  rw [← proj_below _ (k+n) _ le, ← proj_below (shadow (Continuation.fill
    (decorateN (shadow y)) n s)) (k+n) _ le]
  exact congrArg (fun t => below (k+n) t k le) more

/-- Negative case: exact agreement at every argument, yet some image fails. -/
theorem pointwise_not_enough :
    ∃ (f : HSet.{0} → HSet.{0}) (g : N → N),
      shadow ∘ f = g ∘ shadow ∧ ¬ PreservesMap HSet.Presentation.choice f g := by
  let g : N → N := fun z => jumpFamily ⟨z, member_univ z⟩
  refine ⟨decorateN ∘ g ∘ shadow, g, ?_, ?_⟩
  · funext x
    exact shadow_decorateN _
  · intro h
    exact not_continuous_jumpFamily (((preservesMap_iff ..).mp h).2.comp continuous_subtype_val)

end QueryTransport
end Mettapedia.SetTheory.Hyperuniverse
