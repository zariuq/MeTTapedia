module

public import Mettapedia.SetTheory.Hyperuniverse.Finite
public import Mettapedia.SetTheory.Hyperuniverse.Hosted
public import Mettapedia.SetTheory.OpenTower.AntiFounded.Approximants
public import Mathlib.Topology.DiscreteSubset

/-!
# What survives every finite observation of a hyperset?

The compact hyperuniverse records coherent finite-depth observations, including
those of infinitely branching sets. Its membership is not in general the direct
image of membership. Taking all observations closes the set of possible child
observations: the witnesses at different depths need not be the same child.

Compare Abramsky, *A Cook's Tour of the Finitary Non-Well-Founded Sets*, §6,
and Kozen and Ruozzi, *Applications of Metric Coinduction*, §6.3. We use the
finite levels of the Vietoris limit directly, without choosing a metric.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse

open Set Topology TopologicalSpace TopologicalSpace.Compacts
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.SetTheory.OpenTower.AntiFounded

universe u

/-- No bound on the number of children: their pictures live in a finite stage. -/
noncomputable def shadowAt (x : HSet.{u}) : (n : ℕ) → Stage n
  | 0 => PUnit.unit
  | n + 1 =>
    ⟨{s | ∃ y ∈ x, shadowAt y n = s}, (Set.toFinite _).isCompact⟩

theorem mem_shadowAt {x : HSet.{u}} {n : ℕ} {s : Stage n} :
    s ∈ (shadowAt x (n + 1) : Set (Stage n)) ↔ ∃ y ∈ x, shadowAt y n = s := by
  rw [shadowAt]
  rfl

theorem shadowAt_compat (x : HSet.{u}) (n : ℕ) :
    bond n (shadowAt x (n + 1)) = shadowAt x n := by
  induction n generalizing x with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    apply Compacts.ext
    rw [bond_succ, coe_map]
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨y, hy, rfl⟩ := mem_shadowAt.mp ht
      exact mem_shadowAt.mpr ⟨y, hy, (ih y).symm⟩
    · intro hs
      obtain ⟨y, hy, rfl⟩ := mem_shadowAt.mp hs
      exact ⟨shadowAt y (n + 1), mem_shadowAt.mpr ⟨y, hy, rfl⟩, ih y⟩

/-- The complete thread of finite observations, not a finite encoding. -/
noncomputable def shadow (x : HSet.{u}) : N :=
  ⟨shadowAt x, shadowAt_compat x⟩

theorem shadowAt_eq_iff (n : ℕ) (x y : HSet.{u}) :
    shadowAt x n = shadowAt y n ↔ Approx (n : Ordinal.{u}) x y := by
  induction n generalizing x y with
  | zero => exact ⟨fun _ => approx_zero _ _, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    constructor
    · intro h
      apply approx_iff.mpr
      intro β hβ
      have le : β ≤ (n : Ordinal.{u}) := Order.lt_succ_iff.mp (by simpa using hβ)
      constructor
      · intro a ha
        have hm : shadowAt a n ∈ (shadowAt x (n + 1) : Set (Stage n)) :=
          mem_shadowAt.mpr ⟨a, ha, rfl⟩
        rw [h] at hm
        obtain ⟨b, hb, e⟩ := mem_shadowAt.mp hm
        exact ⟨b, hb, ((ih a b).mp e.symm).mono le⟩
      · intro b hb
        have hm : shadowAt b n ∈ (shadowAt y (n + 1) : Set (Stage n)) :=
          mem_shadowAt.mpr ⟨b, hb, rfl⟩
        rw [← h] at hm
        obtain ⟨a, ha, e⟩ := mem_shadowAt.mp hm
        exact ⟨a, ha, ((ih a b).mp e).mono le⟩
    · intro h
      have step := approx_iff.mp h n (by exact_mod_cast Nat.lt_succ_self n)
      apply Compacts.ext
      ext s
      rw [mem_shadowAt, mem_shadowAt]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨b, hb, e⟩ := step.1 a ha
        exact ⟨b, hb, ((ih a b).mpr e).symm⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, ha, e⟩ := step.2 b hb
        exact ⟨a, ha, (ih a b).mpr e⟩

theorem shadow_eq_iff (x y : HSet.{u}) :
    shadow x = shadow y ↔ ∀ n : ℕ, Approx (n : Ordinal.{u}) x y :=
  ⟨fun e n => (shadowAt_eq_iff n x y).mp (congrArg (proj n) e),
   fun a => N.ext (funext fun n => (shadowAt_eq_iff n x y).mpr (a n))⟩

/-- The unique successor-preserving reading is a section of the projection. -/
theorem shadow_section (f : N → HSet.{u})
    (children : ∀ p y, y ∈ f p ↔ ∃ q, member q p ∧ y = f q)
    (p : N) : shadow (f p) = p := by
  ext n
  change shadowAt (f p) n = proj n p
  induction n generalizing p with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    apply Compacts.ext
    rw [coe_proj_succ]
    ext s
    rw [mem_shadowAt]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨q, hq, rfl⟩ := (children p y).mp hy
      exact ⟨q, (member_iff_mem_decode _ _).mp hq, (ih q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨f q, (children p _).mpr ⟨q, (member_iff_mem_decode _ _).mpr hq, rfl⟩,
        ih q⟩

/-- Reading the membership graph of a compact value recovers every coordinate. -/
theorem shadow_decorateN (p : N) : shadow (decorateN p) = p :=
  shadow_section decorateN (fun _ _ => decorateN_mem) p

theorem shadow_surjective : Function.Surjective shadow.{u} := by
  let r := fun a b : ULift.{u} N => member b.down a.down
  let f := fun p : N => HSet.decorate r ⟨p⟩
  intro p
  refine ⟨f p, shadow_section f ?_ p⟩
  intro t y
  exact HSet.mem_decorate.trans
    ⟨fun ⟨q, hq, e⟩ => ⟨q.down, hq, e.symm⟩, fun ⟨q, hq, e⟩ => ⟨⟨q⟩, hq, e.symm⟩⟩

theorem shadow_decorate {α : Type} [Finite α] (r : α → α → Prop) (a : α) :
    shadow (HSet.decorate r a) = approx r a := by
  ext n
  change shadowAt (HSet.decorate r a) n = approxAt r a n
  induction n generalizing a with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    apply Compacts.ext
    rw [approxAt_succ_coe]
    ext s
    rw [mem_shadowAt]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, hb, rfl⟩ := HSet.mem_decorate.mp hy
      exact ⟨⟨b, hb⟩, (ih b).symm⟩
    · rintro ⟨⟨b, hb⟩, rfl⟩
      exact ⟨HSet.decorate r b, HSet.decorate_mem_decorate hb, ih b⟩

/-- The extension agrees with the existing finite embedding regardless of
which finite presentation was chosen. -/
theorem shadow_finite (x : FinitePresented) : shadow x.val = finiteEmbed x := by
  rcases x with ⟨_, G, rfl, hfin⟩
  rw [finiteEmbed_mk]
  exact (congrArg shadow (HSet.mk_eq_decorate G)).trans (shadow_decorate G.edge G.point)

/-- At finite depth one sees exactly the direct image. -/
theorem proj_shadow_succ (x : HSet.{u}) (n : ℕ) :
    (proj (n + 1) (shadow x) : Set (Stage n)) = proj n '' (shadow '' {y | y ∈ x}) := by
  rw [image_image]
  ext s
  exact mem_shadowAt

theorem proj_closure (n : ℕ) (s : Set N) :
    proj n '' closure s = proj n '' s := by
  have closed : IsClosed (proj n '' s) := (Set.toFinite _).isClosed
  exact Subset.antisymm
    ((image_closure_subset_closure_image (proj_continuous n)).trans closed.closure_eq.subset)
    (image_mono subset_closure)

/-- At the limit one sees the topological closure of the direct image. -/
theorem decode_shadow (x : HSet.{u}) :
    (decode (shadow x) : Set N) = closure (shadow '' {y | y ∈ x}) := by
  let K : Compacts N := ⟨closure (shadow '' {y | y ∈ x}), isClosed_closure.isCompact⟩
  have he : shadow x = encode K := by
    ext n
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n =>
      apply Compacts.ext
      change (proj (n + 1) (shadow x) : Set (Stage n)) =
        proj n '' closure (shadow '' {y | y ∈ x})
      rw [proj_closure, proj_shadow_succ]
  rw [he, decode_encode]
  rfl

theorem member_shadow_iff (p : N) (x : HSet.{u}) :
    member p (shadow x) ↔ p ∈ closure (shadow '' {y | y ∈ x}) := by
  rw [member_iff_mem_decode, decode_shadow]

theorem member_shadow_of_mem {y x : HSet.{u}} (h : y ∈ x) : member (shadow y) (shadow x) :=
  (member_shadow_iff _ _).mpr (subset_closure ⟨y, h, rfl⟩)

/-- Exact recovery needs both no new limit members and no collapsed
distinction between an actual member and an outsider. -/
theorem reflects_mem_iff (x : HSet.{u}) :
    (∀ y, member (shadow y) (shadow x) → y ∈ x) ↔
      IsClosed (shadow '' {y | y ∈ x}) ∧
        ∀ y ∈ x, ∀ z, shadow y = shadow z → z ∈ x := by
  constructor
  · intro reflect
    constructor
    · apply isClosed_of_closure_subset
      intro p hp
      obtain ⟨y, rfl⟩ := shadow_surjective.{u} p
      exact ⟨y, reflect y ((member_shadow_iff _ _).mpr hp), rfl⟩
    · intro y hy z e
      apply reflect
      rw [← e]
      exact member_shadow_of_mem hy
  · rintro ⟨closed, saturated⟩ z hz
    rw [member_shadow_iff, closed.closure_eq] at hz
    obtain ⟨y, hy, e⟩ := hz
    exact saturated y hy z e

/-- Adding a child has no finite effect exactly when its projected
observation is already a member. -/
theorem shadow_insert_iff {x y : HSet.{u}} :
    shadow (insert y x) = shadow x ↔ member (shadow y) (shadow x) := by
  constructor
  · intro e
    rw [← e]
    exact member_shadow_of_mem (HSet.mem_insert_iff.mpr (Or.inl rfl))
  · intro h
    apply encodeEquiv.symm.injective
    apply Compacts.ext
    change (decode (shadow (insert y x)) : Set N) = (decode (shadow x) : Set N)
    rw [decode_shadow, decode_shadow]
    apply Subset.antisymm
    · apply closure_minimal _ isClosed_closure
      rintro _ ⟨z, hz, rfl⟩
      rcases HSet.mem_insert_iff.mp hz with rfl | hz
      · exact (member_shadow_iff _ _).mp h
      · exact subset_closure ⟨z, hz, rfl⟩
    · apply closure_mono
      exact image_mono fun _ hy => HSet.mem_insert_iff.mpr (Or.inr hy)

/-- Equality of all finite observations singles out this hyperset even
among alternatives with arbitrary branching. -/
def Determined (x : HSet.{u}) : Prop :=
  ∀ y, shadow y = shadow x → y = x

variable {x y : HSet.{u}}

/-- No outsider can be added without changing a determined value. -/
theorem Determined.reflect (hx : Determined x) (h : member (shadow y) (shadow x)) : y ∈ x := by
  have e := hx _ (shadow_insert_iff.mpr h)
  exact e ▸ (show y ∈ insert y x from HSet.mem_insert_iff.mpr (Or.inl rfl))

/-- No member can be removed either: it is isolated among the siblings.
The separating open is the complement of the remaining compact value. -/
theorem Determined.separate (hx : Determined x) (hy : y ∈ x) :
    ∃ U : Set N, IsOpen U ∧ shadow y ∈ U ∧ ∀ z ∈ x, shadow z ∈ U → z = y := by
  let rest := HSet.sep (· ≠ y) x
  have outside : ¬ member (shadow y) (shadow rest) := by
    intro h
    have e : insert y rest = x := by
      apply HSet.ext
      intro z
      rw [HSet.mem_insert_iff, HSet.mem_sep]
      by_cases hz : z = y
      · exact iff_of_true (Or.inl hz) (hz.symm ▸ hy)
      · exact ⟨fun h => (h.resolve_left hz).1, fun h => Or.inr ⟨h, hz⟩⟩
    have same : shadow rest = shadow x := (shadow_insert_iff.mpr h).symm.trans (congrArg shadow e)
    have bad : y ∈ rest := (hx rest same).symm ▸ hy
    exact (HSet.mem_sep.mp bad).2 rfl
  refine ⟨(decode (shadow rest) : Set N)ᶜ, (decode (shadow rest)).isCompact.isClosed.isOpen_compl,
    fun h => outside ((member_iff_mem_decode _ _).mpr h), ?_⟩
  intro z hz h
  by_contra ne
  exact h ((member_iff_mem_decode _ _).mp
    (member_shadow_of_mem (HSet.mem_sep.mpr ⟨hz, ne⟩)))

theorem Determined.mem (hx : Determined x) (hy : y ∈ x) : Determined y := by
  intro z e
  have hz : z ∈ x := hx.reflect (e.symm ▸ member_shadow_of_mem hy)
  obtain ⟨_, _, inside, alone⟩ := hx.separate hy
  exact alone z hz (e.symm ▸ inside)

open Cardinal

theorem Determined.finitelyMany (hx : Determined x) : SmallMembers ℵ₀ x := by
  have closed := ((reflects_mem_iff x).mp (fun _ => hx.reflect)).1
  have finite : (shadow '' {y | y ∈ x}).Finite := by
    apply closed.isCompact.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨U, hU, h, alone⟩ := hx.separate hy
    refine ⟨U, hU, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨h, y, hy, rfl⟩)⟩
    rintro _ ⟨hz, z, hz', rfl⟩
    exact congrArg shadow (alone z hz' hz)
  obtain ⟨ι, g, hg, covers⟩ := exists_injective_members x
  let f : ι → shadow '' {y | y ∈ x} := fun i =>
    ⟨shadow (g i), g i, (covers _).mpr ⟨i, rfl⟩, rfl⟩
  have inj : Function.Injective f := by
    intro i j e
    exact hg (hx.mem ((covers _).mpr ⟨j, rfl⟩) _ (congrArg Subtype.val e))
  let _ : Finite (shadow '' {y | y ∈ x}) := finite
  exact ⟨ι, g, mk_lt_aleph0_iff.mpr (Finite.of_injective f inj), covers⟩

theorem Determined.herSmall (hx : Determined x) : HerSmall ℵ₀ x := by
  intro z hz
  have d : Determined z := by
    induction hz with
    | refl => exact hx
    | tail _ step ih => exact ih.mem step
  exact d.finitelyMany

/-- Finite branching on just one side suffices. Both direct images are
then finite and closed, so one can choose an actual child in either direction. -/
theorem shadow_children (hx : SmallMembers ℵ₀ x) (e : shadow x = shadow y) :
    shadow '' {z | z ∈ x} = shadow '' {z | z ∈ y} := by
  obtain ⟨ι, g, hg, covers⟩ := hx
  let _ : Finite ι := mk_lt_aleph0_iff.mp hg
  have fin : (shadow '' {z | z ∈ x}).Finite := by
    refine (finite_range (shadow ∘ g)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, rfl⟩ := (covers z).mp hz
    exact ⟨i, rfl⟩
  have same : closure (shadow '' {z | z ∈ x}) = closure (shadow '' {z | z ∈ y}) := by
    rw [← decode_shadow, ← decode_shadow, e]
  rw [fin.isClosed.closure_eq] at same
  have fin' : (shadow '' {z | z ∈ y}).Finite :=
    fin.subset (subset_closure.trans same.symm.subset)
  exact same.trans fin'.isClosed.closure_eq

/-- All finite pictures together identify precisely the hereditarily
finitely branching hypersets. The competing hyperset need not be finitely
branching and neither side need have a finite presentation. -/
theorem determined_iff (x : HSet.{u}) : Determined x ↔ HerSmall ℵ₀ x := by
  refine ⟨Determined.herSmall, fun hx y e => ?_⟩
  apply Eq.symm
  refine HSet.eq_of_isBisimulation
    (R := fun a b => HerSmall ℵ₀ a ∧ shadow a = shadow b) ?_ ⟨hx, e.symm⟩
  rintro a b ⟨ha, he⟩
  have same := shadow_children ha.smallMembers he
  constructor
  · intro c hc
    obtain ⟨d, hd, h⟩ := same.subset (show shadow c ∈ shadow '' {z | z ∈ a} from ⟨c, hc, rfl⟩)
    exact ⟨d, hd, ha.mem hc, h.symm⟩
  · intro d hd
    obtain ⟨c, hc, h⟩ := same.symm.subset (show shadow d ∈ shadow '' {z | z ∈ b} from ⟨d, hd, rfl⟩)
    exact ⟨c, hc, ha.mem hc, h⟩

/-- The distinction not recovered by all finite observations. -/
theorem chains_collision :
    shadow chains.{u} = shadow (insert HSet.quineAtom chains.{u}) ∧
      chains.{u} ≠ insert HSet.quineAtom chains :=
  ⟨(shadow_eq_iff _ _).mpr chains_agree_to_finite_depth, chains_ne_chains_with_quineAtom⟩

/-- The full prediction Ω is present in the compact value but absent even
as the projection of an actual member of the original set. -/
theorem chains_new_member :
    member (shadow HSet.quineAtom.{u}) (shadow chains.{u}) ∧
      shadow HSet.quineAtom.{u} ∉ shadow '' {y | y ∈ chains.{u}} := by
  refine ⟨shadow_insert_iff.mp chains_collision.1.symm, ?_⟩
  rintro ⟨y, hy, e⟩
  have det := (determined_iff _).mpr (mem_branching.mp quineAtom_mem_branching.{u})
  obtain ⟨n, hn⟩ := mem_chains.mp hy
  exact HSet.not_wf_quineAtom ((hn.trans (det y e)) ▸ chain_wf n)

/-- Closed images alone do not suffice: the singleton has closed image,
yet the distinct hyperset with one extra child passes the membership test. -/
theorem closed_image_not_enough :
    IsClosed (shadow '' {y | y ∈ ({chains.{u}} : HSet.{u})}) ∧
      member (shadow (insert HSet.quineAtom chains.{u})) (shadow {chains.{u}}) ∧
      insert HSet.quineAtom chains.{u} ∉ ({chains.{u}} : HSet.{u}) := by
  refine ⟨?_, ?_, fun h => chains_collision.2 (HSet.mem_singleton.mp h).symm⟩
  · simp only [HSet.mem_singleton, ofPred_eq_eq_singleton, image_singleton]
    exact isClosed_singleton
  · rw [← chains_collision.1]
    exact member_shadow_of_mem (HSet.mem_singleton_self _)

end Mettapedia.SetTheory.Hyperuniverse
