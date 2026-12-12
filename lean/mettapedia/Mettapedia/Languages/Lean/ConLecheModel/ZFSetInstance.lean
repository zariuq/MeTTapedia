module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Cardinal.Regular
public import Mettapedia.Languages.Lean.ConLecheModel.CoreSoundness

/-!
# Instantiating `ConLeche.SetTheory` on Mathlib's `ZFSet` from `ω` Inaccessible Cardinals

Given `OmegaInaccessibles.{u}` — a strictly increasing `ℕ`-indexed sequence of strongly
inaccessible cardinals `κ : ℕ → Cardinal.{u}` — the von Neumann stages `V_ (κ n).ord` in
Mathlib's `ZFSet.{u}` form an `ω`-chain of Grothendieck universes, giving a full
`ConLeche.SetTheory ZFSet.{u}` instance with zero `sorry`s and standard Lean axioms only.

Combined with `CoreSoundness`, this discharges `SafeVEnv.consistent` directly from
`OmegaInaccessibles.{u}` — matching the exact consistency-strength hypothesis of
*The Type Theory of Lean* (`lean4lean-model`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Cardinal Order ZFSet
open ConLeche

universe u

/-- `ω` strictly increasing strongly inaccessible cardinals in `Cardinal.{u}`. -/
def OmegaInaccessibles : Prop :=
  ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible

/-- Arbitrary Lean-level replacement image on `ZFSet.{u}`, built via indexed `ZFSet.iUnion`
over the small subtype `{w // w ∈ a}` (no first-order definability restriction). -/
noncomputable def zfImage (f : ZFSet.{u} → ZFSet.{u}) (a : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ w : a, ({f w.1} : ZFSet.{u})

theorem mem_zfImage {f : ZFSet.{u} → ZFSet.{u}} {a z : ZFSet.{u}} :
    z ∈ zfImage f a ↔ ∃ w ∈ a, z = f w := by
  unfold zfImage
  rw [ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨w, hw⟩, hz⟩
    exact ⟨w, hw, ZFSet.mem_singleton.mp hz⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, ZFSet.mem_singleton.mpr rfl⟩

/-- Every strongly inaccessible cardinal `κ` yields a Grothendieck universe `V_ κ.ord`
in `ZFSet.{u}` satisfying `ConLeche.IsTGUniverse`. -/
theorem isTGUniverse_vonNeumann {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    IsTGUniverse (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (V_ κ.ord) := by
  have hlim : IsSuccLimit κ.ord :=
    Cardinal.isSuccLimit_ord (le_of_lt hκ.aleph0_lt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Transitivity
    intro y z hy hz
    exact ZFSet.isTransitive_vonNeumann κ.ord y hy hz
  · -- 2. Subsets of members are members
    intro y z hy hzy
    rw [ZFSet.mem_vonNeumann] at hy ⊢
    exact (ZFSet.rank_mono hzy).trans_lt hy
  · -- 3. Power sets stay inside
    intro y hy
    refine ⟨ZFSet.powerset y, ?_, fun z hz => ZFSet.mem_powerset.mpr hz⟩
    show y.powerset ∈ V_ κ.ord
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset]
    exact hlim.succ_lt (ZFSet.mem_vonNeumann.mp hy)
  · -- 4. Inaccessibility: every subset `y ⊆ V_ κ.ord` is equinumerous with `V_ κ.ord` or a member
    intro y hy
    have hsub : y ⊆ V_ κ.ord := hy
    by_cases hlt : y.card < κ
    · right
      show y ∈ V_ κ.ord
      rw [ZFSet.mem_vonNeumann]
      have hbd : ∀ w : Shrink.{u, u + 1} ↥y,
          Order.succ (ZFSet.rank ((equivShrink.{u} ↥y).symm w).1) < κ.ord := fun w =>
        hlim.succ_lt (ZFSet.mem_vonNeumann.mp (hsub ((equivShrink.{u} ↥y).symm w).2))
      have hsup : (⨆ w : Shrink.{u, u + 1} ↥y,
          Order.succ (ZFSet.rank ((equivShrink.{u} ↥y).symm w).1)) < κ.ord :=
        Ordinal.iSup_lt_of_lt_cof (by
          rw [hκ.isRegular.cof_ord]
          simpa [ZFSet.card] using hlt) hbd
      refine lt_of_le_of_lt ?_ hsup
      rw [ZFSet.rank_le_iff]
      intro w hw
      have hle : Order.succ (ZFSet.rank w) ≤
          ⨆ v : Shrink.{u, u + 1} ↥y,
            Order.succ (ZFSet.rank ((equivShrink.{u} ↥y).symm v).1) := by
        simpa using Ordinal.le_iSup
          (fun v : Shrink.{u, u + 1} ↥y => Order.succ (ZFSet.rank ((equivShrink.{u} ↥y).symm v).1))
          (equivShrink.{u} ↥y ⟨w, hw⟩)
      exact lt_of_lt_of_le (Order.lt_succ (ZFSet.rank w)) hle
    · left
      have hge : κ ≤ y.card := le_of_not_gt hlt
      have hle_v : y.card ≤ (V_ κ.ord).card := ZFSet.card_mono hsub
      have hcard_v : (V_ κ.ord).card = κ := by
        rw [ZFSet.card_vonNeumann, hκ.preBeth_ord]
      have heq_card : y.card = (V_ κ.ord).card :=
        le_antisymm hle_v (hcard_v.symm ▸ hge)
      obtain ⟨e0⟩ := Cardinal.eq.mp (by simpa [ZFSet.card] using heq_card)
      let e : ↥y ≃ ↥(V_ κ.ord) := (equivShrink.{u} ↥y).trans (e0.trans (equivShrink.{u} ↥(V_ κ.ord)).symm)
      classical
      refine ⟨fun z => if hz : z ∈ y then (e ⟨z, hz⟩).1 else ∅, ?_, ?_, ?_⟩
      · intro z hz; show (if hz' : z ∈ y then (e ⟨z, hz'⟩).1 else ∅) ∈ V_ κ.ord
        simp [hz, (e ⟨z, hz⟩).2]
      · intro z z' hz hz' hfz
        simp only [hz, hz', dite_true] at hfz
        exact congrArg Subtype.val (e.injective (Subtype.ext hfz))
      · intro w hw
        refine ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2, ?_⟩
        simp [(e.symm ⟨w, hw⟩).2]

/-- Construct a `ConLeche.SetTheory ZFSet.{u}` instance from a strictly increasing sequence
of strongly inaccessible cardinals. -/
@[instance_reducible]
noncomputable def zfSetTheoryOfInaccessibles
    (κ : ℕ → Cardinal.{u}) (hmono : StrictMono κ) (hinacc : ∀ n, (κ n).IsInaccessible) :
    ConLeche.SetTheory ZFSet.{u} where
  Mem x y := x ∈ y
  ext h := ZFSet.ext h
  upair a b := ({a, b} : ZFSet.{u})
  mem_upair := ZFSet.mem_pair
  sUnion x := ⋃₀ x
  mem_sUnion := ZFSet.mem_sUnion
  power x := ZFSet.powerset x
  mem_power := ZFSet.mem_powerset
  regularity x hne := by
    have hne' : x ≠ ∅ := by
      intro h; subst h; obtain ⟨y, hy⟩ := hne; exact ZFSet.notMem_empty y hy
    obtain ⟨y, hy, hdisj⟩ := ZFSet.regularity x hne'
    refine ⟨y, hy, ?_⟩
    rintro ⟨z, hzy, hzx⟩
    have hz : z ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨hzx, hzy⟩
    rw [hdisj] at hz
    exact ZFSet.notMem_empty z hz
  image f a := zfImage f a
  mem_image := mem_zfImage
  univChain n := V_ (κ n).ord
  univChain_mem n := ZFSet.vonNeumann_mem_of_lt (Cardinal.ord_strictMono (hmono (Nat.lt_succ_self n)))
  univChain_tg n := isTGUniverse_vonNeumann (hinacc n)

/-- **Consistency of safe `Lean4Lean` environments relative to `OmegaInaccessibles.{u}`.**
Matches the exact hypothesis of `lean4lean-model`, restricting `env` to `SafeVEnv`
(since `raw_VEnv_WF_inconsistent_via_axiom` and `raw_VEnv_WF_inconsistent_via_mutualDef`
show unrestricted `VEnv.WF` admits inconsistent axioms and cyclic mutual definitions). -/
theorem consistency_of_omegaInaccessibles
    (hω : OmegaInaccessibles.{u})
    {env : Lean4Lean.VEnv}
    (hsafe : ∀ [SetTheory ZFSet.{u}], VModel.SafeVEnv ZFSet.{u} env)
    (U : Nat) :
    ¬ ∃ e, env.HasType U [] e vFalse := by
  obtain ⟨κ, hmono, hinacc⟩ := hω
  let _inst : SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ hmono hinacc
  exact VModel.SafeVEnv.consistent (V := ZFSet.{u}) hsafe U

end Mettapedia.Languages.Lean.ConLecheModel
