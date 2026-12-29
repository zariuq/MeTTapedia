module

public import Mettapedia.Languages.MeTTa.Seal.Capability
public import Mettapedia.GSLT.Coordination.Quorums
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic

/-!
# Quorum Seals: Monotone Access Families, Realizer Independence, and Shamir Secret Sharing

This module unifies three layers of sealing semantics:

1. **Monotone quorum-family capability algebra** (`AccessFamily`), bridging finite
   quorum coordination (`Mettapedia.GSLT.Coordination.Quorums`) with process-local
   object-capability seals (`Mettapedia.Languages.MeTTa.Seal.Capability`).
   Threshold families satisfy sharp characterizations of availability, confidentiality
   against faulty coalitions, and no-equivocation under honest single-signing, while
   principal families recover single-holder capability theorems directly.
2. **Realizer-independent seal algebra** (`SealRealizer`): an abstract interface for
   key pairs, sealing, and opening, together with a lockstep bisimulation proving that
   pure seal programs yield identical observations across any two valid realizers,
   a facet-separation theorem ruling out forgery from reader capabilities alone,
   a process-local object/address realizer connected to `Seal.Capability`, and a
   symbolic asymmetric key-pair realizer with explicit Dolev-Yao non-invertibility.
3. **Exact Shamir `(q, n)` threshold secret sharing over `ZMod p`**: computable
   Lagrange interpolation at `0` reconstructing secrets from any coalition of size at
   least `q`, an exact combinatorial proof of information-theoretic perfect secrecy
   showing that every candidate secret has cardinality `p ^ (q - 1 - T.card)`
   consistent polynomials given any `T.card < q` observed shares, and a computable
   quorum-threshold Shamir instance of `SealRealizer`.
4. **Concrete positive and negative controls** verifying all three security properties
   simultaneously on `(n = 4, f = 1, u = 0, q = 3, p = 101)`, sharp failure boundaries
   at `q = 2`, `q = 4`, `u = 1`, and `q = 1`, single-holder reduction, and identical
   program traces across all three realizers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Seal.QuorumSeals

open Mettapedia.GSLT.Coordination
open Mettapedia.Languages.MeTTa.Seal
open Polynomial

/-! ## Section 1: Monotone Quorum-Family Capability Algebra -/

section AccessFamilies

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A monotone access structure (quorum family) over a finite participant set `V`:
a finite collection of authorized coalitions closed under supersets. -/
structure AccessFamily (V : Type*) [Fintype V] [DecidableEq V] where
  quorums : Finset (Finset V)
  monotone : ∀ ⦃J K : Finset V⦄, J ∈ quorums → J ⊆ K → K ∈ quorums

instance : Membership (Finset V) (AccessFamily V) where
  mem A J := J ∈ A.quorums

@[simp]
theorem mem_accessFamily_iff {A : AccessFamily V} {J : Finset V} :
    J ∈ A ↔ J ∈ A.quorums := Iff.rfl

/-- Availability of an access family against up to `f` faulty and `u` unreachable
participants, inherited directly from `Quorums.Available`. -/
def AccessFamily.Available (A : AccessFamily V) (f u : ℕ) : Prop :=
  Quorums.Available A.quorums f u

/-- `f`-overlap of a nonempty access family, inherited directly from
`Quorums.HasOverlap`. -/
def AccessFamily.HasOverlap (A : AccessFamily V) (nonempty : A.quorums.Nonempty) (f : ℕ) : Prop :=
  Quorums.HasOverlap A.quorums nonempty f

/-- Faulty-coalition confidentiality: no coalition of at most `f` participants is
authorized to open the seal alone. -/
def AccessFamily.Confidential (A : AccessFamily V) (f : ℕ) : Prop :=
  ∀ F : Finset V, F.card ≤ f → F ∉ A.quorums

/-- Monotonicity contrapositive: any subset of an unauthorized coalition remains
unauthorized. -/
theorem AccessFamily.not_mem_of_subset {A : AccessFamily V} {J K : Finset V}
    (hK : K ∉ A.quorums) (hJK : J ⊆ K) : J ∉ A.quorums :=
  fun hJ => hK (A.monotone hJ hJK)

/-- Single-holder (principal) access family: a coalition is authorized iff it
contains the designated holder `a`. -/
def principalFamily (a : V) : AccessFamily V where
  quorums := Finset.univ.filter fun S : Finset V => a ∈ S
  monotone := by
    intro J K hJ hJK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    exact hJK hJ

@[simp]
theorem mem_principalFamily_quorums {a : V} {S : Finset V} :
    S ∈ (principalFamily a).quorums ↔ a ∈ S := by
  simp [principalFamily]

@[simp]
theorem mem_principalFamily {a : V} {S : Finset V} :
    S ∈ principalFamily a ↔ a ∈ S :=
  mem_principalFamily_quorums

theorem principalFamily_nonempty (a : V) : (principalFamily a).quorums.Nonempty :=
  ⟨{a}, by simp [principalFamily]⟩

theorem principalFamily_confidential_zero (a : V) :
    (principalFamily a).Confidential 0 := by
  intro F hF hmem
  have hEmpty : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
  subst hEmpty
  have : a ∈ (∅ : Finset V) := (mem_principalFamily (a := a)).mp hmem
  exact Finset.notMem_empty a this

theorem principalFamily_not_confidential_one (a : V) :
    ¬ (principalFamily a).Confidential 1 := by
  intro hconf
  have hmem : ({a} : Finset V) ∈ (principalFamily a).quorums := by
    simp [principalFamily]
  exact hconf {a} (by simp) hmem

theorem principalFamily_available_zero (a : V) :
    (principalFamily a).Available 0 0 := by
  intro F U _ hF hU
  have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
  have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
  subst hF0 hU0
  exact ⟨{a}, by simp [principalFamily], by simp⟩

theorem principalFamily_not_available_one (a : V) :
    ¬ (principalFamily a).Available 1 0 := by
  intro havail
  obtain ⟨J, hJ, hdisj⟩ := havail {a} ∅ (by simp) (by simp) (by simp)
  have haJ : a ∈ J := (mem_principalFamily (a := a)).mp hJ
  have haNot : a ∉ ({a} : Finset V) ∪ ∅ := Finset.disjoint_left.mp hdisj haJ
  exact haNot (by simp)

theorem principalFamily_hasOverlap_zero (a : V) :
    (principalFamily a).HasOverlap (principalFamily_nonempty a) 0 := by
  rw [AccessFamily.HasOverlap, Quorums.hasOverlap_iff_honest_intersection]
  intro faulty hfaulty J hJ K hK
  have hEmpty : faulty = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfaulty)
  subst hEmpty
  exact ⟨a, (mem_principalFamily (a := a)).mp hJ, (mem_principalFamily (a := a)).mp hK,
    Finset.notMem_empty a⟩

/-- The `q`-of-`n` threshold access family, matching `Quorums.thresholdFamily`. -/
def thresholdAccess (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) : AccessFamily V where
  quorums := Quorums.thresholdFamily V q
  monotone := by
    intro J K hJ hJK
    rw [Quorums.mem_thresholdFamily] at hJ ⊢
    exact hJ.trans (Finset.card_le_card hJK)

@[simp]
theorem thresholdAccess_quorums (q : ℕ) :
    (thresholdAccess V q).quorums = Quorums.thresholdFamily V q := rfl

@[simp]
theorem mem_thresholdAccess {q : ℕ} {S : Finset V} :
    S ∈ thresholdAccess V q ↔ q ≤ S.card :=
  Quorums.mem_thresholdFamily

theorem thresholdAccess_nonempty {q : ℕ} (hq : q ≤ Fintype.card V) :
    (thresholdAccess V q).quorums.Nonempty :=
  Quorums.thresholdFamily_nonempty hq

theorem hasOverlap_thresholdAccess_iff {q : ℕ} (hq : q ≤ Fintype.card V) (f : ℕ) :
    (thresholdAccess V q).HasOverlap (thresholdAccess_nonempty hq) f ↔
      Fintype.card V + f < 2 * q :=
  Quorums.hasOverlap_thresholdFamily_iff hq f

/-! ### The Three Threshold Security Laws -/

/-- **Availability law:** with `f` faulty and `u` unreachable participants, an honest
reachable opening coalition exists iff `q + f + u ≤ n`. -/
theorem threshold_seal_available_iff {q : ℕ} (hq : 1 ≤ q) (f u : ℕ) :
    (thresholdAccess V q).Available f u ↔ q + f + u ≤ Fintype.card V :=
  Quorums.available_thresholdFamily_iff hq f u

/-- **Faulty-coalition confidentiality law:** no coalition of at most `f` faulty
participants can open a `q`-threshold seal alone iff `f < q`. -/
theorem threshold_seal_confidential_iff {q f : ℕ} (hf : f ≤ Fintype.card V) :
    (thresholdAccess V q).Confidential f ↔ f < q := by
  constructor
  · intro hconf
    obtain ⟨F, -, hFcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := f) hf
    have hnot : F ∉ Quorums.thresholdFamily V q := hconf F hFcard.le
    rw [Quorums.mem_thresholdFamily, hFcard] at hnot
    omega
  · intro hlt F hF hmem
    rw [thresholdAccess_quorums, Quorums.mem_thresholdFamily] at hmem
    omega

/-- A statement `x` has a quorum seal under `A` and signing relation `signs` when
every member of some authorized coalition `J ∈ A` signs `x`. -/
def QuorumSigned {Statement : Type*} (A : AccessFamily V)
    (signs : V → Statement → Prop) (x : Statement) : Prop :=
  ∃ J ∈ A.quorums, ∀ v ∈ J, signs v x

/-- Honest single-signing: every participant outside `faulty` signs at most one
statement. -/
def HonestSingleSign {Statement : Type*} (faulty : Finset V)
    (signs : V → Statement → Prop) : Prop :=
  ∀ v, v ∉ faulty → ∀ x y, signs v x → signs v y → x = y

/-- **No-equivocation / quorum-signed authenticity (general family):** whenever an
access family has `f`-overlap and at most `f` participants are faulty, no two
distinct statements can both receive valid quorum seals. -/
theorem quorum_seal_no_equivocation {Statement : Type*}
    {A : AccessFamily V} (hA : A.quorums.Nonempty) {f : ℕ}
    (hoverlap : A.HasOverlap hA f)
    {faulty : Finset V} (hfaulty : faulty.card ≤ f)
    {signs : V → Statement → Prop} (hhonest : HonestSingleSign faulty signs)
    {x y : Statement}
    (hx : QuorumSigned A signs x) (hy : QuorumSigned A signs y) :
    x = y := by
  obtain ⟨J, hJ, hJx⟩ := hx
  obtain ⟨K, hK, hKy⟩ := hy
  obtain ⟨v, hvJ, hvK, hvhonest⟩ :=
    (Quorums.hasOverlap_iff_honest_intersection hA f).mp hoverlap faulty hfaulty J hJ K hK
  exact hhonest v hvhonest x y (hJx v hvJ) (hKy v hvK)

/-- **Threshold no-equivocation:** for `thresholdAccess V q`, when `n + f < 2 * q`,
no two distinct statements can both receive valid quorum seals. -/
theorem threshold_seal_no_equivocation {Statement : Type*}
    {q f : ℕ} (hq : q ≤ Fintype.card V) (hbound : Fintype.card V + f < 2 * q)
    {faulty : Finset V} (hfaulty : faulty.card ≤ f)
    {signs : V → Statement → Prop} (hhonest : HonestSingleSign faulty signs)
    {x y : Statement}
    (hx : QuorumSigned (thresholdAccess V q) signs x)
    (hy : QuorumSigned (thresholdAccess V q) signs y) :
    x = y := by
  have hoverlap :
      (thresholdAccess V q).HasOverlap (thresholdAccess_nonempty hq) f :=
    (Quorums.hasOverlap_thresholdFamily_iff hq f).mpr hbound
  exact quorum_seal_no_equivocation (thresholdAccess_nonempty hq) hoverlap hfaulty hhonest hx hy

/-- **Sharpness of threshold no-equivocation:** whenever `2 * q ≤ n + f`, any two
distinct statements `x ≠ y` admit conflicting quorum seals under honest
single-signing with at most `f` faulty participants. -/
theorem threshold_seal_equivocation_of_not_overlap {Statement : Type*}
    {q f : ℕ} (hq : q ≤ Fintype.card V) (hfail : 2 * q ≤ Fintype.card V + f)
    {x y : Statement} :
    ∃ (faulty : Finset V) (signs : V → Statement → Prop),
      faulty.card ≤ f ∧ HonestSingleSign faulty signs ∧
      QuorumSigned (thresholdAccess V q) signs x ∧
      QuorumSigned (thresholdAccess V q) signs y := by
  have hnot : ¬ Quorums.HasOverlap (Quorums.thresholdFamily V q)
      (Quorums.thresholdFamily_nonempty hq) f := by
    rw [Quorums.hasOverlap_thresholdFamily_iff hq f]
    omega
  rw [Quorums.hasOverlap_iff_honest_intersection] at hnot
  push Not at hnot
  obtain ⟨faulty, hfaulty, J, hJ, K, hK, hinter⟩ := hnot
  refine ⟨faulty, fun v z => (v ∈ J ∧ z = x) ∨ (v ∈ K ∧ z = y), hfaulty, ?_, ?_, ?_⟩
  · intro v hvhonest a b ha hb
    rcases ha with ⟨hvJ, rfl⟩ | ⟨hvK, rfl⟩ <;> rcases hb with ⟨hvJ', rfl⟩ | ⟨hvK', rfl⟩
    · rfl
    · exact absurd (hinter v hvJ hvK') hvhonest
    · exact absurd (hinter v hvJ' hvK) hvhonest
    · rfl
  · exact ⟨J, hJ, fun v hv => Or.inl ⟨hv, rfl⟩⟩
  · exact ⟨K, hK, fun v hv => Or.inr ⟨hv, rfl⟩⟩

/-- **Combined three-property characterization:** for `1 ≤ q ≤ n` and `f ≤ n`, a
`(q, n)` threshold seal simultaneously satisfies `(f, u)`-availability,
`f`-confidentiality, and `f`-overlap (no-equivocation) iff
`f < q ∧ n + f < 2 * q ∧ q + f + u ≤ n`. -/
theorem threshold_seal_all_three_iff {q f u : ℕ}
    (hq_pos : 1 ≤ q) (hq_le : q ≤ Fintype.card V) (hf : f ≤ Fintype.card V) :
    ((thresholdAccess V q).Available f u ∧
      (thresholdAccess V q).Confidential f ∧
      (thresholdAccess V q).HasOverlap (thresholdAccess_nonempty hq_le) f) ↔
    (f < q ∧ Fintype.card V + f < 2 * q ∧ q + f + u ≤ Fintype.card V) := by
  rw [threshold_seal_available_iff hq_pos f u,
      threshold_seal_confidential_iff hf,
      hasOverlap_thresholdAccess_iff hq_le f]
  tauto

/-- Necessary resilience bound: achieving availability, confidentiality, and
no-equivocation simultaneously requires `3 * f + 2 * u + 1 ≤ n`. -/
theorem threshold_seal_resilience_bound {n q f u : ℕ}
    (h : f < q ∧ n + f < 2 * q ∧ q + f + u ≤ n) :
    3 * f + 2 * u + 1 ≤ n := by
  omega

/-! ### Bridge to `Mettapedia.Languages.MeTTa.Seal.Capability` -/

section CapabilityBridge

variable {D : Type}

/-- **Quorum-family secrecy in the capability calculus:** each participant `v : V`
holds a share nonce `shareNonce v` sealed under `shareBrand v`. If every unsealer
capability initially present in `c` belongs to an unauthorized set `F ∉ A`, then
across every reachable configuration `c'`, no participant outside `F` ever gains an
unsealing capability or exposes its share nonce, and every subset of exposed share
holders remains unauthorized in `A`. -/
theorem quorum_shares_protected_of_reach
    {policy : Policy D} {c c' : Config D} (run : Reach policy c c')
    (A : AccessFamily V) (shareBrand : V → Brand) (shareNonce : V → Nonce)
    (F : Finset V) (hunauth : F ∉ A)
    (hbrand : ∀ v ∉ F, shareBrand v < c.nextBrand)
    (hnonce : ∀ v ∉ F, shareNonce v < c.nextNonce)
    (hnoUnsealer : ∀ v ∉ F, ¬ c.anyCap (shareBrand v) Rights.unsealRight)
    (hsealed : ∀ v ∉ F, c.sealedUnder (shareBrand v) (shareNonce v)) :
    (∀ v ∉ F, ¬ c'.anyCap (shareBrand v) Rights.unsealRight ∧
      c'.sealedUnder (shareBrand v) (shareNonce v)) ∧
    (∀ E : Finset V, (∀ v ∈ E, ¬ c'.sealedUnder (shareBrand v) (shareNonce v)) →
      E ∉ A) := by
  have hprot : ∀ v ∉ F,
      ¬ c'.anyCap (shareBrand v) Rights.unsealRight ∧
      c'.sealedUnder (shareBrand v) (shareNonce v) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · intro hnow
      exact hnoUnsealer v hv
        (anyCap_of_reach RightSel.unsealing run (hbrand v hv) hnow)
    · exact unexposed_of_reach run (hbrand v hv) (hnonce v hv)
        (hnoUnsealer v hv) (hsealed v hv)
  refine ⟨hprot, ?_⟩
  intro E hE
  have hsub : E ⊆ F := by
    intro v hvE
    by_contra hvF
    exact hE v hvE (hprot v hvF).2
  exact A.not_mem_of_subset hunauth hsub

/-- **Threshold specialization of capability secrecy:** if at most `f < q` share
unsealers are initially exposed, no coalition of exposed shares in any reachable
configuration can reach threshold `q`. -/
theorem threshold_shares_protected_of_reach
    {policy : Policy D} {c c' : Config D} (run : Reach policy c c')
    {q f : ℕ} (hf : f ≤ Fintype.card V) (hlt : f < q)
    (shareBrand : V → Brand) (shareNonce : V → Nonce)
    (F : Finset V) (hFcard : F.card ≤ f)
    (hbrand : ∀ v ∉ F, shareBrand v < c.nextBrand)
    (hnonce : ∀ v ∉ F, shareNonce v < c.nextNonce)
    (hnoUnsealer : ∀ v ∉ F, ¬ c.anyCap (shareBrand v) Rights.unsealRight)
    (hsealed : ∀ v ∉ F, c.sealedUnder (shareBrand v) (shareNonce v)) :
    ∀ E : Finset V, (∀ v ∈ E, ¬ c'.sealedUnder (shareBrand v) (shareNonce v)) →
      E.card < q := by
  have hconf : (thresholdAccess V q).Confidential f :=
    (threshold_seal_confidential_iff (V := V) hf).mpr hlt
  have hunauth : F ∉ thresholdAccess V q := hconf F hFcard
  have hmain := quorum_shares_protected_of_reach run (thresholdAccess V q)
    shareBrand shareNonce F hunauth hbrand hnonce hnoUnsealer hsealed
  intro E hE
  have hnot := hmain.2 E hE
  rw [mem_thresholdAccess] at hnot
  omega

/-- **Single-holder reduction (secrecy):** for `principalFamily a`, the quorum
unauthorized-exposure condition reduces identically to the single-holder hypothesis
`¬ c.anyCap (shareBrand a) Rights.unsealRight`, recovering `Seal.unexposed_of_reach`. -/
theorem principalFamily_unexposed_iff_single
    (a : V) (c : Config D) (shareBrand : V → Brand) :
    (∃ F : Finset V, F ∉ principalFamily a ∧
      ∀ v ∉ F, ¬ c.anyCap (shareBrand v) Rights.unsealRight) ↔
    ¬ c.anyCap (shareBrand a) Rights.unsealRight := by
  constructor
  · rintro ⟨F, hF, hno⟩
    have haF : a ∉ F := by simpa using hF
    exact hno a haF
  · intro hno
    refine ⟨Finset.univ.erase a, ?_, ?_⟩
    · simp
    · intro v hv
      have hva : v = a := by
        by_contra hne
        exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
      subst hva
      exact hno

/-- Recovering `Seal.unexposed_of_reach` directly as the `principalFamily a`
instance of `quorum_shares_protected_of_reach`. -/
theorem principalFamily_unexposed_of_reach
    {policy : Policy D} {c c' : Config D} (run : Reach policy c c')
    (a : V) (shareBrand : V → Brand) (shareNonce : V → Nonce)
    (hbrand : shareBrand a < c.nextBrand)
    (hnonce : shareNonce a < c.nextNonce)
    (hnoUnsealer : ¬ c.anyCap (shareBrand a) Rights.unsealRight)
    (hsealed : c.sealedUnder (shareBrand a) (shareNonce a)) :
    c'.sealedUnder (shareBrand a) (shareNonce a) := by
  let F : Finset V := Finset.univ.erase a
  have hF_not : F ∉ principalFamily a := by simp [F]
  have honly : ∀ v, v ∉ F → v = a := by
    intro v hv
    by_contra hne
    exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
  have hres := quorum_shares_protected_of_reach run (principalFamily a) shareBrand shareNonce
    F hF_not
    (fun v hv => honly v hv ▸ hbrand)
    (fun v hv => honly v hv ▸ hnonce)
    (fun v hv => honly v hv ▸ hnoUnsealer)
    (fun v hv => honly v hv ▸ hsealed)
  exact (hres.1 a (by simp [F])).2

/-- A value `x` is quorum-boxed in configuration `c` under `A` and per-participant
signing brands `signBrand` when some quorum `J ∈ A` has each member's brand
boxing `x` somewhere in `c`. -/
def QuorumBoxed (A : AccessFamily V) (signBrand : V → Brand)
    (c : Config D) (x : Val D) : Prop :=
  ∃ J ∈ A.quorums, ∀ v ∈ J, ∃ p, Val.box (signBrand v) x ∈ c.holds p

/-- **Quorum-family authenticity in the capability calculus:** lifting Morris's
induction rule (`Seal.authentic_of_reach`) to an access family with `f`-overlap.
If every honest participant `v ∉ faulty` (with `faulty.card ≤ f`) enforces
`TrustedSealing` and starts `Authentic` for `P`, then every quorum-boxed value in
any reachable configuration satisfies `P`. -/
theorem quorum_authentic_of_reach
    {policy : Policy D} {c c' : Config D} (run : Reach policy c c')
    {A : AccessFamily V} (hA : A.quorums.Nonempty) {f : ℕ}
    (hoverlap : A.HasOverlap hA f)
    (faulty : Finset V) (hfaulty : faulty.card ≤ f)
    (trusted : V → Nat → Prop) (signBrand : V → Brand) (P : Val D → Prop)
    (hrules : ∀ v ∉ faulty, TrustedSealing policy (trusted v) (signBrand v) P)
    (hstart : ∀ v ∉ faulty, Authentic (trusted v) (signBrand v) P c)
    {x : Val D} (hqbox : QuorumBoxed A signBrand c' x) :
    P x := by
  obtain ⟨J, hJ, hJbox⟩ := hqbox
  obtain ⟨v, hvJ, -, hvhonest⟩ :=
    (Quorums.hasOverlap_iff_honest_intersection hA f).mp hoverlap faulty hfaulty J hJ J hJ
  obtain ⟨p, hp⟩ := hJbox v hvJ
  have hauth' : Authentic (trusted v) (signBrand v) P c' :=
    authentic_of_reach (hrules v hvhonest) run (hstart v hvhonest)
  exact hauth'.box hp

/-- **Single-holder reduction (authenticity):** specializing `quorum_authentic_of_reach`
to `principalFamily a` with `f = 0` directly recovers `Seal.authentic_of_reach`. -/
theorem principalFamily_authentic_of_reach
    {policy : Policy D} {c c' : Config D} (run : Reach policy c c')
    (a : V) (trusted : Nat → Prop) (b : Brand) (P : Val D → Prop)
    (hrules : TrustedSealing policy trusted b P)
    (hstart : Authentic trusted b P c)
    {p : Nat} {x : Val D} (hbox : Val.box b x ∈ c'.holds p) :
    P x := by
  refine quorum_authentic_of_reach run (principalFamily_nonempty a)
    (principalFamily_hasOverlap_zero a) ∅ (by simp) (fun _ => trusted) (fun _ => b) P
    (fun _ _ => hrules) (fun _ _ => hstart) ?_
  refine ⟨{a}, by simp [principalFamily], ?_⟩
  intro v hv
  simp only [Finset.mem_singleton] at hv
  exact ⟨p, hbox⟩

end CapabilityBridge

end AccessFamilies

/-! ## Section 2: Abstract `SealRealizer` Interface and Observational Equivalence -/

section Realizers

/-- Abstract seal realizer over keys `Key` and messages `Msg`: exposes only
key-pair creation, sealing (`box`), and opening (`openBox`), subject to
correctness for matching keys and rejection for distinct keys. -/
structure SealRealizer (Key Msg : Type) where
  Pen : Type
  Reader : Type
  Box : Type
  mkPair : Key → Pen × Reader
  box : Pen → Msg → Box
  openBox : Reader → Box → Option Msg
  open_box_self : ∀ k m, openBox (mkPair k).2 (box (mkPair k).1 m) = some m
  open_box_ne : ∀ {k₁ k₂} m, k₁ ≠ k₂ → openBox (mkPair k₂).2 (box (mkPair k₁).1 m) = none

/-- Pure seal-algebra operations interacting exclusively through the `SealRealizer`
interface. -/
inductive SealOp (Key Msg : Type) where
  | mkPair (k : Key)
  | literal (m : Msg)
  | box (penIdx msgIdx : Nat)
  | openBox (readerIdx boxIdx : Nat)
  deriving DecidableEq, Repr

/-- Execution state of a pure seal program under realizer `R`. -/
structure SealState {Key Msg : Type} (R : SealRealizer Key Msg) where
  pens : List R.Pen
  readers : List R.Reader
  boxes : List R.Box
  msgs : List Msg
  obs : List (Option Msg)

def SealState.empty {Key Msg : Type} (R : SealRealizer Key Msg) : SealState R where
  pens := []
  readers := []
  boxes := []
  msgs := []
  obs := []

/-- Execute one `SealOp` step under realizer `R`. -/
def stepSealOp {Key Msg : Type} (R : SealRealizer Key Msg)
    (s : SealState R) : SealOp Key Msg → SealState R
  | .mkPair k =>
      let pair := R.mkPair k
      { s with pens := s.pens ++ [pair.1], readers := s.readers ++ [pair.2] }
  | .literal m =>
      { s with msgs := s.msgs ++ [m] }
  | .box penIdx msgIdx =>
      match s.pens[penIdx]?, s.msgs[msgIdx]? with
      | some pen, some m => { s with boxes := s.boxes ++ [R.box pen m] }
      | _, _ => s
  | .openBox readerIdx boxIdx =>
      match s.readers[readerIdx]?, s.boxes[boxIdx]? with
      | some reader, some b =>
          let res := R.openBox reader b
          match res with
          | some m => { s with msgs := s.msgs ++ [m], obs := s.obs ++ [some m] }
          | none => { s with obs := s.obs ++ [none] }
      | _, _ =>
          { s with obs := s.obs ++ [none] }

/-- Execute a list of pure seal operations from a starting state. -/
def runSealProgFrom {Key Msg : Type} (R : SealRealizer Key Msg)
    (s : SealState R) (prog : List (SealOp Key Msg)) : SealState R :=
  prog.foldl (stepSealOp R) s

/-- Execute a list of pure seal operations from the empty state. -/
def runSealProg {Key Msg : Type} (R : SealRealizer Key Msg)
    (prog : List (SealOp Key Msg)) : SealState R :=
  runSealProgFrom R (SealState.empty R) prog

/-- Lockstep bisimulation relating execution states of two arbitrary `SealRealizer`s
via matching symbolic provenance of every pen, reader, and box. -/
structure SealBisim {Key Msg : Type} (R₁ R₂ : SealRealizer Key Msg)
    (s₁ : SealState R₁) (s₂ : SealState R₂) : Prop where
  pens_rel : List.Forall₂ (fun p₁ p₂ => ∃ k, p₁ = (R₁.mkPair k).1 ∧ p₂ = (R₂.mkPair k).1)
    s₁.pens s₂.pens
  readers_rel : List.Forall₂ (fun r₁ r₂ => ∃ k, r₁ = (R₁.mkPair k).2 ∧ r₂ = (R₂.mkPair k).2)
    s₁.readers s₂.readers
  boxes_rel : List.Forall₂
    (fun b₁ b₂ => ∃ k m, b₁ = R₁.box (R₁.mkPair k).1 m ∧ b₂ = R₂.box (R₂.mkPair k).1 m)
    s₁.boxes s₂.boxes
  msgs_eq : s₁.msgs = s₂.msgs
  obs_eq : s₁.obs = s₂.obs

private theorem forall₂_getElem? {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys) (i : Nat) :
    (xs[i]? = none ∧ ys[i]? = none) ∨
    (∃ a b, xs[i]? = some a ∧ ys[i]? = some b ∧ P a b) := by
  induction h generalizing i with
  | nil => left; simp
  | cons hab hrest ih =>
      cases i with
      | zero => exact Or.inr ⟨_, _, rfl, rfl, hab⟩
      | succ n => exact ih n

private theorem forall₂_append_singleton {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {a : α} {b : β}
    (h : List.Forall₂ P xs ys) (hab : P a b) :
    List.Forall₂ P (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons hhead _ ih => exact List.Forall₂.cons hhead ih

theorem SealBisim.empty {Key Msg : Type} (R₁ R₂ : SealRealizer Key Msg) :
    SealBisim R₁ R₂ (SealState.empty R₁) (SealState.empty R₂) where
  pens_rel := List.Forall₂.nil
  readers_rel := List.Forall₂.nil
  boxes_rel := List.Forall₂.nil
  msgs_eq := rfl
  obs_eq := rfl

theorem SealBisim.step {Key Msg : Type} [DecidableEq Key]
    (R₁ R₂ : SealRealizer Key Msg)
    {s₁ : SealState R₁} {s₂ : SealState R₂}
    (h : SealBisim R₁ R₂ s₁ s₂) (op : SealOp Key Msg) :
    SealBisim R₁ R₂ (stepSealOp R₁ s₁ op) (stepSealOp R₂ s₂ op) := by
  cases op with
  | mkPair k =>
      refine ⟨?_, ?_, h.boxes_rel, h.msgs_eq, h.obs_eq⟩
      · exact forall₂_append_singleton h.pens_rel ⟨k, rfl, rfl⟩
      · exact forall₂_append_singleton h.readers_rel ⟨k, rfl, rfl⟩
  | literal m =>
      exact ⟨h.pens_rel, h.readers_rel, h.boxes_rel, by simp [stepSealOp, h.msgs_eq], h.obs_eq⟩
  | box penIdx msgIdx =>
      simp only [stepSealOp]
      rcases forall₂_getElem? h.pens_rel penIdx with ⟨hp1, hp2⟩ | ⟨p₁, p₂, hp1, hp2, k, rfl, rfl⟩
      · simp [hp1, hp2]; exact h
      · have hmsgEq : s₂.msgs[msgIdx]? = s₁.msgs[msgIdx]? := by rw [h.msgs_eq]
        rw [hp1, hp2, hmsgEq]
        cases hmsg : s₁.msgs[msgIdx]? with
        | none => dsimp only; exact h
        | some m =>
            dsimp only
            refine ⟨h.pens_rel, h.readers_rel, ?_, h.msgs_eq, h.obs_eq⟩
            exact forall₂_append_singleton h.boxes_rel ⟨k, m, rfl, rfl⟩
  | openBox readerIdx boxIdx =>
      simp only [stepSealOp]
      rcases forall₂_getElem? h.readers_rel readerIdx with
        ⟨hr1, hr2⟩ | ⟨r₁, r₂, hr1, hr2, kr, rfl, rfl⟩
      · simp [hr1, hr2]
        exact ⟨h.pens_rel, h.readers_rel, h.boxes_rel, h.msgs_eq, by simp [h.obs_eq]⟩
      · rcases forall₂_getElem? h.boxes_rel boxIdx with
          ⟨hb1, hb2⟩ | ⟨b₁, b₂, hb1, hb2, kb, m, rfl, rfl⟩
        · simp [hr1, hr2, hb1, hb2]
          exact ⟨h.pens_rel, h.readers_rel, h.boxes_rel, h.msgs_eq, by simp [h.obs_eq]⟩
        · rw [hr1, hr2, hb1, hb2]
          by_cases heq : kb = kr
          · subst heq
            simp only [R₁.open_box_self, R₂.open_box_self]
            exact ⟨h.pens_rel, h.readers_rel, h.boxes_rel,
              by simp [h.msgs_eq], by simp [h.obs_eq]⟩
          · simp only [R₁.open_box_ne m heq, R₂.open_box_ne m heq]
            exact ⟨h.pens_rel, h.readers_rel, h.boxes_rel,
              h.msgs_eq, by simp [h.obs_eq]⟩

theorem SealBisim.run {Key Msg : Type} [DecidableEq Key]
    (R₁ R₂ : SealRealizer Key Msg)
    {s₁ : SealState R₁} {s₂ : SealState R₂}
    (h : SealBisim R₁ R₂ s₁ s₂) (prog : List (SealOp Key Msg)) :
    SealBisim R₁ R₂ (runSealProgFrom R₁ s₁ prog) (runSealProgFrom R₂ s₂ prog) := by
  induction prog generalizing s₁ s₂ with
  | nil => exact h
  | cons op rest ih => exact ih (h.step R₁ R₂ op)

/-- **Realizer-independence theorem:** any pure seal-algebra program produces the
exact same observable `Option Msg` trace and recovered message list under any two
valid `SealRealizer`s. -/
theorem seal_program_invariant_across_realizers {Key Msg : Type} [DecidableEq Key]
    (R₁ R₂ : SealRealizer Key Msg) (prog : List (SealOp Key Msg)) :
    (runSealProg R₁ prog).obs = (runSealProg R₂ prog).obs ∧
    (runSealProg R₁ prog).msgs = (runSealProg R₂ prog).msgs := by
  have hbisim := (SealBisim.empty R₁ R₂).run R₁ R₂ prog
  exact ⟨hbisim.obs_eq, hbisim.msgs_eq⟩

/-! ### Facet Separation: No Box Forgery From Reader Capabilities Alone -/

/-- State invariant asserting that a party holds no pen for key `k` and no box
opening under `k`'s reader, while placing no restriction on which readers (including
`(R.mkPair k).2`) it holds. -/
structure NoPenForKey {Key Msg : Type} (R : SealRealizer Key Msg)
    (k : Key) (s : SealState R) : Prop where
  pens_other : ∀ p ∈ s.pens, ∃ k', k' ≠ k ∧ p = (R.mkPair k').1
  boxes_closed : ∀ b ∈ s.boxes, R.openBox (R.mkPair k).2 b = none

/-- An operation avoids minting key `k`'s pen. -/
def OpAvoidsKey {Key Msg : Type} (k : Key) : SealOp Key Msg → Prop
  | .mkPair k' => k' ≠ k
  | .literal _ => True
  | .box _ _ => True
  | .openBox _ _ => True

theorem NoPenForKey.step {Key Msg : Type} (R : SealRealizer Key Msg) {k : Key}
    {s : SealState R} (h : NoPenForKey R k s) {op : SealOp Key Msg}
    (havoid : OpAvoidsKey k op) :
    NoPenForKey R k (stepSealOp R s op) := by
  cases op with
  | mkPair k' =>
      refine ⟨?_, h.boxes_closed⟩
      intro p hp
      simp only [stepSealOp, List.mem_append, List.mem_singleton] at hp
      rcases hp with hpOld | rfl
      · exact h.pens_other p hpOld
      · exact ⟨k', havoid, rfl⟩
  | literal m =>
      exact ⟨h.pens_other, h.boxes_closed⟩
  | box penIdx msgIdx =>
      simp only [stepSealOp]
      cases hpen : s.pens[penIdx]? with
      | none => exact h
      | some p =>
          cases hmsg : s.msgs[msgIdx]? with
          | none => exact h
          | some m =>
              refine ⟨h.pens_other, ?_⟩
              intro b hb
              simp only [List.mem_append, List.mem_singleton] at hb
              rcases hb with hbOld | rfl
              · exact h.boxes_closed b hbOld
              · obtain ⟨k', hne, rfl⟩ := h.pens_other p (List.mem_of_getElem? hpen)
                exact R.open_box_ne m hne
  | openBox readerIdx boxIdx =>
      simp only [stepSealOp]
      cases s.readers[readerIdx]? with
      | none => exact ⟨h.pens_other, h.boxes_closed⟩
      | some r =>
          cases s.boxes[boxIdx]? with
          | none => exact ⟨h.pens_other, h.boxes_closed⟩
          | some b =>
              dsimp only
              cases R.openBox r b with
              | none => exact ⟨h.pens_other, h.boxes_closed⟩
              | some m => exact ⟨h.pens_other, h.boxes_closed⟩

/-- **Facet separation:** a party holding arbitrarily many readers (including
`(R.mkPair k).2`) and pens for other keys `k' ≠ k` cannot forge any box that opens
under `(R.mkPair k).2` through any sequence of seal operations avoiding `mkPair k`. -/
theorem facet_separation_no_forge {Key Msg : Type} (R : SealRealizer Key Msg)
    {k : Key} {s : SealState R} (h : NoPenForKey R k s)
    (prog : List (SealOp Key Msg)) (havoid : ∀ op ∈ prog, OpAvoidsKey k op) :
    ∀ b ∈ (runSealProgFrom R s prog).boxes, R.openBox (R.mkPair k).2 b = none := by
  induction prog generalizing s with
  | nil => exact h.boxes_closed
  | cons op rest ih =>
      exact ih
        (h.step R (havoid op (List.mem_cons_self ..)))
        (fun op' hop' => havoid op' (List.mem_cons_of_mem op hop'))

/-! ### Realizer A: Process-Local Object/Address Seal -/

/-- Sealing facet of a process-local address seal. -/
structure LocalPen (Key : Type) where
  id : Key
  deriving DecidableEq, Repr

/-- Reading facet of a process-local address seal, kept nominally distinct from `LocalPen`. -/
structure LocalReader (Key : Type) where
  id : Key
  deriving DecidableEq, Repr

/-- Box created by a process-local address seal. -/
structure LocalBox (Key Msg : Type) where
  id : Key
  payload : Msg
  deriving DecidableEq, Repr

/-- **Realizer A:** process-local object/address seal with separate pen and reader facets. -/
def localAddressRealizer (Key Msg : Type) [DecidableEq Key] : SealRealizer Key Msg where
  Pen := LocalPen Key
  Reader := LocalReader Key
  Box := LocalBox Key Msg
  mkPair k := (⟨k⟩, ⟨k⟩)
  box p m := ⟨p.id, m⟩
  openBox r b := if r.id = b.id then some b.payload else none
  open_box_self k m := by simp
  open_box_ne {k₁ k₂} m hne := by simp [hne.symm]

/-- Embedding Realizer A (with `Key = Brand`) into `Seal.Val` from `Capability.lean`. -/
def LocalPen.toVal {Msg : Type} (p : LocalPen Brand) : Val Msg :=
  .cap p.id Rights.sealOnly

def LocalReader.toVal {Msg : Type} (r : LocalReader Brand) : Val Msg :=
  .cap r.id Rights.unsealOnly

def LocalBox.toVal {Msg : Type} (b : LocalBox Brand Msg) : Val Msg :=
  .box b.id (.data b.payload)

/-- Exact operational agreement between Realizer A's `box` and `Capability.Action.sealBox`. -/
theorem localAddressRealizer_box_eq_capability {Msg : Type}
    (c : Config Msg) (principal i j : Nat) (p : LocalPen Brand) (m : Msg)
    (hp : c.held principal i = some p.toVal)
    (hm : c.held principal j = some (.data m)) :
    (Action.sealBox i j).output c principal =
      some (principal, ((localAddressRealizer Brand Msg).box p m).toVal) := by
  simp [Action.output, hp, hm, LocalPen.toVal, LocalBox.toVal,
    Rights.sealOnly, localAddressRealizer]

/-- Exact operational agreement between Realizer A's `openBox` and `Capability.Action.unsealBox`. -/
theorem localAddressRealizer_openBox_eq_capability {Msg : Type}
    (c : Config Msg) (principal i j : Nat) (r : LocalReader Brand) (b : LocalBox Brand Msg)
    (hr : c.held principal i = some r.toVal)
    (hb : c.held principal j = some b.toVal) :
    (Action.unsealBox i j).output c principal =
      ((localAddressRealizer Brand Msg).openBox r b).map fun m => (principal, .data m) := by
  simp only [Action.output, hr, hb, LocalReader.toVal, LocalBox.toVal,
    Rights.unsealOnly, true_and, localAddressRealizer]
  by_cases h : r.id = b.id <;> simp [h]

/-! ### Realizer B: Symbolic Asymmetric Key-Pair Seal (Dolev-Yao One-Way Model) -/

/-- Private signing/sealing key facet. -/
structure SymPen (Key : Type) where
  sk : Key
  deriving DecidableEq, Repr

/-- Public verification/reading key facet. -/
structure SymReader (PubKey : Type) where
  pk : PubKey
  deriving DecidableEq, Repr

/-- Authenticated box created under a private key. -/
structure SymBox (Key Msg : Type) where
  signer : Key
  payload : Msg
  deriving DecidableEq, Repr

/-- **Realizer B:** symbolic asymmetric key-pair realizer parameterized by an
explicitly injective public-key derivation map `pub : Key → PubKey`. -/
def symAsymRealizer {Key PubKey Msg : Type} [DecidableEq PubKey]
    (pub : Key → PubKey) (hpub : Function.Injective pub) : SealRealizer Key Msg where
  Pen := SymPen Key
  Reader := SymReader PubKey
  Box := SymBox Key Msg
  mkPair sk := (⟨sk⟩, ⟨pub sk⟩)
  box p m := ⟨p.sk, m⟩
  openBox r b := if pub b.signer = r.pk then some b.payload else none
  open_box_self sk m := by simp
  open_box_ne {sk₁ sk₂} m hne := by
    have hpne : pub sk₁ ≠ pub sk₂ := fun heq => hne (hpub heq)
    simp [hpne]

/-- Symbolic Dolev-Yao term algebra for asymmetric key pairs with no private-key
extraction destructor from public keys. -/
inductive DYTerm (Key PubKey Msg : Type) where
  | priv (sk : Key)
  | pub (pk : PubKey)
  | msg (m : Msg)
  | signed (sk : Key) (m : Msg)
  | pair (t₁ t₂ : DYTerm Key PubKey Msg)
  deriving DecidableEq, Repr

/-- Symbolic adversary closure without an inverse to `pub`: an attacker may derive
public keys from held private keys, sign messages only with held private keys,
verify boxes with matching public keys, and form/project pairs. -/
inductive DYDerives {Key PubKey Msg : Type} (pub : Key → PubKey)
    (init : Set (DYTerm Key PubKey Msg)) : DYTerm Key PubKey Msg → Prop
  | init {t} : t ∈ init → DYDerives pub init t
  | mkPub {sk} : DYDerives pub init (.priv sk) → DYDerives pub init (.pub (pub sk))
  | mkSign {sk m} : DYDerives pub init (.priv sk) → DYDerives pub init (.msg m) →
      DYDerives pub init (.signed sk m)
  | verify {sk m} : DYDerives pub init (.pub (pub sk)) → DYDerives pub init (.signed sk m) →
      DYDerives pub init (.msg m)
  | mkPair {t₁ t₂} : DYDerives pub init t₁ → DYDerives pub init t₂ →
      DYDerives pub init (.pair t₁ t₂)
  | fst {t₁ t₂} : DYDerives pub init (.pair t₁ t₂) → DYDerives pub init t₁
  | snd {t₁ t₂} : DYDerives pub init (.pair t₁ t₂) → DYDerives pub init t₂

/-- `t` contains neither the private key `sk` nor any signature under `sk`. -/
def DYTerm.freeOfPrivAndSig {Key PubKey Msg : Type} (sk : Key) :
    DYTerm Key PubKey Msg → Prop
  | .priv k => k ≠ sk
  | .pub _ => True
  | .msg _ => True
  | .signed k _ => k ≠ sk
  | .pair t₁ t₂ => t₁.freeOfPrivAndSig sk ∧ t₂.freeOfPrivAndSig sk

theorem dyDerives_preserves_freeOfPrivAndSig {Key PubKey Msg : Type}
    (pub : Key → PubKey) {init : Set (DYTerm Key PubKey Msg)} {sk : Key}
    (hinit : ∀ t ∈ init, t.freeOfPrivAndSig sk) {t : DYTerm Key PubKey Msg}
    (hd : DYDerives pub init t) :
    t.freeOfPrivAndSig sk := by
  induction hd with
  | init ht => exact hinit _ ht
  | mkPub _ _ => trivial
  | mkSign _ _ ihPriv _ => exact ihPriv
  | verify _ _ _ _ => trivial
  | mkPair _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2

/-- **Symbolic Dolev-Yao non-invertibility:** holding `.pub (pub sk)` (the reader
facet), arbitrary messages, and private keys for other `sk' ≠ sk` never allows
deriving `.priv sk` or forging `.signed sk m`. -/
theorem symKey_no_forge_without_privKey {Key PubKey Msg : Type}
    (pub : Key → PubKey) {init : Set (DYTerm Key PubKey Msg)} {sk : Key}
    (hinit : ∀ t ∈ init, t.freeOfPrivAndSig sk) :
    ¬ DYDerives pub init (.priv sk) ∧
    ∀ m : Msg, ¬ DYDerives pub init (.signed sk m) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact (dyDerives_preserves_freeOfPrivAndSig pub hinit h) rfl
  · intro m h
    exact (dyDerives_preserves_freeOfPrivAndSig pub hinit h) rfl

/-- Adversary closure augmented with a breaking oracle `inv` inverting `pub`. -/
inductive DYDerivesWithOracle {Key PubKey Msg : Type} (pub : Key → PubKey)
    (inv : PubKey → Key) (init : Set (DYTerm Key PubKey Msg)) :
    DYTerm Key PubKey Msg → Prop
  | init {t} : t ∈ init → DYDerivesWithOracle pub inv init t
  | invert {pk} : DYDerivesWithOracle pub inv init (.pub pk) →
      DYDerivesWithOracle pub inv init (.priv (inv pk))
  | mkSign {sk m} : DYDerivesWithOracle pub inv init (.priv sk) →
      DYDerivesWithOracle pub inv init (.msg m) →
      DYDerivesWithOracle pub inv init (.signed sk m)

/-- **Explicit one-wayness sharpness:** breaking the one-way assumption with an
oracle `inv (pub sk) = sk` lets a holder of only `.pub (pub sk)` and `.msg m`
recover `.priv sk` and forge `.signed sk m`. -/
theorem symKey_inverter_breaks_separation {Key PubKey Msg : Type}
    (pub : Key → PubKey) (inv : PubKey → Key) {sk : Key} (hinv : inv (pub sk) = sk)
    (m : Msg) :
    let init : Set (DYTerm Key PubKey Msg) := {.pub (pub sk), .msg m}
    DYDerivesWithOracle pub inv init (.priv sk) ∧
    DYDerivesWithOracle pub inv init (.signed sk m) := by
  intro init
  have hpub : DYDerivesWithOracle pub inv init (.pub (pub sk)) :=
    DYDerivesWithOracle.init (by simp [init])
  have hmsg : DYDerivesWithOracle pub inv init (.msg m) :=
    DYDerivesWithOracle.init (by simp [init])
  have hpriv : DYDerivesWithOracle pub inv init (.priv sk) := by
    rw [← hinv]
    exact DYDerivesWithOracle.invert hpub
  exact ⟨hpriv, DYDerivesWithOracle.mkSign hpriv hmsg⟩

end Realizers

/-! ## Section 3: Exact Shamir `(q, n)` Threshold Secret Sharing over `ZMod p` -/

section Shamir

variable {p n q : ℕ} [Fact p.Prime]

/-- Polynomial over `ZMod p` constructed from a vector of `q` coefficients
`c : Fin q → ZMod p`, representing `∑ j : Fin q, c j * X ^ j`. -/
noncomputable def coeffPoly {p q : ℕ} (c : Fin q → ZMod p) : Polynomial (ZMod p) :=
  ∑ j : Fin q, Polynomial.monomial (j : ℕ) (c j)

/-- Computable evaluation of a coefficient vector `c : Fin q → ZMod p` at `x`. -/
def evalCoeffs {p q : ℕ} (c : Fin q → ZMod p) (x : ZMod p) : ZMod p :=
  ∑ j : Fin q, c j * x ^ (j : ℕ)

theorem eval_coeffPoly {p q : ℕ} (c : Fin q → ZMod p) (x : ZMod p) :
    (coeffPoly c).eval x = evalCoeffs c x := by
  simp [coeffPoly, evalCoeffs, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem coeffPoly_mem_degreeLT {p q : ℕ} (c : Fin q → ZMod p) :
    coeffPoly c ∈ Polynomial.degreeLT (ZMod p) q :=
  Submodule.sum_mem _ fun j _ => Polynomial.monomial_coe_mem_degreeLT j (c j)

theorem degree_coeffPoly_lt {p q : ℕ} (c : Fin q → ZMod p) :
    (coeffPoly c).degree < q :=
  Polynomial.mem_degreeLT.mp (coeffPoly_mem_degreeLT c)

theorem evalCoeffs_zero {p q : ℕ} (hq : 1 ≤ q) (c : Fin q → ZMod p) :
    evalCoeffs c 0 = c ⟨0, hq⟩ := by
  unfold evalCoeffs
  rw [Finset.sum_eq_single ⟨0, hq⟩]
  · simp
  · intro j _ hne
    have hj : (j : ℕ) ≠ 0 := by
      intro h0
      exact hne (Fin.ext h0)
    simp [zero_pow hj]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- Polynomial share map: participant `i` receives `f.eval (evalPt i)`. -/
def shares (evalPt : Fin n → ZMod p) (f : Polynomial (ZMod p)) (i : Fin n) : ZMod p :=
  f.eval (evalPt i)

/-- Computable share map from a coefficient vector `c : Fin q → ZMod p`. -/
def sharesOfCoeffs (evalPt : Fin n → ZMod p) (c : Fin q → ZMod p) (i : Fin n) : ZMod p :=
  evalCoeffs c (evalPt i)

theorem sharesOfCoeffs_eq_shares (evalPt : Fin n → ZMod p) (c : Fin q → ZMod p) :
    sharesOfCoeffs evalPt c = shares evalPt (coeffPoly c) := by
  funext i
  exact (eval_coeffPoly c (evalPt i)).symm

/-- Computable Lagrange weight at `0` for node `i ∈ S`. -/
def lagrangeWeightAtZero (evalPt : Fin n → ZMod p) (S : Finset (Fin n)) (i : Fin n) : ZMod p :=
  ∏ j ∈ S.erase i, (evalPt i - evalPt j)⁻¹ * (0 - evalPt j)

/-- Computable Shamir secret recovery at `0` from shares on coalition `S`. -/
def shamirRecover (evalPt : Fin n → ZMod p) (S : Finset (Fin n))
    (share : Fin n → ZMod p) : ZMod p :=
  ∑ i ∈ S, share i * lagrangeWeightAtZero evalPt S i

/-- Agreement between Mathlib's `Lagrange.interpolate` evaluated at `0` and the
computable formula `shamirRecover`. -/
theorem eval_lagrange_interpolate_zero (evalPt : Fin n → ZMod p)
    (S : Finset (Fin n)) (share : Fin n → ZMod p) :
    (Lagrange.interpolate S evalPt share).eval 0 = shamirRecover evalPt S share := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor]

/-- **Exact Shamir reconstruction (any coalition of size `≥ q`):** any coalition
`S` with `q ≤ S.card` reconstructs `f.eval 0` exactly for every polynomial
`f ∈ Polynomial.degreeLT (ZMod p) q`. -/
theorem shamir_reconstruct_ge (evalPt : Fin n → ZMod p)
    (hinj : Function.Injective evalPt)
    (S : Finset (Fin n)) (hS : q ≤ S.card)
    (f : Polynomial (ZMod p)) (hf : f ∈ Polynomial.degreeLT (ZMod p) q) :
    shamirRecover evalPt S (shares evalPt f) = f.eval 0 := by
  have hdeg_lt : f.degree < (S.card : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hf) (WithBot.coe_le_coe.mpr hS)
  have hinterp : f = Lagrange.interpolate S evalPt (shares evalPt f) :=
    Lagrange.eq_interpolate hinj.injOn hdeg_lt
  rw [← eval_lagrange_interpolate_zero, ← hinterp]

/-- **Exact Shamir reconstruction (exact threshold `S.card = q`, `1 ≤ q`).** -/
theorem shamir_reconstruct (evalPt : Fin n → ZMod p)
    (hinj : Function.Injective evalPt)
    (S : Finset (Fin n)) (_hq : 1 ≤ q) (hS : S.card = q)
    (f : Polynomial (ZMod p)) (hf : f ∈ Polynomial.degreeLT (ZMod p) q) :
    shamirRecover evalPt S (shares evalPt f) = f.eval 0 :=
  shamir_reconstruct_ge evalPt hinj S hS.ge f hf

/-- Computable coefficient-vector form of Shamir reconstruction. -/
theorem shamir_reconstruct_coeffs (evalPt : Fin n → ZMod p)
    (hinj : Function.Injective evalPt)
    (S : Finset (Fin n)) (hq : 1 ≤ q) (hS : q ≤ S.card)
    (c : Fin q → ZMod p) :
    shamirRecover evalPt S (sharesOfCoeffs evalPt c) = c ⟨0, hq⟩ := by
  rw [sharesOfCoeffs_eq_shares,
      shamir_reconstruct_ge evalPt hinj S hS (coeffPoly c) (coeffPoly_mem_degreeLT c),
      eval_coeffPoly, evalCoeffs_zero hq]

/-- **Multi-quorum agreement:** any two coalitions `S₁, S₂` of size at least `q`
reconstruct the exact same secret from a degree-`< q` polynomial. -/
theorem shamir_quorum_agreement (evalPt : Fin n → ZMod p)
    (hinj : Function.Injective evalPt)
    (S₁ S₂ : Finset (Fin n)) (hS₁ : q ≤ S₁.card) (hS₂ : q ≤ S₂.card)
    (f : Polynomial (ZMod p)) (hf : f ∈ Polynomial.degreeLT (ZMod p) q) :
    shamirRecover evalPt S₁ (shares evalPt f) =
    shamirRecover evalPt S₂ (shares evalPt f) := by
  rw [shamir_reconstruct_ge evalPt hinj S₁ hS₁ f hf,
      shamir_reconstruct_ge evalPt hinj S₂ hS₂ f hf]

/-! ### Exact Information-Theoretic Perfect Secrecy -/

/-- `n` distinct nonzero evaluation points in `ZMod p` force `n + 1 ≤ p`. -/
theorem card_le_prime_of_nonzero_inj (evalPt : Fin n → ZMod p)
    (hzero : ∀ i, evalPt i ≠ 0) (hinj : Function.Injective evalPt) :
    n + 1 ≤ p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let pts : Finset (ZMod p) := insert 0 (Finset.univ.image evalPt)
  have h0not : (0 : ZMod p) ∉ Finset.univ.image evalPt := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    exact hzero i hi
  have hcard : pts.card = n + 1 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  have hle : pts.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ pts
  rw [hcard, ZMod.card] at hle
  exact hle

/-- The finite set of degree-`< q` coefficient vectors consistent with observed
shares `obs` on coalition `T` and candidate secret `s` at `0`. -/
def ConsistentPolys {p n : ℕ} [Fact p.Prime]
    (evalPt : Fin n → ZMod p) (q : ℕ) (T : Finset (Fin n))
    (obs : T → ZMod p) (s : ZMod p) : Finset (Fin q → ZMod p) :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  Finset.univ.filter fun c : Fin q → ZMod p =>
    evalCoeffs c 0 = s ∧ ∀ i : T, evalCoeffs c (evalPt i.1) = obs i

/-- **Exact information-theoretic perfect secrecy:** for any coalition `T` with
strictly fewer than `q` shares (`T.card < q`, `q ≤ p`) and any observed share
vector `obs : T → ZMod p`, the number of degree-`< q` polynomials consistent with
both `obs` and candidate secret `s : ZMod p` is identically `p ^ (q - 1 - T.card)`,
independent of `s`. -/
theorem shamir_perfect_secrecy_card
    (evalPt : Fin n → ZMod p)
    (hzero : ∀ i, evalPt i ≠ 0) (hinj : Function.Injective evalPt)
    (hq_le_p : q ≤ p)
    (T : Finset (Fin n)) (hT : T.card < q)
    (obs : T → ZMod p) (s : ZMod p) :
    (ConsistentPolys evalPt q T obs s).card = p ^ (q - 1 - T.card) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let known : Finset (ZMod p) := insert 0 (T.image evalPt)
  have h0not : (0 : ZMod p) ∉ T.image evalPt := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
    exact hzero i hi
  have hknown_card : known.card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective T hinj]
  let r : ℕ := q - 1 - T.card
  have hr_le : r ≤ (Finset.univ \ known).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ known), Finset.card_univ, ZMod.card,
      hknown_card]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hr_le
  have hdisj : Disjoint known U :=
    Finset.disjoint_of_subset_right hUsub Finset.sdiff_disjoint.symm
  let W : Finset (ZMod p) := known ∪ U
  have hWcard : W.card = q := by
    rw [Finset.card_union_of_disjoint hdisj, hknown_card, hUcard]
    omega
  have h0W : (0 : ZMod p) ∈ W :=
    Finset.mem_union_left U (Finset.mem_insert_self 0 _)
  have hiW : ∀ i : T, evalPt i.1 ∈ W := fun i =>
    Finset.mem_union_left U (Finset.mem_insert_of_mem (Finset.mem_image_of_mem evalPt i.2))
  have huW : ∀ u : U, u.1 ∈ W := fun u =>
    Finset.mem_union_right known u.2
  -- Bijection between coefficient vectors `Fin q → ZMod p` and evaluations `W → ZMod p`.
  let degEquiv : Polynomial.degreeLT (ZMod p) q ≃ Polynomial.degreeLT (ZMod p) W.card :=
    Equiv.cast (congrArg (fun k => ↥(Polynomial.degreeLT (ZMod p) k)) hWcard.symm)
  let evalEquiv : (Fin q → ZMod p) ≃ (W → ZMod p) :=
    ((Polynomial.degreeLTEquiv (ZMod p) q).symm.toEquiv.trans degEquiv).trans
      (Lagrange.funEquivDegreeLT (s := W) (v := id) Function.injective_id.injOn).toEquiv
  have hevalEquiv_apply : ∀ (c : Fin q → ZMod p) (w : W),
      evalEquiv c w = evalCoeffs c w.1 := by
    intro c w
    have hcast :
        ((degEquiv ((Polynomial.degreeLTEquiv (ZMod p) q).symm c) :
          Polynomial.degreeLT (ZMod p) W.card) : Polynomial (ZMod p)) = coeffPoly c := by
      cases hWcard
      rfl
    change ((degEquiv ((Polynomial.degreeLTEquiv (ZMod p) q).symm c) :
      Polynomial.degreeLT (ZMod p) W.card) : Polynomial (ZMod p)).eval w.1 = evalCoeffs c w.1
    rw [hcast, eval_coeffPoly]
  -- Helper: every `w ∈ W` is either `0`, some `evalPt i` for `i : T`, or in `U`.
  have hU_not_zero : ∀ u : U, u.1 ≠ 0 := by
    intro u h0
    have hmem : u.1 ∈ known := by rw [h0]; exact Finset.mem_insert_self 0 _
    exact Finset.disjoint_left.mp hdisj hmem u.2
  have hU_not_T : ∀ u : U, ¬ ∃ i : T, evalPt i.1 = u.1 := by
    rintro u ⟨i, hi⟩
    have hmem : u.1 ∈ known := by
      rw [← hi]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem evalPt i.2)
    exact Finset.disjoint_left.mp hdisj hmem u.2
  -- Build the evaluation target on `W` from free values `g : U → ZMod p`.
  let target (g : U → ZMod p) (w : W) : ZMod p :=
    if h0 : w.1 = 0 then s
    else if h : ∃ i : T, evalPt i.1 = w.1 then obs (Classical.choose h)
    else
      have hwU : w.1 ∈ U := by
        rcases Finset.mem_union.mp w.2 with hwk | hwu
        · rcases Finset.mem_insert.mp hwk with h0' | himg
          · exact absurd h0' h0
          · rcases Finset.mem_image.mp himg with ⟨i, hiT, hiEq⟩
            exact absurd ⟨⟨i, hiT⟩, hiEq⟩ h
        · exact hwu
      g ⟨w.1, hwU⟩
  have htarget_zero : ∀ g, target g ⟨0, h0W⟩ = s := by
    intro g
    simp [target]
  have htarget_T : ∀ g (i : T), target g ⟨evalPt i.1, hiW i⟩ = obs i := by
    intro g i
    have hne : evalPt i.1 ≠ 0 := hzero i.1
    have hex : ∃ j : T, evalPt j.1 = evalPt i.1 := ⟨i, rfl⟩
    simp only [target, hne, ↓reduceDIte, hex]
    have hchoose : Classical.choose hex = i :=
      Subtype.ext (hinj (Classical.choose_spec hex))
    rw [hchoose]
  have htarget_U : ∀ g (u : U), target g ⟨u.1, huW u⟩ = g u := by
    intro g u
    have hne : u.1 ≠ 0 := hU_not_zero u
    have hnoT : ¬ ∃ i : T, evalPt i.1 = u.1 := hU_not_T u
    simp only [target, hne, ↓reduceDIte, hnoT]
  -- Explicit bijection from `U → ZMod p` onto `ConsistentPolys evalPt q T obs s`.
  have hcard_eq :
      (Finset.univ : Finset (U → ZMod p)).card =
      (ConsistentPolys evalPt q T obs s).card := by
    refine Finset.card_bij (fun (g : U → ZMod p) _ => evalEquiv.symm (target g)) ?_ ?_ ?_
    · intro g _
      simp only [ConsistentPolys, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · have h0 := hevalEquiv_apply (evalEquiv.symm (target g)) ⟨0, h0W⟩
        rw [evalEquiv.apply_symm_apply, htarget_zero] at h0
        exact h0.symm
      · intro i
        have hi := hevalEquiv_apply (evalEquiv.symm (target g)) ⟨evalPt i.1, hiW i⟩
        rw [evalEquiv.apply_symm_apply, htarget_T] at hi
        exact hi.symm
    · intro g₁ _ g₂ _ heq
      have htar : target g₁ = target g₂ := evalEquiv.symm.injective heq
      funext u
      have hu := congrFun htar ⟨u.1, huW u⟩
      rwa [htarget_U, htarget_U] at hu
    · intro c hc
      simp only [ConsistentPolys, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      let g : U → ZMod p := fun u => evalCoeffs c u.1
      refine ⟨g, Finset.mem_univ _, ?_⟩
      apply evalEquiv.injective
      rw [evalEquiv.apply_symm_apply]
      funext w
      rw [hevalEquiv_apply]
      by_cases h0 : w.1 = 0
      · have hw : w = ⟨0, h0W⟩ := Subtype.ext h0
        rw [hw]
        exact (htarget_zero g).trans hc.1.symm
      · by_cases hTmem : ∃ i : T, evalPt i.1 = w.1
        · obtain ⟨i, hi⟩ := hTmem
          have hw : w = ⟨evalPt i.1, hiW i⟩ := Subtype.ext hi.symm
          rw [hw]
          exact (htarget_T g i).trans (hc.2 i).symm
        · have hwU : w.1 ∈ U := by
            rcases Finset.mem_union.mp w.2 with hwk | hwu
            · rcases Finset.mem_insert.mp hwk with h0' | himg
              · exact absurd h0' h0
              · rcases Finset.mem_image.mp himg with ⟨i, hiT, hiEq⟩
                exact absurd ⟨⟨i, hiT⟩, hiEq⟩ hTmem
            · exact hwu
          have hw : w = ⟨w.1, huW ⟨w.1, hwU⟩⟩ := rfl
          rw [hw]
          exact htarget_U g ⟨w.1, hwU⟩
  rw [← hcard_eq, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, hUcard]

/-- Variant deriving `q ≤ p` automatically whenever `q ≤ n` (from injective nonzero
evaluation points `evalPt : Fin n → ZMod p`). -/
theorem shamir_perfect_secrecy_card_of_le_n
    (evalPt : Fin n → ZMod p)
    (hzero : ∀ i, evalPt i ≠ 0) (hinj : Function.Injective evalPt)
    (hq_le_n : q ≤ n)
    (T : Finset (Fin n)) (hT : T.card < q)
    (obs : T → ZMod p) (s : ZMod p) :
    (ConsistentPolys evalPt q T obs s).card = p ^ (q - 1 - T.card) := by
  have hnp : n + 1 ≤ p := card_le_prime_of_nonzero_inj evalPt hzero hinj
  exact shamir_perfect_secrecy_card evalPt hzero hinj (by omega) T hT obs s

/-- **Uniformity corollary:** any two candidate secrets `s₁, s₂ : ZMod p` have the
exact same count of consistent degree-`< q` polynomials given any `< q` shares. -/
theorem shamir_perfect_secrecy_uniform
    (evalPt : Fin n → ZMod p)
    (hzero : ∀ i, evalPt i ≠ 0) (hinj : Function.Injective evalPt)
    (hq_le_p : q ≤ p)
    (T : Finset (Fin n)) (hT : T.card < q)
    (obs : T → ZMod p) (s₁ s₂ : ZMod p) :
    (ConsistentPolys evalPt q T obs s₁).card =
    (ConsistentPolys evalPt q T obs s₂).card := by
  rw [shamir_perfect_secrecy_card evalPt hzero hinj hq_le_p T hT obs s₁,
      shamir_perfect_secrecy_card evalPt hzero hinj hq_le_p T hT obs s₂]

/-- **Every secret remains possible:** for every `s : ZMod p`, there exists a
degree-`< q` polynomial consistent with `obs` whose secret at `0` is `s`. -/
theorem shamir_perfect_secrecy_all_secrets_possible
    (evalPt : Fin n → ZMod p)
    (hzero : ∀ i, evalPt i ≠ 0) (hinj : Function.Injective evalPt)
    (hq_le_p : q ≤ p)
    (T : Finset (Fin n)) (hT : T.card < q)
    (obs : T → ZMod p) (s : ZMod p) :
    (ConsistentPolys evalPt q T obs s).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hcard := shamir_perfect_secrecy_card evalPt hzero hinj hq_le_p T hT obs s
  rw [hempty, Finset.card_empty] at hcard
  have hpos : 0 < p ^ (q - 1 - T.card) := Nat.pow_pos (Fact.out : p.Prime).pos
  omega

/-- **Exact posterior total count:** every secret `s` accounts for an exact `1 / p`
share of all degree-`< q` polynomials consistent with `obs`. -/
theorem shamir_total_consistent_card
    (evalPt : Fin n → ZMod p)
    (hzero : ∀ i, evalPt i ≠ 0) (hinj : Function.Injective evalPt)
    (hq_le_p : q ≤ p)
    (T : Finset (Fin n)) (hT : T.card < q)
    (obs : T → ZMod p) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    (Finset.univ.filter fun c : Fin q → ZMod p =>
      ∀ i : T, evalCoeffs c (evalPt i.1) = obs i).card = p ^ (q - T.card) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let allConsistent : Finset (Fin q → ZMod p) :=
    Finset.univ.filter fun c : Fin q → ZMod p =>
      ∀ i : T, evalCoeffs c (evalPt i.1) = obs i
  have hbi : allConsistent =
      Finset.univ.biUnion (fun s : ZMod p => ConsistentPolys evalPt q T obs s) := by
    ext c
    simp only [allConsistent, ConsistentPolys, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · intro h
      exact ⟨evalCoeffs c 0, rfl, h⟩
    · rintro ⟨_, _, h⟩
      exact h
  have hcard : allConsistent.card =
      ∑ s : ZMod p, (ConsistentPolys evalPt q T obs s).card := by
    rw [hbi]
    refine Finset.card_biUnion fun s₁ _ s₂ _ hne => ?_
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [ConsistentPolys, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hne (hc₁.1.symm.trans hc₂.1)
  rw [hcard]
  have hsum : ∑ s : ZMod p, (ConsistentPolys evalPt q T obs s).card =
      ∑ _s : ZMod p, p ^ (q - 1 - T.card) :=
    Finset.sum_congr rfl fun s _ =>
      shamir_perfect_secrecy_card evalPt hzero hinj hq_le_p T hT obs s
  rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hexp : q - T.card = (q - 1 - T.card) + 1 := by omega
  rw [hexp, pow_succ, mul_comm]

/-! ### Realizer C: Quorum-Threshold Shamir Seal -/

/-- Pack a secret `m : ZMod p` at degree `0` with `q - 1` masking coefficients
`mask : Fin (q - 1) → ZMod p` into a degree-`< q` coefficient vector. -/
def packShamirCoeffs {p q : ℕ} (m : ZMod p) (mask : Fin (q - 1) → ZMod p) :
    Fin q → ZMod p :=
  fun j =>
    if h0 : j.val = 0 then m
    else mask ⟨j.val - 1, by omega⟩

theorem packShamirCoeffs_zero {p q : ℕ} (hq : 1 ≤ q) (m : ZMod p)
    (mask : Fin (q - 1) → ZMod p) :
    packShamirCoeffs m mask ⟨0, hq⟩ = m := by
  simp [packShamirCoeffs]

/-- Sealing facet of a quorum-threshold Shamir seal. -/
structure ShamirPen (Key : Type) (q p : ℕ) where
  brand : Key
  mask : Fin (q - 1) → ZMod p

/-- Quorum reading facet: a brand together with an authorized coalition of size
at least `q`. -/
structure ShamirReader (Key : Type) (n q : ℕ) where
  brand : Key
  quorum : Finset (Fin n)
  valid : q ≤ quorum.card

/-- Distributed Shamir box: a brand and the share vector across `Fin n`. -/
structure ShamirBox (Key : Type) (n p : ℕ) where
  brand : Key
  share : Fin n → ZMod p

/-- **Realizer C:** computable quorum-threshold Shamir `SealRealizer` over `ZMod p`.
Sealing evaluates a degree-`< q` polynomial with constant term `m` at `evalPt`;
opening interpolates the quorum's shares at `0` via `shamirRecover`. -/
def shamirQuorumRealizer {Key : Type} [DecidableEq Key]
    {p n q : ℕ} [Fact p.Prime] (hq : 1 ≤ q)
    (evalPt : Fin n → ZMod p) (hinj : Function.Injective evalPt)
    (defaultQuorum : Finset (Fin n)) (hdefault : q ≤ defaultQuorum.card)
    (maskOf : Key → Fin (q - 1) → ZMod p) : SealRealizer Key (ZMod p) where
  Pen := ShamirPen Key q p
  Reader := ShamirReader Key n q
  Box := ShamirBox Key n p
  mkPair k := (⟨k, maskOf k⟩, ⟨k, defaultQuorum, hdefault⟩)
  box pen m := ⟨pen.brand, sharesOfCoeffs evalPt (packShamirCoeffs m pen.mask)⟩
  openBox reader b :=
    if reader.brand = b.brand then
      some (shamirRecover evalPt reader.quorum b.share)
    else
      none
  open_box_self k m := by
    simp only [↓reduceIte, Option.some.injEq]
    rw [shamir_reconstruct_coeffs evalPt hinj defaultQuorum hq hdefault,
        packShamirCoeffs_zero hq]
  open_box_ne {k₁ k₂} m hne := by
    simp [hne.symm]

/-- Any authorized quorum `S ∈ thresholdAccess (Fin n) q` opens a Shamir box
sealed under key `k` to the exact secret `m`, regardless of which default quorum
was paired with `mkPair k`. -/
theorem shamirQuorumRealizer_any_quorum_opens {Key : Type} [DecidableEq Key]
    {p n q : ℕ} [Fact p.Prime] (hq : 1 ≤ q)
    (evalPt : Fin n → ZMod p) (hinj : Function.Injective evalPt)
    (defaultQuorum : Finset (Fin n)) (hdefault : q ≤ defaultQuorum.card)
    (maskOf : Key → Fin (q - 1) → ZMod p)
    (k : Key) (m : ZMod p) (S : Finset (Fin n)) (hS : S ∈ thresholdAccess (Fin n) q) :
    let R := shamirQuorumRealizer hq evalPt hinj defaultQuorum hdefault maskOf
    let readerS : ShamirReader Key n q := ⟨k, S, mem_thresholdAccess.mp hS⟩
    R.openBox readerS (R.box (R.mkPair k).1 m) = some m := by
  intro R readerS
  have hScard : q ≤ S.card := mem_thresholdAccess.mp hS
  simp only [R, readerS, shamirQuorumRealizer, ↓reduceIte, Option.some.injEq]
  rw [shamir_reconstruct_coeffs evalPt hinj S hq hScard, packShamirCoeffs_zero hq]

end Shamir

/-! ## Section 4: Concrete Positive and Negative Controls -/

namespace Controls

/-! ### Control 1: `n = 4`, `f = 1`, `u = 0`, `q = 3`, `p = 101` -/

instance instFactPrime101 : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- On 4 machines with 1 faulty and 0 unreachable, `q = 3` simultaneously satisfies
availability, confidentiality against 1 faulty machine, and overlap (no-equivocation). -/
theorem control1_all_three :
    (thresholdAccess (Fin 4) 3).Available 1 0 ∧
    (thresholdAccess (Fin 4) 3).Confidential 1 ∧
    (thresholdAccess (Fin 4) 3).HasOverlap (thresholdAccess_nonempty (by decide)) 1 :=
  (threshold_seal_all_three_iff (V := Fin 4) (q := 3) (f := 1) (u := 0)
    (by decide) (by decide) (by decide)).mpr (by decide)

/-- On 4 machines with 1 faulty and `q = 3`, honest single-signing prevents
equivocation for any statement type. -/
theorem control1_no_equivocation {Statement : Type*}
    {faulty : Finset (Fin 4)} (hfaulty : faulty.card ≤ 1)
    {signs : Fin 4 → Statement → Prop} (hhonest : HonestSingleSign faulty signs)
    {x y : Statement}
    (hx : QuorumSigned (thresholdAccess (Fin 4) 3) signs x)
    (hy : QuorumSigned (thresholdAccess (Fin 4) 3) signs y) :
    x = y :=
  threshold_seal_no_equivocation (by decide) (by decide) hfaulty hhonest hx hy

/-- Evaluation points `[1, 2, 3, 4]` in `ZMod 101`. -/
def control1Pts : Fin 4 → ZMod 101 := fun i => ((i.val + 1 : ℕ) : ZMod 101)

theorem control1Pts_ne_zero : ∀ i : Fin 4, control1Pts i ≠ 0 := by
  intro i
  fin_cases i <;> decide

theorem control1Pts_inj : Function.Injective control1Pts := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Concrete degree-2 polynomial `f(x) = 42 + 17x + 53x²` over `ZMod 101`. -/
def control1Coeffs : Fin 3 → ZMod 101
  | ⟨0, _⟩ => 42
  | ⟨1, _⟩ => 17
  | ⟨2, _⟩ => 53

/-- Shares of `f(x) = 42 + 17x + 53x²` at `[1, 2, 3, 4]` in `ZMod 101`. -/
def control1Shares : Fin 4 → ZMod 101 := sharesOfCoeffs control1Pts control1Coeffs

theorem control1_shares_values :
    control1Shares 0 = 11 ∧ control1Shares 1 = 86 ∧
    control1Shares 2 = 65 ∧ control1Shares 3 = 49 := by
  decide

def triple012 : Finset (Fin 4) := {0, 1, 2}
def triple013 : Finset (Fin 4) := {0, 1, 3}
def triple023 : Finset (Fin 4) := {0, 2, 3}
def triple123 : Finset (Fin 4) := {1, 2, 3}
def allFour : Finset (Fin 4) := {0, 1, 2, 3}

/-- All four 3-of-4 subsets and the full 4-of-4 set reconstruct exact secret `42`. -/
theorem control1_reconstruct_all_quorums :
    shamirRecover control1Pts triple012 control1Shares = 42 ∧
    shamirRecover control1Pts triple013 control1Shares = 42 ∧
    shamirRecover control1Pts triple023 control1Shares = 42 ∧
    shamirRecover control1Pts triple123 control1Shares = 42 ∧
    shamirRecover control1Pts allFour control1Shares = 42 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact shamir_reconstruct_coeffs control1Pts control1Pts_inj triple012 (by decide) (by decide)
      control1Coeffs
  · exact shamir_reconstruct_coeffs control1Pts control1Pts_inj triple013 (by decide) (by decide)
      control1Coeffs
  · exact shamir_reconstruct_coeffs control1Pts control1Pts_inj triple023 (by decide) (by decide)
      control1Coeffs
  · exact shamir_reconstruct_coeffs control1Pts control1Pts_inj triple123 (by decide) (by decide)
      control1Coeffs
  · exact shamir_reconstruct_coeffs control1Pts control1Pts_inj allFour (by decide) (by decide)
      control1Coeffs

def pair01 : Finset (Fin 4) := {0, 1}

def control1Obs01 : pair01 → ZMod 101 := fun i => control1Shares i.1

/-- With 2 observed shares on `{0, 1}`, every candidate secret `s : ZMod 101` has
exact count `101 ^ (3 - 1 - 2) = 1` consistent polynomial: all 101 secrets remain
equally likely. -/
theorem control1_two_shares_perfect_secrecy (s : ZMod 101) :
    (ConsistentPolys control1Pts 3 pair01 control1Obs01 s).card = 1 := by
  have h := shamir_perfect_secrecy_card_of_le_n control1Pts control1Pts_ne_zero control1Pts_inj
    (by decide : 3 ≤ 4) pair01 (by decide : pair01.card < 3) control1Obs01 s
  have hcard : pair01.card = 2 := by decide
  rw [hcard] at h
  simpa using h

/-- Concrete alternative polynomial `g(x) = 99 + 83x + 31x²` over `ZMod 101` with
distinct secret `99 ≠ 42`, agreeing identically with `f` on shares `0` and `1`. -/
def control1AltCoeffs : Fin 3 → ZMod 101
  | ⟨0, _⟩ => 99
  | ⟨1, _⟩ => 83
  | ⟨2, _⟩ => 31

theorem control1_two_shares_alternative_secret_99 :
    evalCoeffs control1AltCoeffs 0 = 99 ∧
    (99 : ZMod 101) ≠ 42 ∧
    sharesOfCoeffs control1Pts control1AltCoeffs 0 = control1Shares 0 ∧
    sharesOfCoeffs control1Pts control1AltCoeffs 1 = control1Shares 1 := by
  decide

/-! ### Control 2: Sharp Failure Boundaries on `n = 4`, `f = 1` -/

/-- At `q = 2` on 4 machines with 1 faulty, overlap fails. -/
theorem control2_q2_not_overlap :
    ¬ (thresholdAccess (Fin 4) 2).HasOverlap (thresholdAccess_nonempty (by decide)) 1 := by
  rw [hasOverlap_thresholdAccess_iff (by decide) 1]
  decide

/-- Explicit conflicting quorum seals at `q = 2`: faulty machine `0` equivocates
between `{0, 1}` (signing `true`) and `{0, 2}` (signing `false`), while all honest
machines `{1, 2, 3}` single-sign. -/
theorem control2_q2_explicit_equivocation :
    let faulty : Finset (Fin 4) := {0}
    let signs : Fin 4 → Bool → Prop := fun v b =>
      (v ∈ ({0, 1} : Finset (Fin 4)) ∧ b = true) ∨
      (v ∈ ({0, 2} : Finset (Fin 4)) ∧ b = false)
    faulty.card = 1 ∧
    HonestSingleSign faulty signs ∧
    QuorumSigned (thresholdAccess (Fin 4) 2) signs true ∧
    QuorumSigned (thresholdAccess (Fin 4) 2) signs false := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro v hvhonest a b ha hb
    fin_cases v
    · exact absurd (by decide : (0 : Fin 4) ∈ ({0} : Finset (Fin 4))) hvhonest
    · rcases ha with ⟨_, rfl⟩ | ⟨hmem, _⟩
      · rcases hb with ⟨_, rfl⟩ | ⟨hmem', _⟩
        · rfl
        · exact absurd hmem' (by decide)
      · exact absurd hmem (by decide)
    · rcases ha with ⟨hmem, _⟩ | ⟨_, rfl⟩
      · exact absurd hmem (by decide)
      · rcases hb with ⟨hmem', _⟩ | ⟨_, rfl⟩
        · exact absurd hmem' (by decide)
        · rfl
    · rcases ha with ⟨hmem, _⟩ | ⟨hmem, _⟩ <;> exact absurd hmem (by decide)
  · exact ⟨{0, 1}, by rw [thresholdAccess_quorums, Quorums.mem_thresholdFamily]; decide,
      fun v hv => Or.inl ⟨hv, rfl⟩⟩
  · exact ⟨{0, 2}, by rw [thresholdAccess_quorums, Quorums.mem_thresholdFamily]; decide,
      fun v hv => Or.inr ⟨hv, rfl⟩⟩

/-- At `q = 4` on 4 machines, availability fails with 1 silent faulty machine. -/
theorem control2_q4_not_available :
    ¬ (thresholdAccess (Fin 4) 4).Available 1 0 := by
  rw [threshold_seal_available_iff (by decide) 1 0]
  decide

/-- At `q = 3` on 4 machines, availability fails when 1 machine is faulty and 1
machine is unreachable (`f = 1, u = 1`). -/
theorem control2_q3_faulty_and_unreachable_not_available :
    ¬ (thresholdAccess (Fin 4) 3).Available 1 1 := by
  rw [threshold_seal_available_iff (by decide) 1 1]
  decide

/-- At `q = 1` on 4 machines, confidentiality fails against 1 faulty machine. -/
theorem control2_q1_not_confidential :
    ¬ (thresholdAccess (Fin 4) 1).Confidential 1 := by
  rw [threshold_seal_confidential_iff (by decide)]
  decide

/-! ### Control 3: Single-Holder Principal Reduction and Three-Realizer Independence -/

/-- Concrete single-holder reduction: `principalFamily (0 : Fin 4)` protects
nonce `0` under brand `0` when only the sealing facet is held, matching
`Seal.Controls.sealerAndNonce`. -/
theorem control3_principal_reduction
    {c : Config Bool} (run : Reach Seal.Controls.anything Seal.Controls.sealerAndNonce c) :
    c.sealedUnder 0 0 := by
  refine principalFamily_unexposed_of_reach run (0 : Fin 4) (fun i => i.val) (fun i => i.val)
    (by decide) (by decide) ?_ ?_
  · rintro ⟨p, v, held, has⟩
    by_cases same : p = 0
    · subst same
      simp [Seal.Controls.sealerAndNonce, Config.give, Function.update_self] at held
      rcases held with rfl | rfl <;> simp [Rights.sealOnly] at has
    · simp [Seal.Controls.sealerAndNonce, Config.give, Function.update_of_ne same] at held
  · intro p v held shows
    by_cases same : p = 0
    · subst same
      simp [Seal.Controls.sealerAndNonce, Config.give, Function.update_self] at held
      rcases held with rfl | rfl <;> simp at shows
    · simp [Seal.Controls.sealerAndNonce, Config.give, Function.update_of_ne same] at held

/-- Concrete seal program creating two key pairs, sealing `42` under key `0` and
`77` under key `1`, opening with matching readers and rejecting mismatched readers. -/
def control3Prog : List (SealOp Nat (ZMod 101)) :=
  [ .mkPair 0
  , .mkPair 1
  , .literal 42
  , .literal 77
  , .box 0 0
  , .box 1 1
  , .openBox 0 0
  , .openBox 1 0
  , .openBox 1 1
  , .openBox 0 1
  ]

def control3RealizerA : SealRealizer Nat (ZMod 101) :=
  localAddressRealizer Nat (ZMod 101)

def control3Pub (k : Nat) : Nat := 2 * k + 1

theorem control3Pub_inj : Function.Injective control3Pub := by
  intro a b h
  simp only [control3Pub] at h
  omega

def control3RealizerB : SealRealizer Nat (ZMod 101) :=
  symAsymRealizer control3Pub control3Pub_inj

def control3Mask (k : Nat) : Fin 2 → ZMod 101
  | ⟨0, _⟩ => ((17 + 3 * k : ℕ) : ZMod 101)
  | ⟨1, _⟩ => ((53 + 5 * k : ℕ) : ZMod 101)

def control3RealizerC : SealRealizer Nat (ZMod 101) :=
  shamirQuorumRealizer (Key := Nat) (p := 101) (n := 4) (q := 3)
    (by decide) control1Pts control1Pts_inj triple012 (by decide) control3Mask

/-- All three distinct realizers — process-local address (A), symbolic asymmetric
key pair (B), and Shamir `(3, 4)` quorum over `ZMod 101` (C) — produce the exact
same observable trace `[some 42, none, some 77, none]`. -/
theorem control3_three_realizers_agree :
    (runSealProg control3RealizerA control3Prog).obs =
      (runSealProg control3RealizerB control3Prog).obs ∧
    (runSealProg control3RealizerB control3Prog).obs =
      (runSealProg control3RealizerC control3Prog).obs ∧
    (runSealProg control3RealizerA control3Prog).obs =
      [some 42, none, some 77, none] := by
  have hAB := (seal_program_invariant_across_realizers
    control3RealizerA control3RealizerB control3Prog).1
  have hBC := (seal_program_invariant_across_realizers
    control3RealizerB control3RealizerC control3Prog).1
  refine ⟨hAB, hBC, ?_⟩
  decide

/-- Concrete forged-pen rejection: a party starting with key `0`'s reader and key
`1`'s pen cannot produce any box opening under key `0`'s reader across any
program avoiding `mkPair 0` (illustrated for any realizer `R`). -/
theorem control3_forged_pen_rejected (R : SealRealizer Nat (ZMod 101))
    (prog : List (SealOp Nat (ZMod 101))) (havoid : ∀ op ∈ prog, OpAvoidsKey 0 op) :
    let attackerStart : SealState R :=
      { pens := [(R.mkPair 1).1]
      , readers := [(R.mkPair 0).2, (R.mkPair 1).2]
      , boxes := []
      , msgs := [42]
      , obs := [] }
    ∀ b ∈ (runSealProgFrom R attackerStart prog).boxes,
      R.openBox (R.mkPair 0).2 b = none := by
  intro attackerStart
  refine facet_separation_no_forge R ?_ prog havoid
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [attackerStart, List.mem_singleton] at hp
    exact ⟨1, by decide, hp⟩
  · intro b hb
    simp [attackerStart] at hb

end Controls

end Mettapedia.Languages.MeTTa.Seal.QuorumSeals

end
