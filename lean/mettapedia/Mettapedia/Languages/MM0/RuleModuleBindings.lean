module

public import Mettapedia.Languages.HOLLight.RuleModuleInterning
public import Mettapedia.Languages.MM0.Formats.MMB.Decode

/-!
# Generic Component Bindings for `MM0Kernel.module` and `MMBStream.module`

The MM0 proof kernel (`MM0Kernel.module`) and MMB byte stream decoder (`MMBStream.module`)
are compiled to C by `rulec`.  Certain judgments are answered by generic C components
declared in `mm0k.bindings` and `mmb_reader.bindings`, while the modules' rewrite rules
remain the normative contract (checked at runtime under `-DRC_CHECK_NATIVE`).

This file transcribes the bound judgments of both modules rule by rule and proves that
each component computes the exact relation defined by the rules:

1. **Binary naturals (`MM0Nat`: `nat.z`, `nat.b0`, `nat.b1`)** — `nat.inc`, `nat.pred`,
   `nat.add`, `nat.cmp`, `nat.eq`, `nat.lt` (`natInc_iff`, `natPred_iff`, `natAdd_iff`,
   `natCmp_iff`, `natEq_iff`, `natLt_iff`).
2. **Canonical LSB-first bitsets (`DepSet`: `ds.z`, `ds.bit`, `b0`, `b1`)** — `ds.push`,
   `ds.or` (`Nat.lor`), `ds.and` (`Nat.land`), `ds.andnot` (bitwise `a & ~b`),
   `ds.eq`, `ds.is-zero`, `ds.single`, `ds.mask`, `ds.below`
   (`dsPush_binding`, `dsOr_binding`, `dsAnd_binding`, `dsAndnot_binding`, `dsEq_binding`,
   `dsSingle_val`, `dsMask_val`, `dsBelow_iff`).
3. **Radix `IdSet`, `Deps`, and `MbExpr` allocation identity** — `nsEq_binding`,
   `depsEq_binding`, and `mbSame_binding` (under the fresh-allocation invariant of the
   MMB expression store, pointer identity coincides with allocation-id equality).
4. **`MMBStream.module` byte decoders** — 64-bit `ReadTypeWord` bit-splitting
   (`bound:1, sort:7, reserved:1, deps:55`) refined onto `Formats.MMB.Decode.argAt` /
   `Decode.argType`, and `MMBReadCmd5` (`tagged-le2` with 5-byte read-ahead) refined onto
   both the module's byte-decoding rules and `Formats.MMB.Decode.command`
   (`readTypeWord_spec`, `readCmd5_binding`, `readCmd5_matches_decode`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RuleModuleBindings

open Mettapedia.Languages.HOLLight.RuleModuleInterning
  (Tree Store readback Interning interning_eq_iff)
open Mettapedia.Languages.MM0.Formats.MMB (ExprType)
open Mettapedia.Languages.MM0.Formats.MMB.Decode

/-! ## Section 1: Booleans, Ordering, and Binary Naturals (`MM0Nat`) -/

inductive MBool where
  | t
  | f
  deriving DecidableEq, Repr

def MBool.ofBool : Bool → MBool
  | true => .t
  | false => .f

def MBool.toBool : MBool → Bool
  | .t => true
  | .f => false

@[simp] theorem MBool.toBool_ofBool (b : Bool) : (MBool.ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem MBool.ofBool_toBool (b : MBool) : MBool.ofBool b.toBool = b := by
  cases b <;> rfl

inductive MCmp where
  | lt
  | eq
  | gt
  deriving DecidableEq, Repr

def cmpOfNat (a b : Nat) : MCmp :=
  if a < b then .lt else if a = b then .eq else .gt

def cmpIsEq : MCmp → MBool
  | .eq => .t
  | .lt => .f
  | .gt => .f

def cmpIsLt : MCmp → MBool
  | .lt => .t
  | .eq => .f
  | .gt => .f

inductive BoolAnd : MBool → MBool → MBool → Prop where
  | andT (b : MBool) : BoolAnd .t b b
  | andF (b : MBool) : BoolAnd .f b .f

theorem boolAnd_iff (a b r : MBool) :
    BoolAnd a b r ↔ r = MBool.ofBool (a.toBool && b.toBool) := by
  constructor
  · intro h; cases h <;> cases b <;> rfl
  · intro h; subst h; cases a <;> cases b <;> constructor

inductive BoolEq : MBool → MBool → MBool → Prop where
  | tt : BoolEq .t .t .t
  | ff : BoolEq .f .f .t
  | tf : BoolEq .t .f .f
  | ft : BoolEq .f .t .f

theorem boolEq_iff (a b r : MBool) :
    BoolEq a b r ↔ r = MBool.ofBool (decide (a = b)) := by
  constructor
  · intro h; cases h <;> rfl
  · intro h; subst h; cases a <;> cases b <;> constructor

/-- LSB-first binary natural numerals of `MM0Kernel.module` (`nat.z`, `nat.b0`, `nat.b1`). -/
inductive MM0Nat where
  | z
  | b0 (n : MM0Nat)
  | b1 (n : MM0Nat)
  deriving DecidableEq, Repr

def MM0Nat.toNat : MM0Nat → Nat
  | .z => 0
  | .b0 n => 2 * n.toNat
  | .b1 n => 2 * n.toNat + 1

/-- Canonical numeral constructor (forbids leading zero `b0 z`). -/
def MM0Nat.ofNat (n : Nat) : MM0Nat :=
  if h : n = 0 then .z
  else if n % 2 = 0 then .b0 (MM0Nat.ofNat (n / 2))
  else .b1 (MM0Nat.ofNat (n / 2))
termination_by n
decreasing_by all_goals omega

theorem MM0Nat.ofNat_zero : MM0Nat.ofNat 0 = .z := by
  rw [MM0Nat.ofNat]; simp

theorem MM0Nat.ofNat_even {n : Nat} (hn : n ≠ 0) (he : n % 2 = 0) :
    MM0Nat.ofNat n = .b0 (MM0Nat.ofNat (n / 2)) := by
  rw [MM0Nat.ofNat]; simp [hn, he]

theorem MM0Nat.ofNat_odd {n : Nat} (ho : n % 2 = 1) :
    MM0Nat.ofNat n = .b1 (MM0Nat.ofNat (n / 2)) := by
  have hn : n ≠ 0 := by omega
  have hne : n % 2 ≠ 0 := by omega
  rw [MM0Nat.ofNat]; simp [hn, hne]

@[simp] theorem MM0Nat.toNat_ofNat (n : Nat) : (MM0Nat.ofNat n).toNat = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [ofNat_zero, toNat]
    · by_cases he : n % 2 = 0
      · rw [ofNat_even hn he, toNat, ih (n / 2) (by omega)]; omega
      · have ho : n % 2 = 1 := by omega
        rw [ofNat_odd ho, toNat, ih (n / 2) (by omega)]; omega

theorem MM0Nat.ofNat_injective {a b : Nat} (h : MM0Nat.ofNat a = MM0Nat.ofNat b) : a = b := by
  have := congrArg MM0Nat.toNat h
  simpa using this

/-- Canonicality predicate: `b0 z` never appears. -/
inductive MM0Nat.Canonical : MM0Nat → Prop where
  | z : Canonical .z
  | b0 {n : MM0Nat} : Canonical n → n ≠ .z → Canonical (.b0 n)
  | b1 {n : MM0Nat} : Canonical n → Canonical (.b1 n)

theorem MM0Nat.ofNat_ne_z {n : Nat} (hn : n ≠ 0) : MM0Nat.ofNat n ≠ .z := by
  intro h
  have := congrArg MM0Nat.toNat h
  simp [toNat] at this
  exact hn this

theorem MM0Nat.canonical_ofNat (n : Nat) : (MM0Nat.ofNat n).Canonical := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; rw [ofNat_zero]; exact .z
    · by_cases he : n % 2 = 0
      · rw [ofNat_even hn he]
        exact .b0 (ih (n / 2) (by omega)) (ofNat_ne_z (by omega))
      · have ho : n % 2 = 1 := by omega
        rw [ofNat_odd ho]
        exact .b1 (ih (n / 2) (by omega))

theorem MM0Nat.ofNat_toNat {x : MM0Nat} (hc : x.Canonical) : MM0Nat.ofNat x.toNat = x := by
  induction hc with
  | z => exact ofNat_zero
  | @b0 n _ hnz ih =>
    have hpos : n.toNat ≠ 0 := by
      intro h0
      rw [← ih, h0, ofNat_zero] at hnz
      exact hnz rfl
    rw [toNat, ofNat_even (n := 2 * n.toNat) (by omega) (by omega)]
    have hdiv : (2 * n.toNat) / 2 = n.toNat := by omega
    rw [hdiv, ih]
  | @b1 n _ ih =>
    rw [toNat, ofNat_odd (n := 2 * n.toNat + 1) (by omega)]
    have hdiv : (2 * n.toNat + 1) / 2 = n.toNat := by omega
    rw [hdiv, ih]

/-- Rules `nat-inc-*` of `MM0Kernel.module`. -/
inductive NatInc : MM0Nat → MM0Nat → Prop where
  | z : NatInc .z (.b1 .z)
  | b0 (n : MM0Nat) : NatInc (.b0 n) (.b1 n)
  | b1 {n m : MM0Nat} : NatInc n m → NatInc (.b1 n) (.b0 m)

theorem natInc_functional {a r1 r2 : MM0Nat} (h1 : NatInc a r1) (h2 : NatInc a r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | z => cases h2; rfl
  | b0 n => cases h2; rfl
  | b1 _ ih => cases h2 with | b1 h2' => rw [ih h2']

theorem natInc_ofNat (a : Nat) : NatInc (MM0Nat.ofNat a) (MM0Nat.ofNat (a + 1)) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      have h1 : MM0Nat.ofNat 1 = .b1 .z := by
        rw [MM0Nat.ofNat_odd (n := 1) (by omega), MM0Nat.ofNat_zero]
      rw [MM0Nat.ofNat_zero, h1]
      exact .z
    · by_cases he : a % 2 = 0
      · have hl := MM0Nat.ofNat_even (n := a) ha he
        have hr := MM0Nat.ofNat_odd (n := a + 1) (by omega)
        have hdiv : (a + 1) / 2 = a / 2 := by omega
        rw [hl, hr, hdiv]
        exact .b0 _
      · have ho : a % 2 = 1 := by omega
        have hl := MM0Nat.ofNat_odd (n := a) ho
        have hr := MM0Nat.ofNat_even (n := a + 1) (by omega) (by omega)
        have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
        rw [hl, hr, hdiv]
        exact .b1 (ih (a / 2) (by omega))

theorem natInc_iff (a : Nat) (r : MM0Nat) :
    NatInc (MM0Nat.ofNat a) r ↔ r = MM0Nat.ofNat (a + 1) :=
  ⟨fun h => natInc_functional h (natInc_ofNat a), fun h => h ▸ natInc_ofNat a⟩

/-- Rules `nat-pred-*` of `MM0Kernel.module` (partial: no rule for `nat.z`). -/
inductive NatPred : MM0Nat → MM0Nat → Prop where
  | b1z : NatPred (.b1 .z) .z
  | b10 (n : MM0Nat) : NatPred (.b1 (.b0 n)) (.b0 (.b0 n))
  | b11 (n : MM0Nat) : NatPred (.b1 (.b1 n)) (.b0 (.b1 n))
  | b0 {n m : MM0Nat} : NatPred n m → NatPred (.b0 n) (.b1 m)

theorem natPred_functional {a r1 r2 : MM0Nat} (h1 : NatPred a r1) (h2 : NatPred a r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | b1z => cases h2; rfl
  | b10 n => cases h2; rfl
  | b11 n => cases h2; rfl
  | b0 _ ih => cases h2 with | b0 h2' => rw [ih h2']

theorem natPred_zero_none (r : MM0Nat) : ¬ NatPred .z r := by
  intro h; cases h

theorem natPred_ofNat_pos {a : Nat} (hp : a > 0) :
    NatPred (MM0Nat.ofNat a) (MM0Nat.ofNat (a - 1)) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha1 : a = 1
    · subst ha1
      have h1 : MM0Nat.ofNat 1 = .b1 .z := by
        rw [MM0Nat.ofNat_odd (n := 1) (by omega), MM0Nat.ofNat_zero]
      rw [h1, MM0Nat.ofNat_zero]
      exact .b1z
    · by_cases he : a % 2 = 0
      · have hl := MM0Nat.ofNat_even (n := a) (by omega) he
        have hr := MM0Nat.ofNat_odd (n := a - 1) (by omega)
        have hdiv : (a - 1) / 2 = a / 2 - 1 := by omega
        rw [hl, hr, hdiv]
        exact .b0 (ih (a / 2) (by omega) (by omega))
      · have ho : a % 2 = 1 := by omega
        have hl := MM0Nat.ofNat_odd (n := a) ho
        have hr := MM0Nat.ofNat_even (n := a - 1) (by omega) (by omega)
        have hdiv : (a - 1) / 2 = a / 2 := by omega
        rw [hl, hr, hdiv]
        cases hhalf : MM0Nat.ofNat (a / 2) with
        | z => exact absurd hhalf (MM0Nat.ofNat_ne_z (by omega))
        | b0 k => exact .b10 k
        | b1 k => exact .b11 k

theorem natPred_iff (a : Nat) (r : MM0Nat) :
    NatPred (MM0Nat.ofNat a) r ↔ a > 0 ∧ r = MM0Nat.ofNat (a - 1) := by
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha; rw [MM0Nat.ofNat_zero] at h; exact absurd h (natPred_zero_none r)
    · have hp : a > 0 := by omega
      exact ⟨hp, natPred_functional h (natPred_ofNat_pos hp)⟩
  · rintro ⟨hp, rfl⟩
    exact natPred_ofNat_pos hp

/- Rules `nat-add-*` and `nat-addc-*` of `MM0Kernel.module`. -/
mutual
inductive NatAdd : MM0Nat → MM0Nat → MM0Nat → Prop where
  | z0 (b : MM0Nat) : NatAdd .z b b
  | b0z (a : MM0Nat) : NatAdd (.b0 a) .z (.b0 a)
  | b1z (a : MM0Nat) : NatAdd (.b1 a) .z (.b1 a)
  | b00 {a b s : MM0Nat} : NatAdd a b s → NatAdd (.b0 a) (.b0 b) (.b0 s)
  | b01 {a b s : MM0Nat} : NatAdd a b s → NatAdd (.b0 a) (.b1 b) (.b1 s)
  | b10 {a b s : MM0Nat} : NatAdd a b s → NatAdd (.b1 a) (.b0 b) (.b1 s)
  | b11 {a b s : MM0Nat} : NatAddC a b s → NatAdd (.b1 a) (.b1 b) (.b0 s)

inductive NatAddC : MM0Nat → MM0Nat → MM0Nat → Prop where
  | cz0 {b s : MM0Nat} : NatInc b s → NatAddC .z b s
  | cb0z (a : MM0Nat) : NatAddC (.b0 a) .z (.b1 a)
  | cb1z {a s : MM0Nat} : NatInc a s → NatAddC (.b1 a) .z (.b0 s)
  | cb00 {a b s : MM0Nat} : NatAdd a b s → NatAddC (.b0 a) (.b0 b) (.b1 s)
  | cb01 {a b s : MM0Nat} : NatAddC a b s → NatAddC (.b0 a) (.b1 b) (.b0 s)
  | cb10 {a b s : MM0Nat} : NatAddC a b s → NatAddC (.b1 a) (.b0 b) (.b0 s)
  | cb11 {a b s : MM0Nat} : NatAddC a b s → NatAddC (.b1 a) (.b1 b) (.b1 s)
end

theorem natAdd_functional {a b r1 r2 : MM0Nat} (h1 : NatAdd a b r1) (h2 : NatAdd a b r2) :
    r1 = r2 := by
  induction h1 using NatAdd.rec
      (motive_2 := fun x y s1 _ => ∀ s2, NatAddC x y s2 → s1 = s2) generalizing r2 with
  | z0 => cases h2; rfl
  | b0z => cases h2; rfl
  | b1z => cases h2; rfl
  | b00 _ ih => cases h2 with | b00 hb => rw [ih hb]
  | b01 _ ih => cases h2 with | b01 hb => rw [ih hb]
  | b10 _ ih => cases h2 with | b10 hb => rw [ih hb]
  | b11 _ ih => cases h2 with | b11 hb => rw [ih _ hb]
  | cz0 hi => rename_i s2 hc; cases hc with | cz0 hi2 => exact natInc_functional hi hi2
  | cb0z => rename_i s2 hc; cases hc; rfl
  | cb1z hi => rename_i s2 hc; cases hc with | cb1z hi2 => rw [natInc_functional hi hi2]
  | cb00 _ ih => rename_i s2 hc; cases hc with | cb00 ha => rw [ih ha]
  | cb01 _ ih => rename_i s2 hc; cases hc with | cb01 ha => rw [ih _ ha]
  | cb10 _ ih => rename_i s2 hc; cases hc with | cb10 ha => rw [ih _ ha]
  | cb11 _ ih => rename_i s2 hc; cases hc with | cb11 ha => rw [ih _ ha]

private theorem natAdd_and_addC_ofNat (s : Nat) :
    ∀ a b : Nat, a + b ≤ s →
      NatAdd (MM0Nat.ofNat a) (MM0Nat.ofNat b) (MM0Nat.ofNat (a + b)) ∧
      NatAddC (MM0Nat.ofNat a) (MM0Nat.ofNat b) (MM0Nat.ofNat (a + b + 1)) := by
  induction s with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    refine ⟨?_, ?_⟩
    · simp only [Nat.add_zero, MM0Nat.ofNat_zero]; exact .z0 .z
    · simpa [MM0Nat.ofNat_zero] using NatAddC.cz0 (natInc_ofNat 0)
  | succ s ih =>
    intro a b hle
    by_cases ha : a = 0
    · subst ha
      refine ⟨by simpa [MM0Nat.ofNat_zero] using NatAdd.z0 (MM0Nat.ofNat b), ?_⟩
      simpa [MM0Nat.ofNat_zero] using NatAddC.cz0 (natInc_ofNat b)
    · by_cases hb : b = 0
      · subst hb
        by_cases hae : a % 2 = 0
        · have hla := MM0Nat.ofNat_even (n := a) ha hae
          have hrc := MM0Nat.ofNat_odd (n := a + 1) (by omega)
          have hdiv : (a + 1) / 2 = a / 2 := by omega
          refine ⟨?_, ?_⟩
          · rw [Nat.add_zero, hla, MM0Nat.ofNat_zero]; exact .b0z _
          · rw [Nat.add_zero, hla, MM0Nat.ofNat_zero, hrc, hdiv]; exact .cb0z _
        · have hao : a % 2 = 1 := by omega
          have hla := MM0Nat.ofNat_odd (n := a) hao
          have hrc := MM0Nat.ofNat_even (n := a + 1) (by omega) (by omega)
          have hdiv : (a + 1) / 2 = a / 2 + 1 := by omega
          refine ⟨?_, ?_⟩
          · rw [Nat.add_zero, hla, MM0Nat.ofNat_zero]; exact .b1z _
          · rw [Nat.add_zero, hla, MM0Nat.ofNat_zero, hrc, hdiv]; exact .cb1z (natInc_ofNat (a / 2))
      · have hsub : a / 2 + b / 2 ≤ s := by omega
        obtain ⟨ihAdd, ihAddC⟩ := ih (a / 2) (b / 2) hsub
        by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0
        · have hla := MM0Nat.ofNat_even (n := a) ha hae
          have hlb := MM0Nat.ofNat_even (n := b) hb hbe
          have hr1 := MM0Nat.ofNat_even (n := a + b) (by omega) (by omega)
          have hr2 := MM0Nat.ofNat_odd (n := a + b + 1) (by omega)
          have hd1 : (a + b) / 2 = a / 2 + b / 2 := by omega
          have hd2 : (a + b + 1) / 2 = a / 2 + b / 2 := by omega
          refine ⟨?_, ?_⟩
          · rw [hla, hlb, hr1, hd1]; exact .b00 ihAdd
          · rw [hla, hlb, hr2, hd2]; exact .cb00 ihAdd
        · have hbo : b % 2 = 1 := by omega
          have hla := MM0Nat.ofNat_even (n := a) ha hae
          have hlb := MM0Nat.ofNat_odd (n := b) hbo
          have hr1 := MM0Nat.ofNat_odd (n := a + b) (by omega)
          have hr2 := MM0Nat.ofNat_even (n := a + b + 1) (by omega) (by omega)
          have hd1 : (a + b) / 2 = a / 2 + b / 2 := by omega
          have hd2 : (a + b + 1) / 2 = a / 2 + b / 2 + 1 := by omega
          refine ⟨?_, ?_⟩
          · rw [hla, hlb, hr1, hd1]; exact .b01 ihAdd
          · rw [hla, hlb, hr2, hd2]; exact .cb01 ihAddC
        · have hao : a % 2 = 1 := by omega
          have hla := MM0Nat.ofNat_odd (n := a) hao
          have hlb := MM0Nat.ofNat_even (n := b) hb hbe
          have hr1 := MM0Nat.ofNat_odd (n := a + b) (by omega)
          have hr2 := MM0Nat.ofNat_even (n := a + b + 1) (by omega) (by omega)
          have hd1 : (a + b) / 2 = a / 2 + b / 2 := by omega
          have hd2 : (a + b + 1) / 2 = a / 2 + b / 2 + 1 := by omega
          refine ⟨?_, ?_⟩
          · rw [hla, hlb, hr1, hd1]; exact .b10 ihAdd
          · rw [hla, hlb, hr2, hd2]; exact .cb10 ihAddC
        · have hao : a % 2 = 1 := by omega
          have hbo : b % 2 = 1 := by omega
          have hla := MM0Nat.ofNat_odd (n := a) hao
          have hlb := MM0Nat.ofNat_odd (n := b) hbo
          have hr1 := MM0Nat.ofNat_even (n := a + b) (by omega) (by omega)
          have hr2 := MM0Nat.ofNat_odd (n := a + b + 1) (by omega)
          have hd1 : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
          have hd2 : (a + b + 1) / 2 = a / 2 + b / 2 + 1 := by omega
          refine ⟨?_, ?_⟩
          · rw [hla, hlb, hr1, hd1]; exact .b11 ihAddC
          · rw [hla, hlb, hr2, hd2]; exact .cb11 ihAddC

theorem natAdd_iff (a b : Nat) (r : MM0Nat) :
    NatAdd (MM0Nat.ofNat a) (MM0Nat.ofNat b) r ↔ r = MM0Nat.ofNat (a + b) :=
  let h0 := (natAdd_and_addC_ofNat (a + b) a b (Nat.le_refl _)).1
  ⟨fun h => natAdd_functional h h0, fun h => h ▸ h0⟩

/-- Rules `nat-cmp-*`, `nat-eq`, `nat-lt` of `MM0Kernel.module`. -/
inductive NatCmpGo : MM0Nat → MM0Nat → MCmp → MCmp → Prop where
  | zz (tie : MCmp) : NatCmpGo .z .z tie tie
  | z0 (b : MM0Nat) (tie : MCmp) : NatCmpGo .z (.b0 b) tie .lt
  | z1 (b : MM0Nat) (tie : MCmp) : NatCmpGo .z (.b1 b) tie .lt
  | b0z (a : MM0Nat) (tie : MCmp) : NatCmpGo (.b0 a) .z tie .gt
  | b1z (a : MM0Nat) (tie : MCmp) : NatCmpGo (.b1 a) .z tie .gt
  | b00 {a b : MM0Nat} {tie r : MCmp} : NatCmpGo a b tie r → NatCmpGo (.b0 a) (.b0 b) tie r
  | b11 {a b : MM0Nat} {tie r : MCmp} : NatCmpGo a b tie r → NatCmpGo (.b1 a) (.b1 b) tie r
  | b01 {a b : MM0Nat} {tie r : MCmp} : NatCmpGo a b .lt r → NatCmpGo (.b0 a) (.b1 b) tie r
  | b10 {a b : MM0Nat} {tie r : MCmp} : NatCmpGo a b .gt r → NatCmpGo (.b1 a) (.b0 b) tie r

inductive NatCmp : MM0Nat → MM0Nat → MCmp → Prop where
  | go {a b : MM0Nat} {r : MCmp} : NatCmpGo a b .eq r → NatCmp a b r

inductive NatEq : MM0Nat → MM0Nat → MBool → Prop where
  | mk {a b : MM0Nat} {c : MCmp} : NatCmp a b c → NatEq a b (cmpIsEq c)

inductive NatLt : MM0Nat → MM0Nat → MBool → Prop where
  | mk {a b : MM0Nat} {c : MCmp} : NatCmp a b c → NatLt a b (cmpIsLt c)

theorem natCmpGo_functional {a b : MM0Nat} {tie r1 r2 : MCmp}
    (h1 : NatCmpGo a b tie r1) (h2 : NatCmpGo a b tie r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | zz => cases h2; rfl
  | z0 => cases h2; rfl
  | z1 => cases h2; rfl
  | b0z => cases h2; rfl
  | b1z => cases h2; rfl
  | b00 _ ih => cases h2 with | b00 h2' => exact ih h2'
  | b11 _ ih => cases h2 with | b11 h2' => exact ih h2'
  | b01 _ ih => cases h2 with | b01 h2' => exact ih h2'
  | b10 _ ih => cases h2 with | b10 h2' => exact ih h2'

private def cmpWithTie (a b : Nat) (tie : MCmp) : MCmp :=
  if a < b then .lt else if a = b then tie else .gt

private theorem natCmpGo_ofNat (s : Nat) :
    ∀ a b : Nat, a + b ≤ s → ∀ tie : MCmp,
      NatCmpGo (MM0Nat.ofNat a) (MM0Nat.ofNat b) tie (cmpWithTie a b tie) := by
  induction s with
  | zero =>
    intro a b hle tie
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [MM0Nat.ofNat_zero, cmpWithTie]; exact .zz tie
  | succ s ih =>
    intro a b hle tie
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; simp [MM0Nat.ofNat_zero, cmpWithTie]; exact .zz tie
      · have hlt : cmpWithTie 0 b tie = .lt := by unfold cmpWithTie; split_ifs <;> first | rfl | omega
        rw [MM0Nat.ofNat_zero, hlt]
        by_cases hbe : b % 2 = 0
        · rw [MM0Nat.ofNat_even (n := b) hb hbe]; exact .z0 _ _
        · rw [MM0Nat.ofNat_odd (n := b) (by omega)]; exact .z1 _ _
    · by_cases hb : b = 0
      · subst hb
        have hgt : cmpWithTie a 0 tie = .gt := by unfold cmpWithTie; split_ifs <;> first | rfl | omega
        rw [MM0Nat.ofNat_zero, hgt]
        by_cases hae : a % 2 = 0
        · rw [MM0Nat.ofNat_even (n := a) ha hae]; exact .b0z _ _
        · rw [MM0Nat.ofNat_odd (n := a) (by omega)]; exact .b1z _ _
      · have hsub : a / 2 + b / 2 ≤ s := by omega
        by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0
        · have hla := MM0Nat.ofNat_even (n := a) ha hae
          have hlb := MM0Nat.ofNat_even (n := b) hb hbe
          have hEq : cmpWithTie a b tie = cmpWithTie (a / 2) (b / 2) tie := by
            unfold cmpWithTie; split_ifs <;> first | rfl | omega
          rw [hla, hlb, hEq]; exact .b00 (ih (a / 2) (b / 2) hsub tie)
        · have hbo : b % 2 = 1 := by omega
          have hla := MM0Nat.ofNat_even (n := a) ha hae
          have hlb := MM0Nat.ofNat_odd (n := b) hbo
          have hEq : cmpWithTie a b tie = cmpWithTie (a / 2) (b / 2) .lt := by
            unfold cmpWithTie; split_ifs <;> first | rfl | omega
          rw [hla, hlb, hEq]; exact .b01 (ih (a / 2) (b / 2) hsub .lt)
        · have hao : a % 2 = 1 := by omega
          have hla := MM0Nat.ofNat_odd (n := a) hao
          have hlb := MM0Nat.ofNat_even (n := b) hb hbe
          have hEq : cmpWithTie a b tie = cmpWithTie (a / 2) (b / 2) .gt := by
            unfold cmpWithTie; split_ifs <;> first | rfl | omega
          rw [hla, hlb, hEq]; exact .b10 (ih (a / 2) (b / 2) hsub .gt)
        · have hao : a % 2 = 1 := by omega
          have hbo : b % 2 = 1 := by omega
          have hla := MM0Nat.ofNat_odd (n := a) hao
          have hlb := MM0Nat.ofNat_odd (n := b) hbo
          have hEq : cmpWithTie a b tie = cmpWithTie (a / 2) (b / 2) tie := by
            unfold cmpWithTie; split_ifs <;> first | rfl | omega
          rw [hla, hlb, hEq]; exact .b11 (ih (a / 2) (b / 2) hsub tie)

theorem natCmp_iff (a b : Nat) (r : MCmp) :
    NatCmp (MM0Nat.ofNat a) (MM0Nat.ofNat b) r ↔ r = cmpOfNat a b := by
  have h0 : NatCmpGo (MM0Nat.ofNat a) (MM0Nat.ofNat b) .eq (cmpOfNat a b) := by
    simpa [cmpWithTie, cmpOfNat] using natCmpGo_ofNat (a + b) a b (Nat.le_refl _) .eq
  constructor
  · intro h; cases h with | go hg => exact natCmpGo_functional hg h0
  · intro h; subst h; exact .go h0

theorem natEq_iff (a b : Nat) (r : MBool) :
    NatEq (MM0Nat.ofNat a) (MM0Nat.ofNat b) r ↔ r = MBool.ofBool (decide (a = b)) := by
  have heq : cmpIsEq (cmpOfNat a b) = MBool.ofBool (decide (a = b)) := by
    unfold cmpOfNat cmpIsEq MBool.ofBool
    by_cases hlt : a < b
    · have hne : a ≠ b := by omega
      simp [hlt, hne]
    · by_cases he : a = b <;> simp [hlt, he]
  constructor
  · intro h
    cases h with
    | mk hc =>
      rw [(natCmp_iff a b _).mp hc, heq]
  · intro h; subst h
    rw [← heq]
    exact .mk ((natCmp_iff a b _).mpr rfl)

theorem natLt_iff (a b : Nat) (r : MBool) :
    NatLt (MM0Nat.ofNat a) (MM0Nat.ofNat b) r ↔ r = MBool.ofBool (decide (a < b)) := by
  have heq : cmpIsLt (cmpOfNat a b) = MBool.ofBool (decide (a < b)) := by
    unfold cmpOfNat cmpIsLt MBool.ofBool
    by_cases hlt : a < b
    · simp [hlt]
    · by_cases he : a = b <;> simp [hlt, he]
  constructor
  · intro h
    cases h with
    | mk hc =>
      rw [(natCmp_iff a b _).mp hc, heq]
  · intro h; subst h
    rw [← heq]
    exact .mk ((natCmp_iff a b _).mpr rfl)

/-! ## Section 2: Canonical LSB-First Bitsets (`DepSet`) and `rc_bignat` Bitwise Ops -/

inductive DBit where
  | b0
  | b1
  deriving DecidableEq, Repr

def DBit.val : DBit → Nat
  | .b0 => 0
  | .b1 => 1

inductive DepSet where
  | z
  | bit (b : DBit) (rest : DepSet)
  deriving DecidableEq, Repr

def DepSet.toNat : DepSet → Nat
  | .z => 0
  | .bit b rest => 2 * rest.toNat + b.val

def DepSet.ofNat (n : Nat) : DepSet :=
  if h : n = 0 then .z
  else .bit (if n % 2 = 0 then .b0 else .b1) (DepSet.ofNat (n / 2))
termination_by n
decreasing_by omega

theorem DepSet.ofNat_zero : DepSet.ofNat 0 = .z := by
  rw [DepSet.ofNat]; simp

theorem DepSet.ofNat_pos {n : Nat} (hn : n ≠ 0) :
    DepSet.ofNat n = .bit (if n % 2 = 0 then .b0 else .b1) (DepSet.ofNat (n / 2)) := by
  rw [DepSet.ofNat]; simp [hn]

@[simp] theorem DepSet.toNat_ofNat (n : Nat) : (DepSet.ofNat n).toNat = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [ofNat_zero, toNat]
    · rw [ofNat_pos hn, toNat, ih (n / 2) (by omega)]
      by_cases he : n % 2 = 0 <;> simp [he, DBit.val] <;> omega

theorem DepSet.ofNat_injective {a b : Nat} (h : DepSet.ofNat a = DepSet.ofNat b) : a = b := by
  have := congrArg DepSet.toNat h
  simpa using this

/-- Bitwise set difference (`a & ~b`) over arbitrary-precision `Nat`, matching `rc_bn_andnot`. -/
def natAndnot (a b : Nat) : Nat :=
  Nat.bitwise (fun x y => x && !y) a b

theorem testBit_natAndnot (a b i : Nat) :
    (natAndnot a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold natAndnot
  rw [Nat.testBit_bitwise (by decide)]

theorem natAndnot_zero_left (b : Nat) : natAndnot 0 b = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp [testBit_natAndnot]

theorem natAndnot_zero_right (a : Nat) : natAndnot a 0 = a := by
  apply Nat.eq_of_testBit_eq; intro i; simp [testBit_natAndnot]

theorem natAndnot_div2 (a b : Nat) :
    natAndnot a b / 2 = natAndnot (a / 2) (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two, testBit_natAndnot, testBit_natAndnot,
      Nat.testBit_div_two, Nat.testBit_div_two]

private theorem mod2_of_testBit0 {n : Nat} {b : Bool} (h : n.testBit 0 = b) :
    n % 2 = if b then 1 else 0 := by
  have h0 : n.testBit 0 = decide (n % 2 = 1) := Nat.testBit_zero n
  rw [h0] at h
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by decide)
  cases b
  · have hne : n % 2 ≠ 1 := by intro he; simp [he] at h
    simp; omega
  · have he : n % 2 = 1 := by simpa using h
    simp [he]

theorem natAndnot_mod2 (a b : Nat) :
    natAndnot a b % 2 = if a % 2 = 1 ∧ b % 2 = 0 then 1 else 0 := by
  have ht := mod2_of_testBit0 (testBit_natAndnot a b 0)
  rw [ht, Nat.testBit_zero, Nat.testBit_zero]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 0
  · simp [ha, hb]
  · have hb1 : b % 2 = 1 := by omega
    simp [ha, hb1]
  · simp [ha, hb]
  · simp [ha, hb]

theorem natOr_div2 (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_or]

theorem natAnd_div2 (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_and]

theorem natOr_mod2 (a b : Nat) :
    (a ||| b) % 2 = if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0 := by
  have ht := mod2_of_testBit0 (Nat.testBit_or a b 0)
  rw [ht, Nat.testBit_zero, Nat.testBit_zero]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb]

theorem natAnd_mod2 (a b : Nat) :
    (a &&& b) % 2 = if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0 := by
  have ht := mod2_of_testBit0 (Nat.testBit_and a b 0)
  rw [ht, Nat.testBit_zero, Nat.testBit_zero]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb]

/-- Rules `ds-push-*` of `MM0Kernel.module`. -/
inductive DsPush : DBit → DepSet → DepSet → Prop where
  | b0z : DsPush .b0 .z .z
  | b1z : DsPush .b1 .z (.bit .b1 .z)
  | more (b c : DBit) (d : DepSet) : DsPush b (.bit c d) (.bit b (.bit c d))

theorem dsPush_functional {b : DBit} {d r1 r2 : DepSet}
    (h1 : DsPush b d r1) (h2 : DsPush b d r2) : r1 = r2 := by
  cases h1 <;> cases h2 <;> rfl

theorem dsPush_ofNat (b : DBit) (n : Nat) :
    DsPush b (DepSet.ofNat n) (DepSet.ofNat (2 * n + b.val)) := by
  by_cases hn : n = 0
  · subst hn
    cases b with
    | b0 => simp [DBit.val, DepSet.ofNat_zero]; exact .b0z
    | b1 =>
      have h1 : DepSet.ofNat 1 = .bit .b1 .z := by
        rw [DepSet.ofNat_pos (n := 1) (by omega)]; simp [DepSet.ofNat_zero]
      simp only [DBit.val, Nat.mul_zero, Nat.zero_add, DepSet.ofNat_zero, h1]
      exact .b1z
  · have hpos : 2 * n + b.val ≠ 0 := by cases b <;> dsimp [DBit.val] <;> omega
    have hdiv : (2 * n + b.val) / 2 = n := by cases b <;> dsimp [DBit.val] <;> omega
    have hr := DepSet.ofNat_pos (n := 2 * n + b.val) hpos
    rw [hdiv] at hr
    have hl := DepSet.ofNat_pos (n := n) hn
    rw [hr, hl]
    cases b with
    | b0 =>
      have hmod : (2 * n + DBit.b0.val) % 2 = 0 := by simp [DBit.val]
      simp only [hmod, ↓reduceIte]
      exact .more .b0 _ _
    | b1 =>
      have hmod : (2 * n + DBit.b1.val) % 2 ≠ 0 := by simp [DBit.val]
      simp only [hmod, ↓reduceIte]
      exact .more .b1 _ _

/-- Binding theorem for `(block "bitset push" "ds.push" (nat-push-bit) ...)`. -/
theorem dsPush_binding (b : DBit) (n : Nat) (r : DepSet) :
    DsPush b (DepSet.ofNat n) r ↔ r = DepSet.ofNat (2 * n + b.val) :=
  ⟨fun h => dsPush_functional h (dsPush_ofNat b n), fun h => h ▸ dsPush_ofNat b n⟩

/-- Rules `bit-or-*`, `bit-and-*`, `bit-andnot-*` of `MM0Kernel.module`. -/
def bitOrFn : DBit → DBit → DBit
  | .b0, .b0 => .b0
  | _, _ => .b1

def bitAndFn : DBit → DBit → DBit
  | .b1, .b1 => .b1
  | _, _ => .b0

def bitAndnotFn : DBit → DBit → DBit
  | .b1, .b0 => .b1
  | _, _ => .b0

/-- Rules `ds-or-*`, `ds-and-*`, `ds-andnot-*`, `ds-eq-*` of `MM0Kernel.module`. -/
inductive DsOr : DepSet → DepSet → DepSet → Prop where
  | zz : DsOr .z .z .z
  | zl (b : DBit) (d : DepSet) : DsOr .z (.bit b d) (.bit b d)
  | zr (b : DBit) (d : DepSet) : DsOr (.bit b d) .z (.bit b d)
  | more {b c : DBit} {n m rm r : DepSet} :
      DsOr n m rm → DsPush (bitOrFn b c) rm r → DsOr (.bit b n) (.bit c m) r

inductive DsAnd : DepSet → DepSet → DepSet → Prop where
  | z0 (b : DepSet) : DsAnd .z b .z
  | b0z (b : DBit) (n : DepSet) : DsAnd (.bit b n) .z .z
  | more {b c : DBit} {n m rm r : DepSet} :
      DsAnd n m rm → DsPush (bitAndFn b c) rm r → DsAnd (.bit b n) (.bit c m) r

inductive DsAndnot : DepSet → DepSet → DepSet → Prop where
  | z0 (b : DepSet) : DsAndnot .z b .z
  | b0z (b : DBit) (n : DepSet) : DsAndnot (.bit b n) .z (.bit b n)
  | more {b c : DBit} {n m rm r : DepSet} :
      DsAndnot n m rm → DsPush (bitAndnotFn b c) rm r → DsAndnot (.bit b n) (.bit c m) r

inductive DsEq : DepSet → DepSet → MBool → Prop where
  | zz : DsEq .z .z .t
  | zl (b : DBit) (d : DepSet) : DsEq .z (.bit b d) .f
  | zr (b : DBit) (d : DepSet) : DsEq (.bit b d) .z .f
  | b00 {n m : DepSet} {r : MBool} : DsEq n m r → DsEq (.bit .b0 n) (.bit .b0 m) r
  | b11 {n m : DepSet} {r : MBool} : DsEq n m r → DsEq (.bit .b1 n) (.bit .b1 m) r
  | b01 (n m : DepSet) : DsEq (.bit .b0 n) (.bit .b1 m) .f
  | b10 (n m : DepSet) : DsEq (.bit .b1 n) (.bit .b0 m) .f

theorem dsOr_functional {a b r1 r2 : DepSet} (h1 : DsOr a b r1) (h2 : DsOr a b r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | zz => cases h2; rfl
  | zl => cases h2; rfl
  | zr => cases h2; rfl
  | more _ hp1 ih =>
    cases h2 with
    | more h2' hp2 =>
      rw [ih h2'] at hp1
      exact dsPush_functional hp1 hp2

theorem dsAnd_functional {a b r1 r2 : DepSet} (h1 : DsAnd a b r1) (h2 : DsAnd a b r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | z0 => cases h2; rfl
  | b0z => cases h2; rfl
  | more _ hp1 ih =>
    cases h2 with
    | more h2' hp2 =>
      rw [ih h2'] at hp1
      exact dsPush_functional hp1 hp2

theorem dsAndnot_functional {a b r1 r2 : DepSet}
    (h1 : DsAndnot a b r1) (h2 : DsAndnot a b r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | z0 => cases h2; rfl
  | b0z => cases h2; rfl
  | more _ hp1 ih =>
    cases h2 with
    | more h2' hp2 =>
      rw [ih h2'] at hp1
      exact dsPush_functional hp1 hp2

private theorem dsOr_ofNat (s : Nat) :
    ∀ a b : Nat, a + b ≤ s → DsOr (DepSet.ofNat a) (DepSet.ofNat b) (DepSet.ofNat (a ||| b)) := by
  induction s with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [DepSet.ofNat_zero]; exact .zz
  | succ s ih =>
    intro a b hle
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; simp [DepSet.ofNat_zero]; exact .zz
      · rw [DepSet.ofNat_zero, Nat.zero_or, DepSet.ofNat_pos (n := b) hb]; exact .zl _ _
    · by_cases hb : b = 0
      · subst hb; rw [DepSet.ofNat_zero, Nat.or_zero, DepSet.ofNat_pos (n := a) ha]; exact .zr _ _
      · have hla := DepSet.ofNat_pos (n := a) ha
        have hlb := DepSet.ofNat_pos (n := b) hb
        rw [hla, hlb]
        have hrec := ih (a / 2) (b / 2) (by omega)
        have hpush := dsPush_ofNat
          (bitOrFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1))
          ((a / 2) ||| (b / 2))
        have hval : 2 * ((a / 2) ||| (b / 2)) +
            (bitOrFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1)).val =
            a ||| b := by
          have hd := natOr_div2 a b
          have hm := natOr_mod2 a b
          have hbit : (bitOrFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1)).val =
              (a ||| b) % 2 := by
            rw [hm]
            by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0 <;>
              simp [hae, hbe, bitOrFn, DBit.val]
          rw [← hd, hbit]
          exact Nat.div_add_mod (a ||| b) 2
        rw [hval] at hpush
        exact .more hrec hpush

/-- Binding theorem for `(block "bitset or" "ds.or" (nat-or) ...)`. -/
theorem dsOr_binding (a b : Nat) (r : DepSet) :
    DsOr (DepSet.ofNat a) (DepSet.ofNat b) r ↔ r = DepSet.ofNat (a ||| b) :=
  let h0 := dsOr_ofNat (a + b) a b (Nat.le_refl _)
  ⟨fun h => dsOr_functional h h0, fun h => h ▸ h0⟩

private theorem dsAnd_ofNat (s : Nat) :
    ∀ a b : Nat, a + b ≤ s → DsAnd (DepSet.ofNat a) (DepSet.ofNat b) (DepSet.ofNat (a &&& b)) := by
  induction s with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [DepSet.ofNat_zero]; exact .z0 .z
  | succ s ih =>
    intro a b hle
    by_cases ha : a = 0
    · subst ha; simp [DepSet.ofNat_zero]; exact .z0 _
    · by_cases hb : b = 0
      · subst hb
        rw [Nat.and_zero, DepSet.ofNat_zero, DepSet.ofNat_pos (n := a) ha]
        exact .b0z _ _
      · have hla := DepSet.ofNat_pos (n := a) ha
        have hlb := DepSet.ofNat_pos (n := b) hb
        rw [hla, hlb]
        have hrec := ih (a / 2) (b / 2) (by omega)
        have hpush := dsPush_ofNat
          (bitAndFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1))
          ((a / 2) &&& (b / 2))
        have hval : 2 * ((a / 2) &&& (b / 2)) +
            (bitAndFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1)).val =
            a &&& b := by
          have hd := natAnd_div2 a b
          have hm := natAnd_mod2 a b
          have hbit : (bitAndFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1)).val =
              (a &&& b) % 2 := by
            rw [hm]
            by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0 <;>
              simp [hae, hbe, bitAndFn, DBit.val]
          rw [← hd, hbit]
          exact Nat.div_add_mod (a &&& b) 2
        rw [hval] at hpush
        exact .more hrec hpush

/-- Binding theorem for `(block "bitset and" "ds.and" (nat-and) ...)`. -/
theorem dsAnd_binding (a b : Nat) (r : DepSet) :
    DsAnd (DepSet.ofNat a) (DepSet.ofNat b) r ↔ r = DepSet.ofNat (a &&& b) :=
  let h0 := dsAnd_ofNat (a + b) a b (Nat.le_refl _)
  ⟨fun h => dsAnd_functional h h0, fun h => h ▸ h0⟩

private theorem dsAndnot_ofNat (s : Nat) :
    ∀ a b : Nat, a + b ≤ s →
      DsAndnot (DepSet.ofNat a) (DepSet.ofNat b) (DepSet.ofNat (natAndnot a b)) := by
  induction s with
  | zero =>
    intro a b hle
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [DepSet.ofNat_zero, natAndnot_zero_left]; exact .z0 .z
  | succ s ih =>
    intro a b hle
    by_cases ha : a = 0
    · subst ha; simp [DepSet.ofNat_zero, natAndnot_zero_left]; exact .z0 _
    · by_cases hb : b = 0
      · subst hb
        rw [natAndnot_zero_right, DepSet.ofNat_zero, DepSet.ofNat_pos (n := a) ha]
        exact .b0z _ _
      · have hla := DepSet.ofNat_pos (n := a) ha
        have hlb := DepSet.ofNat_pos (n := b) hb
        rw [hla, hlb]
        have hrec := ih (a / 2) (b / 2) (by omega)
        have hpush := dsPush_ofNat
          (bitAndnotFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1))
          (natAndnot (a / 2) (b / 2))
        have hval : 2 * natAndnot (a / 2) (b / 2) +
            (bitAndnotFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1)).val =
            natAndnot a b := by
          have hd := natAndnot_div2 a b
          have hm := natAndnot_mod2 a b
          have hbit : (bitAndnotFn (if a % 2 = 0 then .b0 else .b1) (if b % 2 = 0 then .b0 else .b1)).val =
              natAndnot a b % 2 := by
            rw [hm]
            by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0 <;>
              simp [hae, hbe, bitAndnotFn, DBit.val]
          rw [← hd, hbit]
          exact Nat.div_add_mod (natAndnot a b) 2
        rw [hval] at hpush
        exact .more hrec hpush

/-- Binding theorem for `(block "bitset andnot" "ds.andnot" (nat-andnot) ...)`. -/
theorem dsAndnot_binding (a b : Nat) (r : DepSet) :
    DsAndnot (DepSet.ofNat a) (DepSet.ofNat b) r ↔ r = DepSet.ofNat (natAndnot a b) :=
  let h0 := dsAndnot_ofNat (a + b) a b (Nat.le_refl _)
  ⟨fun h => dsAndnot_functional h h0, fun h => h ▸ h0⟩

theorem dsEq_iff (a b : DepSet) (r : MBool) :
    DsEq a b r ↔ r = MBool.ofBool (decide (a = b)) := by
  constructor
  · intro h
    induction h with
    | zz => rfl
    | zl => rfl
    | zr => rfl
    | @b00 n m _ _ ih =>
      rw [ih]; congr 1
      by_cases hnm : n = m <;> simp [hnm]
    | @b11 n m _ _ ih =>
      rw [ih]; congr 1
      by_cases hnm : n = m <;> simp [hnm]
    | b01 => rfl
    | b10 => rfl
  · intro h; subst h
    induction a generalizing b with
    | z =>
      cases b with
      | z => exact .zz
      | bit bt d => exact .zl bt d
    | bit ba na ih =>
      cases b with
      | z => exact .zr ba na
      | bit bb nb =>
        cases ba <;> cases bb
        · have heq : decide (DepSet.bit .b0 na = DepSet.bit .b0 nb) = decide (na = nb) := by
            by_cases hnm : na = nb <;> simp [hnm]
          rw [heq]; exact .b00 (ih nb)
        · exact .b01 na nb
        · exact .b10 na nb
        · have heq : decide (DepSet.bit .b1 na = DepSet.bit .b1 nb) = decide (na = nb) := by
            by_cases hnm : na = nb <;> simp [hnm]
          rw [heq]; exact .b11 (ih nb)

/-- Binding theorem for `(block "bitset equality" "ds.eq" (equal ...))`. -/
theorem dsEq_binding (a b : Nat) (r : MBool) :
    DsEq (DepSet.ofNat a) (DepSet.ofNat b) r ↔ r = MBool.ofBool (decide (a = b)) := by
  rw [dsEq_iff]
  have heq : decide (DepSet.ofNat a = DepSet.ofNat b) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · have hne : DepSet.ofNat a ≠ DepSet.ofNat b := fun hc => h (DepSet.ofNat_injective hc)
      simp [h, hne]
  rw [heq]

/-- Rules `ds-single-*`, `ds-mask-*`, `ds-is-zero-*`, `ds-below`. -/
def dsIsZeroFn : DepSet → MBool
  | .z => .t
  | .bit _ _ => .f

theorem dsIsZeroFn_ofNat (n : Nat) : dsIsZeroFn (DepSet.ofNat n) = MBool.ofBool (decide (n = 0)) := by
  by_cases hn : n = 0
  · subst hn; simp [DepSet.ofNat_zero, dsIsZeroFn, MBool.ofBool]
  · rw [DepSet.ofNat_pos (n := n) hn]; simp [dsIsZeroFn, MBool.ofBool, hn]

inductive DsSingle : MM0Nat → DepSet → Prop where
  | z : DsSingle .z (.bit .b1 .z)
  | b0 {k pk : MM0Nat} {d r : DepSet} :
      NatPred (.b0 k) pk → DsSingle pk d → DsPush .b0 d r → DsSingle (.b0 k) r
  | b1 {k pk : MM0Nat} {d r : DepSet} :
      NatPred (.b1 k) pk → DsSingle pk d → DsPush .b0 d r → DsSingle (.b1 k) r

theorem dsSingle_val (k : Nat) (r : DepSet) :
    DsSingle (MM0Nat.ofNat k) r ↔ r = DepSet.ofNat (2 ^ k) := by
  induction k generalizing r with
  | zero =>
    rw [MM0Nat.ofNat_zero]
    have h1 : DepSet.ofNat (2 ^ 0) = .bit .b1 .z := by
      rw [Nat.pow_zero, DepSet.ofNat_pos (n := 1) (by omega)]; simp [DepSet.ofNat_zero]
    rw [h1]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .z
  | succ k ih =>
    have hp : k + 1 > 0 := by omega
    have hpred := natPred_ofNat_pos hp
    have hpow : DepSet.ofNat (2 ^ (k + 1)) = DepSet.ofNat (2 * 2 ^ k + DBit.b0.val) := by
      congr 1; simp [DBit.val, Nat.pow_succ, Nat.mul_comm]
    by_cases he : (k + 1) % 2 = 0
    · have hof := MM0Nat.ofNat_even (n := k + 1) (by omega) he
      rw [hof] at hpred ⊢
      constructor
      · intro h
        cases h with
        | b0 hp' hs hp2 =>
          have hpk : _ = MM0Nat.ofNat k := natPred_functional hp' hpred
          subst hpk
          have hd := (ih _).mp hs
          subst hd
          rw [hpow]
          exact (dsPush_binding .b0 (2 ^ k) r).mp hp2
      · intro h; subst h
        rw [hpow]
        exact .b0 hpred ((ih _).mpr rfl) (dsPush_ofNat .b0 (2 ^ k))
    · have hof := MM0Nat.ofNat_odd (n := k + 1) (by omega)
      rw [hof] at hpred ⊢
      constructor
      · intro h
        cases h with
        | b1 hp' hs hp2 =>
          have hpk : _ = MM0Nat.ofNat k := natPred_functional hp' hpred
          subst hpk
          have hd := (ih _).mp hs
          subst hd
          rw [hpow]
          exact (dsPush_binding .b0 (2 ^ k) r).mp hp2
      · intro h; subst h
        rw [hpow]
        exact .b1 hpred ((ih _).mpr rfl) (dsPush_ofNat .b0 (2 ^ k))

inductive DsMask : MM0Nat → DepSet → Prop where
  | z : DsMask .z .z
  | b0 {k pk : MM0Nat} {d r : DepSet} :
      NatPred (.b0 k) pk → DsMask pk d → DsPush .b1 d r → DsMask (.b0 k) r
  | b1 {k pk : MM0Nat} {d r : DepSet} :
      NatPred (.b1 k) pk → DsMask pk d → DsPush .b1 d r → DsMask (.b1 k) r

theorem dsMask_val (k : Nat) (r : DepSet) :
    DsMask (MM0Nat.ofNat k) r ↔ r = DepSet.ofNat (2 ^ k - 1) := by
  induction k generalizing r with
  | zero =>
    rw [MM0Nat.ofNat_zero]
    have h0 : DepSet.ofNat (2 ^ 0 - 1) = .z := by simp [DepSet.ofNat_zero]
    rw [h0]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .z
  | succ k ih =>
    have hp : k + 1 > 0 := by omega
    have hpred := natPred_ofNat_pos hp
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + DBit.b1.val := by
      have hge : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by decide)
      simp [DBit.val, Nat.pow_succ]; omega
    by_cases he : (k + 1) % 2 = 0
    · have hof := MM0Nat.ofNat_even (n := k + 1) (by omega) he
      rw [hof] at hpred ⊢
      constructor
      · intro h
        cases h with
        | b0 hp' hs hp2 =>
          have hpk : _ = MM0Nat.ofNat k := natPred_functional hp' hpred
          subst hpk
          have hd := (ih _).mp hs
          subst hd
          rw [hpow]
          exact (dsPush_binding .b1 (2 ^ k - 1) r).mp hp2
      · intro h; subst h
        rw [hpow]
        exact .b0 hpred ((ih _).mpr rfl) (dsPush_ofNat .b1 (2 ^ k - 1))
    · have hof := MM0Nat.ofNat_odd (n := k + 1) (by omega)
      rw [hof] at hpred ⊢
      constructor
      · intro h
        cases h with
        | b1 hp' hs hp2 =>
          have hpk : _ = MM0Nat.ofNat k := natPred_functional hp' hpred
          subst hpk
          have hd := (ih _).mp hs
          subst hd
          rw [hpow]
          exact (dsPush_binding .b1 (2 ^ k - 1) r).mp hp2
      · intro h; subst h
        rw [hpow]
        exact .b1 hpred ((ih _).mpr rfl) (dsPush_ofNat .b1 (2 ^ k - 1))

theorem testBit_pow_sub_one (k i : Nat) :
    (2 ^ k - 1).testBit i = decide (i < k) :=
  Nat.testBit_two_pow_sub_one k i

theorem natAndnot_mask_zero_iff (d k : Nat) :
    natAndnot d (2 ^ k - 1) = 0 ↔ d < 2 ^ k := by
  constructor
  · intro h0
    by_contra hge
    have hle : 2 ^ k ≤ d := Nat.le_of_not_lt hge
    have hq : d / 2 ^ k > 0 := Nat.div_pos hle (Nat.two_pow_pos k)
    have hlog := Nat.testBit_log2 (by omega : d / 2 ^ k ≠ 0)
    have hbit : d.testBit (k + Nat.log2 (d / 2 ^ k)) = true := by
      rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
      exact hlog
    have hz := congrArg (fun x => x.testBit (k + Nat.log2 (d / 2 ^ k))) h0
    rw [testBit_natAndnot, testBit_pow_sub_one, hbit] at hz
    have hnotlt : ¬ (k + Nat.log2 (d / 2 ^ k) < k) := by omega
    simp [hnotlt] at hz
  · intro hlt
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_natAndnot, testBit_pow_sub_one, Nat.zero_testBit]
    by_cases hi : i < k
    · simp [hi]
    · have hge : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hd : d < 2 ^ i := Nat.lt_of_lt_of_le hlt hge
      rw [Nat.testBit_lt_two_pow hd]
      simp

inductive DsBelow : DepSet → MM0Nat → MBool → Prop where
  | mk {d m x : DepSet} {k : MM0Nat} :
      DsMask k m → DsAndnot d m x → DsBelow d k (dsIsZeroFn x)

/-- `ds.below(d, k)` checks exactly `d < 2 ^ k` (every set bit is strictly below `k`). -/
theorem dsBelow_iff (d k : Nat) (r : MBool) :
    DsBelow (DepSet.ofNat d) (MM0Nat.ofNat k) r ↔ r = MBool.ofBool (decide (d < 2 ^ k)) := by
  have heq : dsIsZeroFn (DepSet.ofNat (natAndnot d (2 ^ k - 1))) = MBool.ofBool (decide (d < 2 ^ k)) := by
    rw [dsIsZeroFn_ofNat]
    congr 1
    by_cases hlt : d < 2 ^ k
    · simp [hlt, (natAndnot_mask_zero_iff d k).mpr hlt]
    · have hne : natAndnot d (2 ^ k - 1) ≠ 0 := fun h0 => hlt ((natAndnot_mask_zero_iff d k).mp h0)
      simp [hlt, hne]
  constructor
  · intro h
    cases h with
    | mk hm ha =>
      have hmEq := (dsMask_val k _).mp hm
      subst hmEq
      have haEq := (dsAndnot_binding d (2 ^ k - 1) _).mp ha
      subst haEq
      exact heq
  · intro h; subst h
    rw [← heq]
    exact .mk ((dsMask_val k _).mpr rfl) ((dsAndnot_binding d (2 ^ k - 1) _).mpr rfl)

/-! ## Section 3: Radix `IdSet`, `Deps`, and `MbExpr` Allocation Identity -/

inductive IdSet where
  | nil
  | node (present : MBool) (l r : IdSet)
  deriving DecidableEq, Repr

inductive NsEq : IdSet → IdSet → MBool → Prop where
  | nn : NsEq .nil .nil .t
  | nc (b : MBool) (l r : IdSet) : NsEq .nil (.node b l r) .f
  | cn (b : MBool) (l r : IdSet) : NsEq (.node b l r) .nil .f
  | cc {b1 b2 x y z xy res : MBool} {l1 r1 l2 r2 : IdSet} :
      BoolEq b1 b2 x → NsEq l1 l2 y → NsEq r1 r2 z →
      BoolAnd x y xy → BoolAnd xy z res →
      NsEq (.node b1 l1 r1) (.node b2 l2 r2) res

theorem nsEq_iff (a b : IdSet) (r : MBool) :
    NsEq a b r ↔ r = MBool.ofBool (decide (a = b)) := by
  constructor
  · intro h
    induction h with
    | nn => rfl
    | nc => rfl
    | cn => rfl
    | @cc b1 b2 x y z xy res l1 r1 l2 r2 hb _ _ hxy hxyz ihl ihr =>
      have hx := (boolEq_iff b1 b2 x).mp hb
      have h1 := (boolAnd_iff x y xy).mp hxy
      have h2 := (boolAnd_iff xy z res).mp hxyz
      subst hx; subst ihl; subst ihr; subst h1; subst h2
      simp only [MBool.toBool_ofBool]
      congr 1
      by_cases hbb : b1 = b2 <;> by_cases hll : l1 = l2 <;> by_cases hrr : r1 = r2 <;>
        simp [hbb, hll, hrr]
  · intro h; subst h
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => exact .nn
      | node b0 l0 r0 => exact .nc b0 l0 r0
    | node b1 l1 r1 ihl ihr =>
      cases b with
      | nil => exact .cn b1 l1 r1
      | node b2 l2 r2 =>
        have hb : BoolEq b1 b2 (MBool.ofBool (decide (b1 = b2))) := (boolEq_iff b1 b2 _).mpr rfl
        have hl : NsEq l1 l2 (MBool.ofBool (decide (l1 = l2))) := ihl l2
        have hr : NsEq r1 r2 (MBool.ofBool (decide (r1 = r2))) := ihr r2
        have hxy : BoolAnd (MBool.ofBool (decide (b1 = b2))) (MBool.ofBool (decide (l1 = l2)))
            (MBool.ofBool (decide (b1 = b2) && decide (l1 = l2))) := by
          rw [boolAnd_iff]; simp
        have hxyz : BoolAnd (MBool.ofBool (decide (b1 = b2) && decide (l1 = l2)))
            (MBool.ofBool (decide (r1 = r2)))
            (MBool.ofBool ((decide (b1 = b2) && decide (l1 = l2)) && decide (r1 = r2))) := by
          rw [boolAnd_iff]; simp
        have heq : ((decide (b1 = b2) && decide (l1 = l2)) && decide (r1 = r2)) =
            decide (IdSet.node b1 l1 r1 = IdSet.node b2 l2 r2) := by
          by_cases hbb : b1 = b2 <;> by_cases hll : l1 = l2 <;> by_cases hrr : r1 = r2 <;>
            simp [hbb, hll, hrr]
        rw [← heq]
        exact .cc hb hl hr hxy hxyz

/-- Interning tree labels for `IdSet` and `Deps` in `RuleModuleInterning.Store`. -/
inductive MM0InternLabel where
  | nsNil
  | nsNode (present : MBool)
  | deps
  deriving DecidableEq, Repr, Inhabited

def encIdSet : IdSet → Tree MM0InternLabel
  | .nil => .node .nsNil []
  | .node b l r => .node (.nsNode b) [encIdSet l, encIdSet r]

theorem encIdSet_injective {a b : IdSet} (h : encIdSet a = encIdSet b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [encIdSet] at h; rfl
  | node b1 l1 r1 ihl ihr =>
    cases b with
    | nil => simp [encIdSet] at h
    | node b2 l2 r2 =>
      simp [encIdSet] at h
      rcases h with ⟨rfl, hl, hr⟩
      rw [ihl hl, ihr hr]

/-- Binding theorem for `(block "id set equality" "ns.eq" (equal ...))` over an interning store. -/
theorem nsEq_binding (st : Store MM0InternLabel) (hI : Interning st)
    (i j : Nat) (hi : i < st.length) (hj : j < st.length)
    (a b : IdSet)
    (ha : readback st i = encIdSet a)
    (hb : readback st j = encIdSet b) (r : MBool) :
    NsEq a b r ↔ r = MBool.ofBool (decide (i = j)) := by
  rw [nsEq_iff]
  have hij : i = j ↔ a = b := by
    rw [← interning_eq_iff hI hi hj, ha, hb]
    exact ⟨encIdSet_injective, congrArg encIdSet⟩
  have hdec : decide (a = b) = decide (i = j) := by
    by_cases h : i = j
    · simp [h, hij.mp h]
    · have hne : a ≠ b := fun hab => h (hij.mpr hab)
      simp [h, hne]
  rw [hdec]

structure Deps where
  axs : IdSet
  hs : IdSet
  deriving DecidableEq, Repr

inductive DepsEq : Deps → Deps → MBool → Prop where
  | mk {a1 a2 h1 h2 : IdSet} {ea eh r : MBool} :
      NsEq a1 a2 ea → NsEq h1 h2 eh → BoolAnd ea eh r →
      DepsEq ⟨a1, h1⟩ ⟨a2, h2⟩ r

theorem depsEq_iff (a b : Deps) (r : MBool) :
    DepsEq a b r ↔ r = MBool.ofBool (decide (a = b)) := by
  rcases a with ⟨a1, h1⟩; rcases b with ⟨a2, h2⟩
  constructor
  · intro h
    cases h with
    | mk hds hns hand =>
      have h1' := (nsEq_iff _ _ _).mp hds
      have h2' := (nsEq_iff _ _ _).mp hns
      have h3' := (boolAnd_iff _ _ _).mp hand
      subst h1'; subst h2'; subst h3'
      simp only [MBool.toBool_ofBool]
      congr 1
      by_cases ha : a1 = a2 <;> by_cases hh : h1 = h2 <;> simp [ha, hh]
  · intro h; subst h
    have hds : NsEq a1 a2 (MBool.ofBool (decide (a1 = a2))) := (nsEq_iff a1 a2 _).mpr rfl
    have hns : NsEq h1 h2 (MBool.ofBool (decide (h1 = h2))) := (nsEq_iff h1 h2 _).mpr rfl
    have hand : BoolAnd (MBool.ofBool (decide (a1 = a2))) (MBool.ofBool (decide (h1 = h2)))
        (MBool.ofBool (decide (a1 = a2) && decide (h1 = h2))) := by
      rw [boolAnd_iff]; simp
    have heq : (decide (a1 = a2) && decide (h1 = h2)) =
        decide (Deps.mk a1 h1 = Deps.mk a2 h2) := by
      by_cases ha : a1 = a2 <;> by_cases hh : h1 = h2 <;> simp [ha, hh]
    rw [← heq]
    exact .mk hds hns hand

def encDeps (d : Deps) : Tree MM0InternLabel :=
  .node .deps [encIdSet d.axs, encIdSet d.hs]

/-- Binding theorem for `(block "deps equality" "deps.eq" (equal ...))` over canonical host-viewed/interned `Deps`. -/
theorem depsEq_binding (st : Store MM0InternLabel) (hI : Interning st)
    (i j : Nat) (hi : i < st.length) (hj : j < st.length)
    (a1 a2 h1 h2 : IdSet)
    (ha : readback st i = encDeps ⟨a1, h1⟩)
    (hb : readback st j = encDeps ⟨a2, h2⟩) (r : MBool) :
    DepsEq ⟨a1, h1⟩ ⟨a2, h2⟩ r ↔ r = MBool.ofBool (decide (i = j)) := by
  rw [depsEq_iff]
  have hij : i = j ↔ Deps.mk a1 h1 = Deps.mk a2 h2 := by
    rw [← interning_eq_iff hI hi hj, ha, hb]
    simp only [encDeps, Tree.node.injEq, List.cons.injEq, and_true, true_and]
    constructor
    · rintro ⟨ha', hh'⟩; rw [encIdSet_injective ha', encIdSet_injective hh']
    · intro h
      exact ⟨congrArg encIdSet (congrArg Deps.axs h), congrArg encIdSet (congrArg Deps.hs h)⟩
  have hdec : decide (Deps.mk a1 h1 = Deps.mk a2 h2) = decide (i = j) := by
    by_cases h : i = j
    · simp [h, hij.mp h]
    · have hne : Deps.mk a1 h1 ≠ Deps.mk a2 h2 :=
        fun hab => h (hij.mpr hab)
      simp [h, hne]
  rw [hdec]

/-- Allocation-stamped MMB expressions (`mb.var` and `mb.app` in `MM0Kernel.module`). -/
inductive MbExpr where
  | var (alloc idx : Nat) (bound : Bool) (sort : Nat) (deps : Nat)
  | app (alloc term sort deps : Nat) (args : List MbExpr)

def MbExpr.allocId : MbExpr → Nat
  | .var al _ _ _ _ => al
  | .app al _ _ _ _ => al

/-- Invariant of the arena expression store: every slot `i` in the store carries `allocId = i`.
This models `Mm0Arena` where every `mb.var`/`mb.app` is allocated once with monotonic `na`. -/
def AllocStoreInv (store : List MbExpr) : Prop :=
  ∀ i (hi : i < store.length), (store[i]'hi).allocId = i

/-- Binding theorem for `(block "mb allocation identity" "mb.same" (equal ...))`:
for any two pointers `i, j` into an arena satisfying `AllocStoreInv`, pointer identity
(`i = j`) coincides with `nat.eq (mb.alloc (store[i])) (mb.alloc (store[j]))`. -/
theorem mbSame_binding (store : List MbExpr) (hInv : AllocStoreInv store)
    (i j : Nat) (hi : i < store.length) (hj : j < store.length) (r : MBool) :
    NatEq (MM0Nat.ofNat (store[i]'hi).allocId) (MM0Nat.ofNat (store[j]'hj).allocId) r ↔
      r = MBool.ofBool (decide (i = j)) := by
  rw [hInv i hi, hInv j hj]
  exact natEq_iff i j r

/-! ## Section 4: `MMBStream.module` Type-Word Bit-Splitting and `tagged-le2` (`MMBReadCmd5`) -/

/-- Exact bit-splitting of a 64-bit MMB type word in `MMBStream.module` (`ReadTypeWord`):
`bound` = bit 63, `sort` = bits 56..62, `reserved` = bit 55 (must be 0), `deps` = bits 0..54. -/
def readTypeWord (w : Nat) : Option (Bool × Nat × Nat) :=
  if (w / 2 ^ 55) % 2 ≠ 0 then none
  else some ((w / 2 ^ 63) % 2 == 1, (w / 2 ^ 56) % 128, w % 2 ^ 55)

/-- Convert a 55-bit dependency bitmask into `Finset Nat` matching `Decode.argType`. -/
def depsFinset55 (mask : Nat) : Finset Nat :=
  ((List.range 55).filter fun bit => (mask / 2 ^ bit) % 2 == 1).toFinset

theorem readTypeWord_spec (bytes : ByteArray) (at_ : Nat) :
    ((u64 bytes at_).bind readTypeWord).map (fun (b, s, d) =>
      ({ sort := s, bound := b, deps := depsFinset55 d } : ExprType)) =
    argAt bytes at_ := by
  unfold argAt argType readTypeWord depsFinset55
  cases hu : u64 bytes at_ with
  | none => rfl
  | some w =>
    simp only [Option.bind_some, bind]
    by_cases hres : w / 2 ^ 55 % 2 ≠ 0
    · simp [hres]
    · simp only [hres, ↓reduceIte, Option.map_some, pure]
      congr 1
      congr 1
      apply congrArg List.toFinset
      apply List.filter_congr
      intro bit hmem
      have hlt : bit < 55 := List.mem_range.mp hmem
      have hmod : (w % 2 ^ 55) / 2 ^ bit % 2 = w / 2 ^ bit % 2 := by
        have htb : (w % 2 ^ 55).testBit bit = w.testBit bit := by
          rw [Nat.testBit_mod_two_pow]; simp [hlt]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
        have hlt1 : w % 2 ^ 55 / 2 ^ bit % 2 < 2 := Nat.mod_lt _ (by decide)
        have hlt2 : w / 2 ^ bit % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : w % 2 ^ 55 / 2 ^ bit % 2 = 1 <;> by_cases h2 : w / 2 ^ bit % 2 = 1
        · simp [h1, h2]
        · simp_all
        · simp_all
        · omega
      simp [hmod]

/-- Outcome of `MMBReadCmd5` (`tagged-le2` with 5-byte read-ahead). -/
inductive MMBCmd5Res where
  | need
  | ok (op data : Nat) (rest : List UInt8)
  deriving DecidableEq, Repr

/-- Exact model of `MMBStream.module`'s `MMBReadCmd5` / `MMBReadCmdRaw` rules. -/
def readCmd5Rules (slice : List UInt8) : MMBCmd5Res :=
  if slice.length < 5 then .need
  else
    match slice with
    | h :: rest =>
      let b := h.toNat
      let op := b % 64
      match b / 64 with
      | 0 => .ok op 0 rest
      | 1 =>
        match rest with
        | d0 :: rest' => .ok op d0.toNat rest'
        | [] => .need
      | 2 =>
        match rest with
        | d0 :: d1 :: rest' => .ok op (d0.toNat + 256 * d1.toNat) rest'
        | _ => .need
      | _ =>
        match rest with
        | d0 :: d1 :: d2 :: d3 :: rest' =>
            .ok op (d0.toNat + 256 * (d1.toNat + 256 * (d2.toNat + 256 * d3.toNat))) rest'
        | _ => .need
    | [] => .need

/-- Model of the C component `(tagged-le2 "MMBCmd5OK" "MMBCmd5Need" 5)` in `emit_c.c`. -/
def cTaggedLe2 (minAhead : Nat) (slice : List UInt8) : MMBCmd5Res :=
  if slice.length < minAhead then .need
  else
    match slice with
    | [] => .need
    | h :: _ =>
      let tag := h.toNat / 64
      let op := h.toNat % 64
      let payload := match tag with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4
      if slice.length < 1 + payload then .need
      else
        let v :=
          if tag = 1 then (slice[1]!).toNat
          else if tag = 2 then (slice[1]!).toNat + 256 * (slice[2]!).toNat
          else if tag = 3 then
            (slice[1]!).toNat + 256 * (slice[2]!).toNat +
              65536 * (slice[3]!).toNat + 16777216 * (slice[4]!).toNat
          else 0
        .ok op v (slice.drop (1 + payload))

/-- Binding theorem for `(block "tagged 2-bit LE command" "MMBReadCmd5" (tagged-le2 ... 5))`:
the C `tagged-le2` component computes the exact same result as `MMBStream.module`'s rules
on every byte slice. -/
theorem readCmd5_binding (slice : List UInt8) :
    cTaggedLe2 5 slice = readCmd5Rules slice := by
  unfold cTaggedLe2 readCmd5Rules
  by_cases hshort : slice.length < 5
  · simp [hshort]
  · simp only [hshort, ↓reduceIte]
    match slice with
    | h0 :: d0 :: d1 :: d2 :: d3 :: rest =>
      have hlt : h0.toNat < 256 := h0.toBitVec.isLt
      have htag : h0.toNat / 64 = 0 ∨ h0.toNat / 64 = 1 ∨ h0.toNat / 64 = 2 ∨ h0.toNat / 64 = 3 := by
        omega
      rcases htag with h0t | h1t | h2t | h3t
      · simp [h0t]
      · simp [h1t]
      · simp [h2t]
      · have hnotlt : ¬ (rest.length + 1 + 1 + 1 + 1 + 1 < 5) := by omega
        simp [h3t, hnotlt]
        omega
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
      simp at hshort

/-- Agreement between `MMBReadCmd5` (`tagged-le2`) and `Formats.MMB.Decode.command`
whenever at least 5 bytes remain from `at_` in `bytes` (matching `mm0-c` / `mm0_mmb.c`). -/
theorem readCmd5_matches_decode (bytes : ByteArray) (at_ : Nat) (h5 : at_ + 5 ≤ bytes.size) :
    ∃ op data size,
      command bytes at_ = some (op, data, size) ∧
      readCmd5Rules (bytes.data.toList.drop at_) =
        .ok op data (bytes.data.toList.drop (at_ + size)) := by
  have hsz : bytes.data.toList.length = bytes.size := by
    rw [Array.length_toList]; rfl
  have hge5 : ¬ (bytes.data.toList.drop at_).length < 5 := by
    rw [List.length_drop, hsz]; omega
  have hlt0 : at_ < bytes.data.toList.length := by omega
  have hlt1 : at_ + 1 < bytes.data.toList.length := by omega
  have hlt2 : at_ + 2 < bytes.data.toList.length := by omega
  have hlt3 : at_ + 3 < bytes.data.toList.length := by omega
  have hlt4 : at_ + 4 < bytes.data.toList.length := by omega
  have hget : ∀ (k : Nat) (hk : k < bytes.data.toList.length),
      u8 bytes k = some (bytes.data.toList[k]'hk).toNat := by
    intro k hk
    have hkb : k < bytes.size := by omega
    unfold u8
    rw [getElem?_pos bytes k hkb]
    rfl
  let b0 := bytes.data.toList[at_]'hlt0
  let b1 := bytes.data.toList[at_ + 1]'hlt1
  let b2 := bytes.data.toList[at_ + 2]'hlt2
  let b3 := bytes.data.toList[at_ + 3]'hlt3
  let b4 := bytes.data.toList[at_ + 4]'hlt4
  have hd0 : bytes.data.toList.drop at_ = b0 :: bytes.data.toList.drop (at_ + 1) :=
    List.drop_eq_getElem_cons hlt0
  have hd1 : bytes.data.toList.drop (at_ + 1) = b1 :: bytes.data.toList.drop (at_ + 2) :=
    List.drop_eq_getElem_cons hlt1
  have hd2 : bytes.data.toList.drop (at_ + 2) = b2 :: bytes.data.toList.drop (at_ + 3) :=
    List.drop_eq_getElem_cons hlt2
  have hd3 : bytes.data.toList.drop (at_ + 3) = b3 :: bytes.data.toList.drop (at_ + 4) :=
    List.drop_eq_getElem_cons hlt3
  have hd4 : bytes.data.toList.drop (at_ + 4) = b4 :: bytes.data.toList.drop (at_ + 5) :=
    List.drop_eq_getElem_cons hlt4
  have hu0 : u8 bytes at_ = some b0.toNat := hget at_ hlt0
  have hu1 : u8 bytes (at_ + 1) = some b1.toNat := hget (at_ + 1) hlt1
  have hu2 : u8 bytes (at_ + 2) = some b2.toNat := hget (at_ + 2) hlt2
  have hu3 : u8 bytes (at_ + 3) = some b3.toNat := hget (at_ + 3) hlt3
  have hu4 : u8 bytes (at_ + 4) = some b4.toNat := hget (at_ + 4) hlt4
  have hle2 : u16 bytes (at_ + 1) = some (b1.toNat + 256 * b2.toNat) := by
    unfold u16
    simp only [le, hu1, hu2, bind, Option.bind, pure, Nat.add_assoc, Nat.mul_zero, Nat.add_zero]
  have hle4 : u32 bytes (at_ + 1) =
      some (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * b4.toNat))) := by
    unfold u32
    simp only [le, hu1, hu2, hu3, hu4, bind, Option.bind, pure, Nat.add_assoc, Nat.mul_zero, Nat.add_zero]
  have hlt : b0.toNat < 256 := b0.toBitVec.isLt
  have htag : b0.toNat / 64 = 0 ∨ b0.toNat / 64 = 1 ∨ b0.toNat / 64 = 2 ∨ b0.toNat / 64 = 3 := by omega
  rcases htag with h0t | h1t | h2t | h3t
  · refine ⟨b0.toNat % 64, 0, 1, ?_, ?_⟩
    · unfold command; simp [hu0, h0t]
    · unfold readCmd5Rules; simp only [hge5, ↓reduceIte]; rw [hd0]; simp [h0t]
  · refine ⟨b0.toNat % 64, b1.toNat, 2, ?_, ?_⟩
    · unfold command; simp [hu0, hu1, h1t]
    · unfold readCmd5Rules; simp only [hge5, ↓reduceIte]; rw [hd0, hd1]; simp [h1t]
  · refine ⟨b0.toNat % 64, b1.toNat + 256 * b2.toNat, 3, ?_, ?_⟩
    · unfold command; simp [hu0, hle2, h2t]
    · unfold readCmd5Rules; simp only [hge5, ↓reduceIte]; rw [hd0, hd1, hd2]; simp [h2t]
  · refine ⟨b0.toNat % 64, b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * b4.toNat)), 5, ?_, ?_⟩
    · unfold command; simp [hu0, hle4, h3t]
    · unfold readCmd5Rules; simp only [hge5, ↓reduceIte]; rw [hd0, hd1, hd2, hd3, hd4]; simp [h3t]

/-! ## Section 5: Positive & Negative Examples -/

section Examples

/-- Positive: `ds.or` of `{0, 2}` (`5`) and `{1, 2}` (`6`) is `{0, 1, 2}` (`7`). -/
theorem ex_dsOr_pos : DsOr (DepSet.ofNat 5) (DepSet.ofNat 6) (DepSet.ofNat 7) :=
  (dsOr_binding 5 6 _).mpr rfl

/-- Positive: `ds.andnot` of `{0, 1, 2}` (`7`) minus `{1}` (`2`) is `{0, 2}` (`5`). -/
theorem ex_dsAndnot_pos : DsAndnot (DepSet.ofNat 7) (DepSet.ofNat 2) (DepSet.ofNat 5) := by
  have h : natAndnot 7 2 = 5 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_natAndnot]
    rcases i with _ | _ | _ | i
    · decide
    · decide
    · decide
    · have h7 : 7 < 2 ^ (i + 3) := by
        have : 8 ≤ 2 ^ (i + 3) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have h5 : 5 < 2 ^ (i + 3) := by omega
      simp [Nat.testBit_lt_two_pow h7, Nat.testBit_lt_two_pow h5]
  rw [← h]
  exact (dsAndnot_binding 7 2 _).mpr rfl

/-- Negative: `nat.pred` has no derivation on `nat.z` (`0`). -/
theorem ex_natPred_zero_neg : ¬ ∃ r, NatPred (MM0Nat.ofNat 0) r := by
  rintro ⟨r, h⟩
  rw [MM0Nat.ofNat_zero] at h
  exact natPred_zero_none r h

/-- Positive: `tagged-le2` decodes a 2-byte `Ref 7` (`0x52, 0x07`) with 3 trailing bytes. -/
theorem ex_taggedLe2_pos :
    cTaggedLe2 5 [0x52, 0x07, 0x00, 0x00, 0x00] = .ok 0x12 7 [0x00, 0x00, 0x00] := by
  decide

/-- Negative: `tagged-le2` refuses a slice shorter than the 5-byte read-ahead guard. -/
theorem ex_taggedLe2_short_neg :
    cTaggedLe2 5 [0x18, 0x00, 0x00, 0x00] = .need := by
  decide

/-- Negative: `readTypeWord` refuses a type word with reserved bit 55 set. -/
theorem ex_readTypeWord_reserved_neg :
    readTypeWord (2 ^ 55) = none := by
  decide

end Examples

end Mettapedia.Languages.MM0.RuleModuleBindings
