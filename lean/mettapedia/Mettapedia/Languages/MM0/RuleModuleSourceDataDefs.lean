module

public import Mettapedia.Languages.MM0.RuleModuleSourceTypes
public import Mettapedia.Languages.MM0.RuleModuleHoleSoundness

/-!
# Source-Bound Data, Bitset, Trie, Table, and Theory Specifications for `MM0Kernel.module`

Defines exact functional and relational specifications for all 86 data, arithmetic, bitset,
radix `IdSet`/`Deps`, `HoleTrie`, `Trie`/`Table`, `Thy` (including `DepsResolve` and
`thy.fill-hole`), list, `Expr`/`SemTermTrie`, and sort-cell helper judgments of
`MM0Kernel.module`, and bridges them directly onto `RuleModuleBindings` and
`RuleModuleHoleSoundness`.

Key structural insight: `MM0Nat.rank` (`z ↦ 1`, `b0 n ↦ 2 * rank n`, `b1 n ↦ 2 * rank n + 1`)
is exact for `nat.cmp` across ALL `MM0Nat` (including non-canonical numerals), strictly
increases under `nat.inc`, and strictly decreases under `nat.pred`, giving clean total /
`Option` termination for `ds.single`, `ds.mask`, and all counted `nat.lt`/`nat.inc` loops.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceDataDefs

open Mettapedia.Languages.MM0.RuleModuleBindings
open Mettapedia.Languages.MM0.RuleModuleHoleSoundness
open Mettapedia.Languages.MM0.RuleModuleSourceTypes

/-! ## Section 1: Booleans, Ordering, Binary `MM0Nat`, and `MM0Nat.rank` -/

def boolNotFn : MBool → MBool
  | .t => .f
  | .f => .t

def boolAndFn : MBool → MBool → MBool
  | .t, b => b
  | .f, _ => .f

def boolOrFn : MBool → MBool → MBool
  | .t, _ => .t
  | .f, b => b

def boolEqFn : MBool → MBool → MBool
  | .t, .t => .t
  | .f, .f => .t
  | .t, .f => .f
  | .f, .t => .f

theorem boolAndFn_eq_iff (a b r : MBool) : boolAndFn a b = r ↔ BoolAnd a b r := by
  cases a <;> cases b <;> cases r <;>
    first
    | exact ⟨fun _ => (by constructor), fun _ => rfl⟩
    | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem boolEqFn_eq_iff (a b r : MBool) : boolEqFn a b = r ↔ BoolEq a b r := by
  cases a <;> cases b <;> cases r <;>
    first
    | exact ⟨fun _ => (by constructor), fun _ => rfl⟩
    | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem boolOrFn_eq_ofBool (a b : MBool) :
    boolOrFn a b = MBool.ofBool (a.toBool || b.toBool) := by
  cases a <;> cases b <;> rfl

theorem boolAndFn_eq_ofBool (a b : MBool) :
    boolAndFn a b = MBool.ofBool (a.toBool && b.toBool) := by
  cases a <;> cases b <;> rfl

theorem boolNotFn_eq_ofBool (a : MBool) :
    boolNotFn a = MBool.ofBool (!a.toBool) := by
  cases a <;> rfl

theorem boolEqFn_eq_ofBool (a b : MBool) :
    boolEqFn a b = MBool.ofBool (decide (a = b)) := by
  cases a <;> cases b <;> rfl

/-- Exact bijective order rank on ALL `MM0Nat` (canonical or non-canonical):
`natCmpFn a b` coincides with `cmpOfNat a.rank b.rank`, `natIncFn` strictly increases `rank`,
and `natPred?` strictly decreases `rank`. -/
def natRank : MM0Nat → Nat
  | .z => 1
  | .b0 n => 2 * natRank n
  | .b1 n => 2 * natRank n + 1

theorem natRank_pos (n : MM0Nat) : 0 < natRank n := by
  induction n with
  | z => decide
  | b0 _ ih => simp only [natRank]; omega
  | b1 _ ih => simp only [natRank]; omega

def natIncFn : MM0Nat → MM0Nat
  | .z => .b1 .z
  | .b0 n => .b1 n
  | .b1 n => .b0 (natIncFn n)

theorem natIncFn_eq_iff (a r : MM0Nat) : natIncFn a = r ↔ NatInc a r := by
  constructor
  · intro h; subst h
    induction a with
    | z => exact .z
    | b0 n => exact .b0 n
    | b1 n ih => exact .b1 ih
  · intro h
    induction h with
    | z => rfl
    | b0 _ => rfl
    | b1 _ ih => simp [natIncFn, ih]

theorem natRank_natIncFn_gt (n : MM0Nat) : natRank n < natRank (natIncFn n) := by
  induction n with
  | z => decide
  | b0 _ => simp only [natIncFn, natRank]; omega
  | b1 _ ih => simp only [natIncFn, natRank]; omega

def natPred? : MM0Nat → Option MM0Nat
  | .z => none
  | .b1 .z => some .z
  | .b1 (.b0 n) => some (.b0 (.b0 n))
  | .b1 (.b1 n) => some (.b0 (.b1 n))
  | .b0 n => (natPred? n).map .b1

theorem natPred?_eq_some_iff (a r : MM0Nat) : natPred? a = some r ↔ NatPred a r := by
  constructor
  · induction a generalizing r with
    | z => simp [natPred?]
    | b1 m _ =>
      cases m with
      | z => simp only [natPred?, Option.some.injEq]; rintro rfl; exact .b1z
      | b0 k => simp only [natPred?, Option.some.injEq]; rintro rfl; exact .b10 k
      | b1 k => simp only [natPred?, Option.some.injEq]; rintro rfl; exact .b11 k
    | b0 m ih =>
      simp only [natPred?, Option.map_eq_some_iff]
      rintro ⟨p, hp, rfl⟩
      exact .b0 (ih p hp)
  · intro h
    induction h with
    | b1z => rfl
    | b10 _ => rfl
    | b11 _ => rfl
    | b0 _ ih => simp [natPred?, ih]

theorem natRank_natPred?_lt {a p : MM0Nat} (h : natPred? a = some p) : natRank p < natRank a := by
  induction a generalizing p with
  | z => simp [natPred?] at h
  | b1 m _ =>
    cases m with
    | z => simp only [natPred?, Option.some.injEq] at h; subst h; decide
    | b0 k => simp only [natPred?, Option.some.injEq] at h; subst h; simp only [natRank]; omega
    | b1 k => simp only [natPred?, Option.some.injEq] at h; subst h; simp only [natRank]; omega
  | b0 m ih =>
    simp only [natPred?, Option.map_eq_some_iff] at h
    rcases h with ⟨q, hq, rfl⟩
    have := ih hq
    simp only [natRank]
    omega

mutual
def natAddFn : MM0Nat → MM0Nat → MM0Nat
  | .z, b => b
  | .b0 a, .z => .b0 a
  | .b1 a, .z => .b1 a
  | .b0 a, .b0 b => .b0 (natAddFn a b)
  | .b0 a, .b1 b => .b1 (natAddFn a b)
  | .b1 a, .b0 b => .b1 (natAddFn a b)
  | .b1 a, .b1 b => .b0 (natAddCFn a b)

def natAddCFn : MM0Nat → MM0Nat → MM0Nat
  | .z, b => natIncFn b
  | .b0 a, .z => .b1 a
  | .b1 a, .z => .b0 (natIncFn a)
  | .b0 a, .b0 b => .b1 (natAddFn a b)
  | .b0 a, .b1 b => .b0 (natAddCFn a b)
  | .b1 a, .b0 b => .b0 (natAddCFn a b)
  | .b1 a, .b1 b => .b1 (natAddCFn a b)
end

private theorem natAddFn_sound (a b : MM0Nat) :
    NatAdd a b (natAddFn a b) ∧ NatAddC a b (natAddCFn a b) := by
  induction a generalizing b with
  | z =>
    exact ⟨.z0 b, .cz0 ((natIncFn_eq_iff b _).mp rfl)⟩
  | b0 a ih =>
    cases b with
    | z => exact ⟨.b0z a, .cb0z a⟩
    | b0 b => exact ⟨.b00 (ih b).1, .cb00 (ih b).1⟩
    | b1 b => exact ⟨.b01 (ih b).1, .cb01 (ih b).2⟩
  | b1 a ih =>
    cases b with
    | z => exact ⟨.b1z a, .cb1z ((natIncFn_eq_iff a _).mp rfl)⟩
    | b0 b => exact ⟨.b10 (ih b).1, .cb10 (ih b).2⟩
    | b1 b => exact ⟨.b11 (ih b).2, .cb11 (ih b).2⟩

theorem natAddFn_eq_iff (a b r : MM0Nat) : natAddFn a b = r ↔ NatAdd a b r :=
  ⟨fun h => h ▸ (natAddFn_sound a b).1, fun h => natAdd_functional (natAddFn_sound a b).1 h⟩

def natCmpGoFn : MM0Nat → MM0Nat → MCmp → MCmp
  | .z, .z, tie => tie
  | .z, .b0 _, _ => .lt
  | .z, .b1 _, _ => .lt
  | .b0 _, .z, _ => .gt
  | .b1 _, .z, _ => .gt
  | .b0 a, .b0 b, tie => natCmpGoFn a b tie
  | .b1 a, .b1 b, tie => natCmpGoFn a b tie
  | .b0 a, .b1 b, _ => natCmpGoFn a b .lt
  | .b1 a, .b0 b, _ => natCmpGoFn a b .gt

def natCmpFn (a b : MM0Nat) : MCmp := natCmpGoFn a b .eq
def natEqFn (a b : MM0Nat) : MBool := cmpIsEq (natCmpFn a b)
def natLtFn (a b : MM0Nat) : MBool := cmpIsLt (natCmpFn a b)

theorem natCmpGoFn_eq_iff (a b : MM0Nat) (tie r : MCmp) :
    natCmpGoFn a b tie = r ↔ NatCmpGo a b tie r := by
  constructor
  · intro h; subst h
    induction a generalizing b tie with
    | z =>
      cases b with
      | z => exact .zz tie
      | b0 _ => exact .z0 _ tie
      | b1 _ => exact .z1 _ tie
    | b0 a ih =>
      cases b with
      | z => exact .b0z a tie
      | b0 b => exact .b00 (ih b tie)
      | b1 b => exact .b01 (ih b .lt)
    | b1 a ih =>
      cases b with
      | z => exact .b1z a tie
      | b0 b => exact .b10 (ih b .gt)
      | b1 b => exact .b11 (ih b tie)
  · intro h
    induction h with
    | zz _ => rfl
    | z0 _ _ => rfl
    | z1 _ _ => rfl
    | b0z _ _ => rfl
    | b1z _ _ => rfl
    | b00 _ ih => exact ih
    | b11 _ ih => exact ih
    | b01 _ ih => exact ih
    | b10 _ ih => exact ih

theorem natCmpFn_eq_iff (a b : MM0Nat) (r : MCmp) : natCmpFn a b = r ↔ NatCmp a b r := by
  constructor
  · intro h; exact .go ((natCmpGoFn_eq_iff a b .eq r).mp h)
  · intro h; cases h with | go hg => exact (natCmpGoFn_eq_iff a b .eq r).mpr hg

theorem natEqFn_eq_iff (a b : MM0Nat) (r : MBool) : natEqFn a b = r ↔ NatEq a b r := by
  constructor
  · intro h; subst h; exact .mk ((natCmpFn_eq_iff a b _).mp rfl)
  · intro h; cases h with | mk hc => rw [natEqFn, (natCmpFn_eq_iff a b _).mpr hc]

theorem natLtFn_eq_iff (a b : MM0Nat) (r : MBool) : natLtFn a b = r ↔ NatLt a b r := by
  constructor
  · intro h; subst h; exact .mk ((natCmpFn_eq_iff a b _).mp rfl)
  · intro h; cases h with | mk hc => rw [natLtFn, (natCmpFn_eq_iff a b _).mpr hc]

def rankCmpTie (a b : Nat) (tie : MCmp) : MCmp :=
  if a < b then .lt else if a = b then tie else .gt

private theorem rankCmpTie_eq_lt {a b : Nat} {tie : MCmp} (h : a < b) :
    rankCmpTie a b tie = .lt := by
  simp [rankCmpTie, h]

private theorem rankCmpTie_eq_gt {a b : Nat} {tie : MCmp} (h : b < a) :
    rankCmpTie a b tie = .gt := by
  have h1 : ¬ a < b := by omega
  have h2 : a ≠ b := by omega
  simp [rankCmpTie, h1, h2]

theorem natCmpGoFn_eq_rankCmpTie (a b : MM0Nat) (tie : MCmp) :
    natCmpGoFn a b tie = rankCmpTie (natRank a) (natRank b) tie := by
  induction a generalizing b tie with
  | z =>
    cases b with
    | z => simp [natCmpGoFn, rankCmpTie, natRank]
    | b0 b =>
      have := natRank_pos b
      exact (rankCmpTie_eq_lt (by simp [natRank]; omega)).symm
    | b1 b =>
      have := natRank_pos b
      exact (rankCmpTie_eq_lt (by simp [natRank]; omega)).symm
  | b0 a ih =>
    have ha := natRank_pos a
    cases b with
    | z => exact (rankCmpTie_eq_gt (by simp [natRank]; omega)).symm
    | b0 b =>
      rw [natCmpGoFn, ih b tie]
      by_cases hlt : natRank a < natRank b
      · rw [rankCmpTie_eq_lt hlt, rankCmpTie_eq_lt (by simp [natRank]; omega)]
      · by_cases heq : natRank a = natRank b
        · simp [rankCmpTie, natRank, heq]
        · rw [rankCmpTie_eq_gt (by omega), rankCmpTie_eq_gt (by simp [natRank]; omega)]
    | b1 b =>
      rw [natCmpGoFn, ih b .lt]
      by_cases hlt : natRank a < natRank b
      · rw [rankCmpTie_eq_lt hlt, rankCmpTie_eq_lt (by simp [natRank]; omega)]
      · by_cases heq : natRank a = natRank b
        · have h1 : rankCmpTie (natRank a) (natRank b) .lt = .lt := by simp [rankCmpTie, heq]
          rw [h1, rankCmpTie_eq_lt (by simp [natRank]; omega)]
        · rw [rankCmpTie_eq_gt (by omega), rankCmpTie_eq_gt (by simp [natRank]; omega)]
  | b1 a ih =>
    have ha := natRank_pos a
    cases b with
    | z => exact (rankCmpTie_eq_gt (by simp [natRank]; omega)).symm
    | b0 b =>
      rw [natCmpGoFn, ih b .gt]
      by_cases hlt : natRank a < natRank b
      · rw [rankCmpTie_eq_lt hlt, rankCmpTie_eq_lt (by simp [natRank]; omega)]
      · by_cases heq : natRank a = natRank b
        · have h1 : rankCmpTie (natRank a) (natRank b) .gt = .gt := by simp [rankCmpTie, heq]
          rw [h1, rankCmpTie_eq_gt (by simp [natRank]; omega)]
        · rw [rankCmpTie_eq_gt (by omega), rankCmpTie_eq_gt (by simp [natRank]; omega)]
    | b1 b =>
      rw [natCmpGoFn, ih b tie]
      by_cases hlt : natRank a < natRank b
      · rw [rankCmpTie_eq_lt hlt, rankCmpTie_eq_lt (by simp [natRank]; omega)]
      · by_cases heq : natRank a = natRank b
        · simp [rankCmpTie, natRank, heq]
        · rw [rankCmpTie_eq_gt (by omega), rankCmpTie_eq_gt (by simp [natRank]; omega)]

theorem natLtFn_eq_t_iff_rank (a b : MM0Nat) :
    natLtFn a b = .t ↔ natRank a < natRank b := by
  unfold natLtFn natCmpFn
  rw [natCmpGoFn_eq_rankCmpTie]
  unfold rankCmpTie cmpIsLt
  split_ifs <;> simp_all

/-! ## Section 2: Canonical Bitsets (`DepSet`) -/

def dsPushFn : DBit → DepSet → DepSet
  | .b0, .z => .z
  | .b1, .z => .bit .b1 .z
  | b, .bit c d => .bit b (.bit c d)

theorem dsPushFn_eq_iff (b : DBit) (d r : DepSet) : dsPushFn b d = r ↔ DsPush b d r := by
  cases b <;> cases d <;> constructor <;> intro h
  · subst h; exact .b0z
  · cases h; rfl
  · subst h; exact .more .b0 _ _
  · cases h; rfl
  · subst h; exact .b1z
  · cases h; rfl
  · subst h; exact .more .b1 _ _
  · cases h; rfl

def dsOrFn : DepSet → DepSet → DepSet
  | .z, .z => .z
  | .z, .bit b d => .bit b d
  | .bit b d, .z => .bit b d
  | .bit b n, .bit c m => dsPushFn (bitOrFn b c) (dsOrFn n m)

def dsAndFn : DepSet → DepSet → DepSet
  | .z, _ => .z
  | .bit _ _, .z => .z
  | .bit b n, .bit c m => dsPushFn (bitAndFn b c) (dsAndFn n m)

def dsAndnotFn : DepSet → DepSet → DepSet
  | .z, _ => .z
  | .bit b n, .z => .bit b n
  | .bit b n, .bit c m => dsPushFn (bitAndnotFn b c) (dsAndnotFn n m)

def dsEqFn : DepSet → DepSet → MBool
  | .z, .z => .t
  | .z, .bit _ _ => .f
  | .bit _ _, .z => .f
  | .bit .b0 n, .bit .b0 m => dsEqFn n m
  | .bit .b1 n, .bit .b1 m => dsEqFn n m
  | .bit .b0 _, .bit .b1 _ => .f
  | .bit .b1 _, .bit .b0 _ => .f

def dsDisjointFn (a b : DepSet) : MBool := dsIsZeroFn (dsAndFn a b)
def dsSubsetFn (a b : DepSet) : MBool := dsIsZeroFn (dsAndnotFn a b)

theorem dsOrFn_eq_iff (a b r : DepSet) : dsOrFn a b = r ↔ DsOr a b r := by
  constructor
  · intro h; subst h
    induction a generalizing b with
    | z => cases b with | z => exact .zz | bit c d => exact .zl c d
    | bit ba na ih =>
      cases b with
      | z => exact .zr ba na
      | bit bb nb => exact .more (ih nb) ((dsPushFn_eq_iff _ _ _).mp rfl)
  · intro h
    induction h with
    | zz => rfl
    | zl _ _ => rfl
    | zr _ _ => rfl
    | more _ hp ih => simp only [dsOrFn, ih, (dsPushFn_eq_iff _ _ _).mpr hp]

theorem dsAndFn_eq_iff (a b r : DepSet) : dsAndFn a b = r ↔ DsAnd a b r := by
  constructor
  · intro h; subst h
    induction a generalizing b with
    | z => exact .z0 b
    | bit ba na ih =>
      cases b with
      | z => exact .b0z ba na
      | bit bb nb => exact .more (ih nb) ((dsPushFn_eq_iff _ _ _).mp rfl)
  · intro h
    induction h with
    | z0 _ => rfl
    | b0z _ _ => rfl
    | more _ hp ih => simp only [dsAndFn, ih, (dsPushFn_eq_iff _ _ _).mpr hp]

theorem dsAndnotFn_eq_iff (a b r : DepSet) : dsAndnotFn a b = r ↔ DsAndnot a b r := by
  constructor
  · intro h; subst h
    induction a generalizing b with
    | z => exact .z0 b
    | bit ba na ih =>
      cases b with
      | z => exact .b0z ba na
      | bit bb nb => exact .more (ih nb) ((dsPushFn_eq_iff _ _ _).mp rfl)
  · intro h
    induction h with
    | z0 _ => rfl
    | b0z _ _ => rfl
    | more _ hp ih => simp only [dsAndnotFn, ih, (dsPushFn_eq_iff _ _ _).mpr hp]

theorem dsEqFn_eq_iff (a b : DepSet) (r : MBool) : dsEqFn a b = r ↔ DsEq a b r := by
  constructor
  · intro h; subst h
    induction a generalizing b with
    | z => cases b with | z => exact .zz | bit c d => exact .zl c d
    | bit ba na ih =>
      cases b with
      | z => exact .zr ba na
      | bit bb nb =>
        cases ba <;> cases bb
        · exact .b00 (ih nb)
        · exact .b01 na nb
        · exact .b10 na nb
        · exact .b11 (ih nb)
  · intro h
    induction h with
    | zz => rfl
    | zl _ _ => rfl
    | zr _ _ => rfl
    | b00 _ ih => exact ih
    | b11 _ ih => exact ih
    | b01 _ _ => rfl
    | b10 _ _ => rfl

def dsSingle? (k : MM0Nat) : Option DepSet :=
  match k with
  | .z => some (.bit .b1 .z)
  | .b0 m =>
    match h : natPred? (.b0 m) with
    | none => none
    | some pk =>
      have : natRank pk < natRank (.b0 m) := natRank_natPred?_lt h
      (dsSingle? pk).map (dsPushFn .b0)
  | .b1 m =>
    match h : natPred? (.b1 m) with
    | none => none
    | some pk =>
      have : natRank pk < natRank (.b1 m) := natRank_natPred?_lt h
      (dsSingle? pk).map (dsPushFn .b0)
termination_by natRank k

def dsMask? (k : MM0Nat) : Option DepSet :=
  match k with
  | .z => some .z
  | .b0 m =>
    match h : natPred? (.b0 m) with
    | none => none
    | some pk =>
      have : natRank pk < natRank (.b0 m) := natRank_natPred?_lt h
      (dsMask? pk).map (dsPushFn .b1)
  | .b1 m =>
    match h : natPred? (.b1 m) with
    | none => none
    | some pk =>
      have : natRank pk < natRank (.b1 m) := natRank_natPred?_lt h
      (dsMask? pk).map (dsPushFn .b1)
termination_by natRank k

def dsBelow? (d : DepSet) (k : MM0Nat) : Option MBool :=
  (dsMask? k).map (dsSubsetFn d)

theorem dsSingle?_b0 {m pk : MM0Nat} {d : DepSet}
    (hp : natPred? (.b0 m) = some pk) (hd : dsSingle? pk = some d) :
    dsSingle? (.b0 m) = some (dsPushFn .b0 d) := by
  rw [dsSingle?]; split <;> simp_all

theorem dsSingle?_b1 {m pk : MM0Nat} {d : DepSet}
    (hp : natPred? (.b1 m) = some pk) (hd : dsSingle? pk = some d) :
    dsSingle? (.b1 m) = some (dsPushFn .b0 d) := by
  rw [dsSingle?]; split <;> simp_all

theorem dsMask?_b0 {m pk : MM0Nat} {d : DepSet}
    (hp : natPred? (.b0 m) = some pk) (hd : dsMask? pk = some d) :
    dsMask? (.b0 m) = some (dsPushFn .b1 d) := by
  rw [dsMask?]; split <;> simp_all

theorem dsMask?_b1 {m pk : MM0Nat} {d : DepSet}
    (hp : natPred? (.b1 m) = some pk) (hd : dsMask? pk = some d) :
    dsMask? (.b1 m) = some (dsPushFn .b1 d) := by
  rw [dsMask?]; split <;> simp_all

theorem dsSingle?_eq_some_iff (k : MM0Nat) (r : DepSet) :
    dsSingle? k = some r ↔ DsSingle k r := by
  constructor
  · intro h
    induction hn : natRank k using Nat.strongRecOn generalizing k r with
    | ind n ih =>
      subst hn
      cases k with
      | z =>
        rw [dsSingle?] at h
        simp only [Option.some.injEq] at h
        subst h; exact .z
      | b0 m =>
        rw [dsSingle?] at h
        split at h
        · simp at h
        · rename_i pk hp
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨d, hd, rfl⟩
          exact .b0 ((natPred?_eq_some_iff _ _).mp hp)
            (ih (natRank pk) (natRank_natPred?_lt hp) pk d hd rfl)
            ((dsPushFn_eq_iff _ _ _).mp rfl)
      | b1 m =>
        rw [dsSingle?] at h
        split at h
        · simp at h
        · rename_i pk hp
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨d, hd, rfl⟩
          exact .b1 ((natPred?_eq_some_iff _ _).mp hp)
            (ih (natRank pk) (natRank_natPred?_lt hp) pk d hd rfl)
            ((dsPushFn_eq_iff _ _ _).mp rfl)
  · intro h
    induction h with
    | z => rw [dsSingle?]
    | b0 hp _ hpush ih =>
      rw [← (dsPushFn_eq_iff _ _ _).mpr hpush]
      exact dsSingle?_b0 ((natPred?_eq_some_iff _ _).mpr hp) ih
    | b1 hp _ hpush ih =>
      rw [← (dsPushFn_eq_iff _ _ _).mpr hpush]
      exact dsSingle?_b1 ((natPred?_eq_some_iff _ _).mpr hp) ih

theorem dsMask?_eq_some_iff (k : MM0Nat) (r : DepSet) :
    dsMask? k = some r ↔ DsMask k r := by
  constructor
  · intro h
    induction hn : natRank k using Nat.strongRecOn generalizing k r with
    | ind n ih =>
      subst hn
      cases k with
      | z =>
        rw [dsMask?] at h
        simp only [Option.some.injEq] at h
        subst h; exact .z
      | b0 m =>
        rw [dsMask?] at h
        split at h
        · simp at h
        · rename_i pk hp
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨d, hd, rfl⟩
          exact .b0 ((natPred?_eq_some_iff _ _).mp hp)
            (ih (natRank pk) (natRank_natPred?_lt hp) pk d hd rfl)
            ((dsPushFn_eq_iff _ _ _).mp rfl)
      | b1 m =>
        rw [dsMask?] at h
        split at h
        · simp at h
        · rename_i pk hp
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨d, hd, rfl⟩
          exact .b1 ((natPred?_eq_some_iff _ _).mp hp)
            (ih (natRank pk) (natRank_natPred?_lt hp) pk d hd rfl)
            ((dsPushFn_eq_iff _ _ _).mp rfl)
  · intro h
    induction h with
    | z => rw [dsMask?]
    | b0 hp _ hpush ih =>
      rw [← (dsPushFn_eq_iff _ _ _).mpr hpush]
      exact dsMask?_b0 ((natPred?_eq_some_iff _ _).mpr hp) ih
    | b1 hp _ hpush ih =>
      rw [← (dsPushFn_eq_iff _ _ _).mpr hpush]
      exact dsMask?_b1 ((natPred?_eq_some_iff _ _).mpr hp) ih

theorem dsBelow?_eq_some_iff (d : DepSet) (k : MM0Nat) (r : MBool) :
    dsBelow? d k = some r ↔ DsBelow d k r := by
  unfold dsBelow? dsSubsetFn
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact .mk ((dsMask?_eq_some_iff k m).mp hm) ((dsAndnotFn_eq_iff d m _).mp rfl)
  · intro h
    cases h with
    | mk hm ha =>
      exact ⟨_, (dsMask?_eq_some_iff k _).mpr hm, by rw [(dsAndnotFn_eq_iff d _ _).mpr ha]⟩

/-! ## Section 3: Radix `IdSet`, `Deps`, and Mutual `DepsResolve` -/

def nsEqFn : IdSet → IdSet → MBool
  | .nil, .nil => .t
  | .nil, .node _ _ _ => .f
  | .node _ _ _, .nil => .f
  | .node b1 l1 r1, .node b2 l2 r2 =>
      boolAndFn (boolAndFn (boolEqFn b1 b2) (nsEqFn l1 l2)) (nsEqFn r1 r2)

theorem nsEqFn_eq_iff (a b : IdSet) (r : MBool) : nsEqFn a b = r ↔ NsEq a b r := by
  constructor
  · intro h; subst h
    induction a generalizing b with
    | nil => cases b with | nil => exact .nn | node x l r => exact .nc x l r
    | node b1 l1 r1 ihl ihr =>
      cases b with
      | nil => exact .cn b1 l1 r1
      | node b2 l2 r2 =>
        exact .cc ((boolEqFn_eq_iff _ _ _).mp rfl) (ihl l2) (ihr r2)
          ((boolAndFn_eq_iff _ _ _).mp rfl) ((boolAndFn_eq_iff _ _ _).mp rfl)
  · intro h
    induction h with
    | nn => rfl
    | nc _ _ _ => rfl
    | cn _ _ _ => rfl
    | cc hb _ _ hxy hxyz ihl ihr =>
      simp only [nsEqFn, (boolEqFn_eq_iff _ _ _).mpr hb, ihl, ihr,
        (boolAndFn_eq_iff _ _ _).mpr hxy, (boolAndFn_eq_iff _ _ _).mpr hxyz]

def nsHasFn (s : IdSet) (n : MM0Nat) : MBool := MBool.ofBool (nsHas s n)

theorem nsHasFn_nil (n : MM0Nat) : nsHasFn .nil n = .f := rfl
theorem nsHasFn_z (b : MBool) (l r : IdSet) : nsHasFn (.node b l r) .z = b := by
  simp [nsHasFn, nsHas]
theorem nsHasFn_b0 (b : MBool) (l r : IdSet) (n : MM0Nat) :
    nsHasFn (.node b l r) (.b0 n) = nsHasFn l n := rfl
theorem nsHasFn_b1 (b : MBool) (l r : IdSet) (n : MM0Nat) :
    nsHasFn (.node b l r) (.b1 n) = nsHasFn r n := rfl

theorem nsUnion_self (a : IdSet) : nsUnion a a = a := by
  induction a with
  | nil => rfl
  | node b l r ihl ihr =>
    simp only [nsUnion, ihl, ihr, Bool.or_self, MBool.ofBool_toBool]

theorem nsUnion_nil_right (a : IdSet) : nsUnion a .nil = a := by
  cases a <;> rfl

def nsUnionGoFn : IdSet → IdSet → IdSet
  | .nil, b => b
  | .node b l r, .nil => .node b l r
  | .node b1 l1 r1, .node b2 l2 r2 => .node (boolOrFn b1 b2) (nsUnion l1 l2) (nsUnion r1 r2)

theorem nsUnionGoFn_eq (a b : IdSet) : nsUnionGoFn a b = nsUnion a b := by
  cases a with
  | nil => rfl
  | node b1 l1 r1 =>
    cases b with
    | nil => rfl
    | node b2 l2 r2 => simp [nsUnionGoFn, nsUnion, boolOrFn_eq_ofBool]

def nsUnion3Fn : MBool → IdSet → IdSet → IdSet
  | .t, a, _ => a
  | .f, a, b => nsUnionGoFn a b

def nsUnion2Fn : MBool → IdSet → IdSet → IdSet
  | .t, _, b => b
  | .f, a, b => nsUnion3Fn (nsEqFn b .nil) a b

def nsUnion1Fn : MBool → IdSet → IdSet → IdSet
  | .t, a, _ => a
  | .f, a, b => nsUnion2Fn (nsEqFn a .nil) a b

theorem nsUnion_eq_1 (a b : IdSet) : nsUnion a b = nsUnion1Fn (nsEqFn a b) a b := by
  have hEq : nsEqFn a b = MBool.ofBool (decide (a = b)) := (nsEq_iff a b _).mp ((nsEqFn_eq_iff a b _).mp rfl)
  have hAnil : nsEqFn a .nil = MBool.ofBool (decide (a = .nil)) := (nsEq_iff a .nil _).mp ((nsEqFn_eq_iff a .nil _).mp rfl)
  have hBnil : nsEqFn b .nil = MBool.ofBool (decide (b = .nil)) := (nsEq_iff b .nil _).mp ((nsEqFn_eq_iff b .nil _).mp rfl)
  rw [hEq]
  by_cases hab : a = b
  · subst hab; simp [MBool.ofBool, nsUnion1Fn, nsUnion_self]
  · simp only [hab, decide_false, MBool.ofBool, nsUnion1Fn, hAnil]
    by_cases ha : a = .nil
    · subst ha; simp [nsUnion2Fn, nsUnion]
    · simp only [ha, decide_false, MBool.ofBool, nsUnion2Fn, hBnil]
      by_cases hb : b = .nil
      · subst hb; simp [nsUnion3Fn, nsUnion_nil_right]
      · simp [hb, nsUnion3Fn, nsUnionGoFn_eq]

def depsEmptyFn : Deps := ⟨.nil, .nil⟩
def depsEqFn (a b : Deps) : MBool := boolAndFn (nsEqFn a.axs b.axs) (nsEqFn a.hs b.hs)
def depsUnionFn (a b : Deps) : Deps := ⟨nsUnion a.axs b.axs, nsUnion a.hs b.hs⟩

theorem depsEqFn_eq_iff (a b : Deps) (r : MBool) : depsEqFn a b = r ↔ DepsEq a b r := by
  rcases a with ⟨a1, h1⟩; rcases b with ⟨a2, h2⟩
  constructor
  · intro h; subst h
    exact .mk ((nsEqFn_eq_iff _ _ _).mp rfl) ((nsEqFn_eq_iff _ _ _).mp rfl)
      ((boolAndFn_eq_iff _ _ _).mp rfl)
  · intro h; cases h with
    | mk h1' h2' h3' =>
      simp only [depsEqFn, (nsEqFn_eq_iff _ _ _).mpr h1', (nsEqFn_eq_iff _ _ _).mpr h2',
        (boolAndFn_eq_iff _ _ _).mpr h3']

/- Exact mutual inductive specification for transitive hole dependency resolution
(`deps.resolve`, `ns.resolve`, `ns.resolve.here` in `MM0Kernel.module`). -/
mutual
inductive DepsResolve : M0HoleTrie → Deps → Deps → Prop where
  | nil (ht : M0HoleTrie) (axs : IdSet) :
      DepsResolve ht ⟨axs, .nil⟩ ⟨axs, .nil⟩
  | some {ht : M0HoleTrie} {axs l r : IdSet} {b : MBool} {sub : Deps} :
      NsResolve ht ht (.node b l r) sub →
      DepsResolve ht ⟨axs, .node b l r⟩ (depsUnionFn ⟨axs, .nil⟩ sub)

inductive NsResolve : M0HoleTrie → M0HoleTrie → IdSet → Deps → Prop where
  | nil (root cur : M0HoleTrie) :
      NsResolve root cur .nil ⟨.nil, .nil⟩
  | knil (root : M0HoleTrie) (b : MBool) (l r : IdSet) :
      NsResolve root .nil (.node b l r) ⟨.nil, .node b l r⟩
  | node {root kl kr : M0HoleTrie} {e : M0ThmEntry} {b : MBool} {hl hr : IdSet} {d0 dl dr : Deps} :
      NsResolveHere root b e d0 →
      NsResolve root kl hl dl →
      NsResolve root kr hr dr →
      NsResolve root (.node e kl kr) (.node b hl hr) (depsUnionFn (depsUnionFn d0 dl) dr)

inductive NsResolveHere : M0HoleTrie → MBool → M0ThmEntry → Deps → Prop where
  | f (root : M0HoleTrie) (e : M0ThmEntry) :
      NsResolveHere root .f e ⟨.nil, .nil⟩
  | absent (root : M0HoleTrie) :
      NsResolveHere root .t .absent ⟨.nil, .nil⟩
  | hole (root : M0HoleTrie) (na : MM0Nat) (tys : M0MbTyList) (ucs : M0UCmdList) (d : Deps) (loc : MBool) :
      NsResolveHere root .t (.entry na tys ucs .hole d loc) d
  | axiomK (root : M0HoleTrie) (na : MM0Nat) (tys : M0MbTyList) (ucs : M0UCmdList) (d : Deps) (loc : MBool) :
      NsResolveHere root .t (.entry na tys ucs .axiomK d loc) d
  | thm {root : M0HoleTrie} {na : MM0Nat} {tys : M0MbTyList} {ucs : M0UCmdList} {d r : Deps} {loc : MBool} :
      DepsResolve root d r →
      NsResolveHere root .t (.entry na tys ucs .thmK d loc) r
  | semHole (root : M0HoleTrie) (args : M0SemBinderList) (hyps : M0ExprList) (concl : M0Expr) (d : Deps) (loc : MBool) :
      NsResolveHere root .t (.sem args hyps concl .hole d loc) d
  | semAxiom (root : M0HoleTrie) (args : M0SemBinderList) (hyps : M0ExprList) (concl : M0Expr) (d : Deps) (loc : MBool) :
      NsResolveHere root .t (.sem args hyps concl .axiomK d loc) d
  | semThm {root : M0HoleTrie} {args : M0SemBinderList} {hyps : M0ExprList} {concl : M0Expr} {d r : Deps} {loc : MBool} :
      DepsResolve root d r →
      NsResolveHere root .t (.sem args hyps concl .thmK d loc) r
end

/-! ## Section 4: `HoleTrie`, `Trie`, `Table`, and `Thy` Operations -/

def htGetFn : M0HoleTrie → MM0Nat → M0ThmEntry
  | .nil, _ => .absent
  | .node e _ _, .z => e
  | .node _ l _, .b0 n => htGetFn l n
  | .node _ _ r, .b1 n => htGetFn r n

def htPutFn : M0HoleTrie → MM0Nat → M0ThmEntry → M0HoleTrie
  | .nil, .z, e => .node e .nil .nil
  | .nil, .b0 n, e => .node .absent (htPutFn .nil n e) .nil
  | .nil, .b1 n, e => .node .absent .nil (htPutFn .nil n e)
  | .node _ l r, .z, e => .node e l r
  | .node old l r, .b0 n, e => .node old (htPutFn l n e) r
  | .node old l r, .b1 n, e => .node old l (htPutFn r n e)

def trieGetFn : M0Trie → MM0Nat → M0Cell
  | .tleaf, _ => .none
  | .tnode c _ _, .z => c
  | .tnode _ t0 _, .b0 n => trieGetFn t0 n
  | .tnode _ _ t1, .b1 n => trieGetFn t1 n

def trieSetFn : M0Trie → MM0Nat → M0Cell → M0Trie
  | .tleaf, .z, c => .tnode c .tleaf .tleaf
  | .tleaf, .b0 n, c => .tnode .none (trieSetFn .tleaf n c) .tleaf
  | .tleaf, .b1 n, c => .tnode .none .tleaf (trieSetFn .tleaf n c)
  | .tnode _ t0 t1, .z, c => .tnode c t0 t1
  | .tnode old t0 t1, .b0 n, c => .tnode old (trieSetFn t0 n c) t1
  | .tnode old t0 t1, .b1 n, c => .tnode old t0 (trieSetFn t1 n c)

def tblEmptyFn : M0Table := .tbl .z .tleaf

def tblGetFn : M0Table → MM0Nat → M0Cell
  | .tbl _ tr, n => trieGetFn tr n

def tblSetFn : M0Table → MM0Nat → M0Cell → M0Table
  | .tbl next tr, n, c => .tbl next (trieSetFn tr n c)

def tblPutFn : M0Table → M0Cell → M0Table
  | .tbl next tr, c => .tbl (natIncFn next) (trieSetFn tr next c)

def tblNextFn : M0Table → MM0Nat
  | .tbl next _ => next

def thyEmptyFn : M0Thy := .thy tblEmptyFn tblEmptyFn tblEmptyFn .nil

def thyAdmitHoleFn : M0Thy → MM0Nat → M0MbTyList → M0UCmdList → MBool → M0ThyRes
  | .thy st tt kt ht, nargs, argTys, ucmds, isLocal =>
      let nk := tblNextFn kt
      let hSet := nsSingle nk
      let entry := M0ThmEntry.entry nargs argTys ucmds .hole ⟨.nil, hSet⟩ isLocal
      .ok (.thy st tt (tblPutFn kt (.thmK entry)) (htPutFn ht nk entry))

def thyPutHoleFn : M0Thy → MM0Nat → M0Thy
  | .thy st tt kt ht, id =>
      let hSet := nsSingle id
      .thy st tt kt (htPutFn ht id (.entry .z .nil .nil .hole ⟨.nil, hSet⟩ .t))

def thyFillHoleKtFn : MBool → M0Table → MM0Nat → M0ThmEntry → M0Table
  | .t, kt, id, e => tblSetFn kt id (.thmK e)
  | .f, kt, _, _ => kt

def thyFillHoleCycFn :
    MBool → M0Thy → MM0Nat → MM0Nat → M0MbTyList → M0UCmdList → Deps → MBool → M0ThyRes
  | .t, _, _, _, _, _, _, _ => .err .holeCycle
  | .f, .thy st tt kt ht, id, na, tys, ucs, fillDeps, loc =>
      let e := M0ThmEntry.entry na tys ucs .thmK fillDeps loc
      let ht2 := htPutFn ht id e
      let kt2 := thyFillHoleKtFn (natLtFn id (tblNextFn kt)) kt id e
      .ok (.thy st tt kt2 ht2)

def thyFillHoleCycSemFn :
    MBool → M0Thy → MM0Nat → M0SemBinderList → M0ExprList → M0Expr → Deps → MBool → M0ThyRes
  | .t, _, _, _, _, _, _, _ => .err .holeCycle
  | .f, .thy st tt kt ht, id, args, hyps, concl, fillDeps, loc =>
      let e := M0ThmEntry.sem args hyps concl .thmK fillDeps loc
      let ht2 := htPutFn ht id e
      let kt2 := thyFillHoleKtFn (natLtFn id (tblNextFn kt)) kt id e
      .ok (.thy st tt kt2 ht2)

inductive ThyThmMetaE : M0HoleTrie → M0ThmEntry → M0ThmMeta → Prop where
  | absent (ht : M0HoleTrie) : ThyThmMetaE ht .absent .absent
  | entry {ht : M0HoleTrie} {na : MM0Nat} {tys : M0MbTyList} {ucs : M0UCmdList}
      {auth : M0KnownAuth} {d rd : Deps} {loc : MBool} :
      DepsResolve ht d rd → ThyThmMetaE ht (.entry na tys ucs auth d loc) (.metaK auth rd)
  | sem {ht : M0HoleTrie} {args : M0SemBinderList} {hyps : M0ExprList} {concl : M0Expr}
      {auth : M0KnownAuth} {d rd : Deps} {loc : MBool} :
      DepsResolve ht d rd → ThyThmMetaE ht (.sem args hyps concl auth d loc) (.metaK auth rd)

inductive ThyThmMetaC : M0HoleTrie → MM0Nat → M0Cell → M0ThmMeta → Prop where
  | thm {ht : M0HoleTrie} {id : MM0Nat} {e : M0ThmEntry} {r : M0ThmMeta} :
      ThyThmMetaE ht e r → ThyThmMetaC ht id (.thmK e) r
  | none {ht : M0HoleTrie} {id : MM0Nat} {r : M0ThmMeta} :
      ThyThmMetaE ht (htGetFn ht id) r → ThyThmMetaC ht id .none r
  | slot (ht : M0HoleTrie) (id : MM0Nat) (s : M0MbSlot) : ThyThmMetaC ht id (.slot s) .absent
  | uheap (ht : M0HoleTrie) (id : MM0Nat) (u : M0UHeapEntry) : ThyThmMetaC ht id (.uheap u) .absent
  | sort (ht : M0HoleTrie) (id : MM0Nat) (m : M0SortMods) : ThyThmMetaC ht id (.sortK m) .absent
  | term (ht : M0HoleTrie) (id : MM0Nat) (te : M0TermEntry) : ThyThmMetaC ht id (.term te) .absent

inductive ThyThmMeta : M0Thy → MM0Nat → M0ThmMeta → Prop where
  | mk {st tt kt : M0Table} {ht : M0HoleTrie} {id : MM0Nat} {r : M0ThmMeta} :
      ThyThmMetaC ht id (tblGetFn kt id) r → ThyThmMeta (.thy st tt kt ht) id r

inductive ThyFillHoleE : M0Thy → MM0Nat → M0ThmEntry → Deps → M0ThyRes → Prop where
  | absent (t : M0Thy) (id : MM0Nat) (fillDeps : Deps) :
      ThyFillHoleE t id .absent fillDeps (.err .holeNotOpen)
  | ax (t : M0Thy) (id na : MM0Nat) (tys : M0MbTyList) (ucs : M0UCmdList) (d : Deps) (loc : MBool) (fillDeps : Deps) :
      ThyFillHoleE t id (.entry na tys ucs .axiomK d loc) fillDeps (.err .holeNotOpen)
  | thm (t : M0Thy) (id na : MM0Nat) (tys : M0MbTyList) (ucs : M0UCmdList) (d : Deps) (loc : MBool) (fillDeps : Deps) :
      ThyFillHoleE t id (.entry na tys ucs .thmK d loc) fillDeps (.err .holeNotOpen)
  | hole {st tt kt : M0Table} {ht : M0HoleTrie} {id na : MM0Nat} {tys : M0MbTyList} {ucs : M0UCmdList}
      {d fillDeps : Deps} {rAxs rHs : IdSet} {loc : MBool} :
      DepsResolve ht fillDeps ⟨rAxs, rHs⟩ →
      ThyFillHoleE (.thy st tt kt ht) id (.entry na tys ucs .hole d loc) fillDeps
        (thyFillHoleCycFn (nsHasFn rHs id) (.thy st tt kt ht) id na tys ucs ⟨rAxs, rHs⟩ loc)
  | semAx (t : M0Thy) (id : MM0Nat) (args : M0SemBinderList) (hyps : M0ExprList) (concl : M0Expr)
      (d : Deps) (loc : MBool) (fillDeps : Deps) :
      ThyFillHoleE t id (.sem args hyps concl .axiomK d loc) fillDeps (.err .holeNotOpen)
  | semThm (t : M0Thy) (id : MM0Nat) (args : M0SemBinderList) (hyps : M0ExprList) (concl : M0Expr)
      (d : Deps) (loc : MBool) (fillDeps : Deps) :
      ThyFillHoleE t id (.sem args hyps concl .thmK d loc) fillDeps (.err .holeNotOpen)
  | semHole {st tt kt : M0Table} {ht : M0HoleTrie} {id : MM0Nat}
      {args : M0SemBinderList} {hyps : M0ExprList} {concl : M0Expr}
      {d fillDeps : Deps} {rAxs rHs : IdSet} {loc : MBool} :
      DepsResolve ht fillDeps ⟨rAxs, rHs⟩ →
      ThyFillHoleE (.thy st tt kt ht) id (.sem args hyps concl .hole d loc) fillDeps
        (thyFillHoleCycSemFn (nsHasFn rHs id) (.thy st tt kt ht) id args hyps concl ⟨rAxs, rHs⟩ loc)

inductive ThyFillHole : M0Thy → MM0Nat → Deps → M0ThyRes → Prop where
  | mk {st tt kt : M0Table} {ht : M0HoleTrie} {id : MM0Nat} {fillDeps : Deps} {r : M0ThyRes} :
      ThyFillHoleE (.thy st tt kt ht) id (htGetFn ht id) fillDeps r →
      ThyFillHole (.thy st tt kt ht) id fillDeps r

/-! ## Section 5: List, `Expr`, `SemTermTrie`, and Sort-Cell Helpers -/

def mtsLenGoFn : M0MbTyList → MM0Nat → MM0Nat
  | .nil, acc => acc
  | .cons _ rest, acc => mtsLenGoFn rest (natIncFn acc)

def mtsLenFn (l : M0MbTyList) : MM0Nat := mtsLenGoFn l .z

def mbePushArgsFn : M0MbExprList → M0MbExprList → M0MbExprList
  | .nil, ustk => ustk
  | .cons a0 .nil, ustk => .cons a0 ustk
  | .cons a0 (.cons a1 .nil), ustk => .cons a0 (.cons a1 ustk)
  | .cons a0 (.cons a1 (.cons a2 rest)), ustk =>
      .cons a0 (.cons a1 (.cons a2 (mbePushArgsFn rest ustk)))

def slsRevOntoFn : M0SlotList → M0SlotList → M0SlotList
  | .nil, acc => acc
  | .cons s rest, acc => slsRevOntoFn rest (.cons s acc)

mutual
def exprEqFn : M0Expr → M0Expr → MBool
  | .var i, .var j => natEqFn i j
  | .var _, .app _ _ => .f
  | .app _ _, .var _ => .f
  | .app t1 a1, .app t2 a2 => boolAndFn (natEqFn t1 t2) (exprsEqFn a1 a2)

def exprsEqFn : M0ExprList → M0ExprList → MBool
  | .nil, .nil => .t
  | .nil, .cons _ _ => .f
  | .cons _ _, .nil => .f
  | .cons h1 t1, .cons h2 t2 => boolAndFn (exprEqFn h1 h2) (exprsEqFn t1 t2)
end

def esNth? : M0ExprList → MM0Nat → Option M0OptExpr
  | .nil, _ => some .none
  | .cons h _, .z => some (.some h)
  | .cons _ rest, .b0 n => (natPred? (.b0 n)).bind (esNth? rest)
  | .cons _ rest, .b1 n => (natPred? (.b1 n)).bind (esNth? rest)

def esAppendFn : M0ExprList → M0ExprList → M0ExprList
  | .nil, b => b
  | .cons h t, b => .cons h (esAppendFn t b)

def esLenEqSbsFn : M0SemBinderList → M0ExprList → MBool
  | .nil, .nil => .t
  | .nil, .cons _ _ => .f
  | .cons _ _, .nil => .f
  | .cons _ bt, .cons _ et => esLenEqSbsFn bt et

def sbsNth? : M0SemBinderList → MM0Nat → Option M0OptBinder
  | .nil, _ => some .none
  | .cons h _, .z => some (.some h)
  | .cons _ rest, .b0 n => (natPred? (.b0 n)).bind (sbsNth? rest)
  | .cons _ rest, .b1 n => (natPred? (.b1 n)).bind (sbsNth? rest)

def sbsAppendFn : M0SemBinderList → M0SemBinderList → M0SemBinderList
  | .nil, b => b
  | .cons h t, b => .cons h (sbsAppendFn t b)

def sbsLenGoFn : M0SemBinderList → MM0Nat → MM0Nat
  | .nil, acc => acc
  | .cons _ rest, acc => sbsLenGoFn rest (natIncFn acc)

def sbsLenFn (ctx : M0SemBinderList) : MM0Nat := sbsLenGoFn ctx .z

def sbsBoundMask? : M0SemBinderList → MM0Nat → Option DepSet
  | .nil, _ => some .z
  | .cons (.bound _) rest, pos => do
      let bit ← dsSingle? pos
      let tail ← sbsBoundMask? rest (natIncFn pos)
      some (dsOrFn bit tail)
  | .cons (.reg _ _) rest, pos =>
      sbsBoundMask? rest (natIncFn pos)

def sbsOfDummiesFn : M0NatList → M0SemBinderList
  | .nil => .nil
  | .cons s rest => .cons (.bound s) (sbsOfDummiesFn rest)

def nlMapVarFn : M0NatList → M0ExprList
  | .nil => .nil
  | .cons n rest => .cons (.var n) (nlMapVarFn rest)

def nlLenEqFn : M0NatList → M0NatList → MBool
  | .nil, .nil => .t
  | .nil, .cons _ _ => .f
  | .cons _ _, .nil => .f
  | .cons _ t1, .cons _ t2 => nlLenEqFn t1 t2

def saisLenEqSbsFn : M0SemBinderList → M0SemArgInfoList → MBool
  | .nil, .nil => .t
  | .nil, .cons _ _ => .f
  | .cons _ _, .nil => .f
  | .cons _ bt, .cons _ it => saisLenEqSbsFn bt it

def esLenEqFn : M0ExprList → M0ExprList → MBool
  | .nil, .nil => .t
  | .nil, .cons _ _ => .f
  | .cons _ _, .nil => .f
  | .cons _ t1, .cons _ t2 => esLenEqFn t1 t2

def sttGetFn : M0SemTermTrie → MM0Nat → M0TermEntry
  | .nil, _ => .absent
  | .node e _ _, .z => e
  | .node _ l _, .b0 n => sttGetFn l n
  | .node _ _ r, .b1 n => sttGetFn r n

def sttPutFn : M0SemTermTrie → MM0Nat → M0TermEntry → M0SemTermTrie
  | .nil, .z, e => .node e .nil .nil
  | .nil, .b0 n, e => .node .absent (sttPutFn .nil n e) .nil
  | .nil, .b1 n, e => .node .absent .nil (sttPutFn .nil n e)
  | .node _ l r, .z, e => .node e l r
  | .node old l r, .b0 n, e => .node old (sttPutFn l n e) r
  | .node old l r, .b1 n, e => .node old l (sttPutFn r n e)

def mmbSortExistsFn : M0Cell → MBool
  | .sortK _ => .t
  | .none | .slot _ | .uheap _ | .term _ | .thmK _ => .f

def mmbSortProvableFn : M0Cell → MBool
  | .sortK (.sm _ _ pr _) => pr
  | .none | .slot _ | .uheap _ | .term _ | .thmK _ => .f

def mmbTermPrecheckSortFn : M0Cell → M0BoolRes
  | .sortK (.sm .t _ _ _) => .err .termPure
  | .sortK (.sm .f _ _ _) => .ok
  | .none | .slot _ | .uheap _ | .term _ | .thmK _ => .err .badRetSort

/-! ## Section 6: Trie Lookup-After-Update Laws (For Layer 2 Refinement) -/

theorem trieGet_trieSet_eq (tr : M0Trie) (k : MM0Nat) (c : M0Cell) :
    trieGetFn (trieSetFn tr k c) k = c := by
  induction k generalizing tr with
  | z => cases tr <;> rfl
  | b0 n ih => cases tr <;> exact ih _
  | b1 n ih => cases tr <;> exact ih _

theorem trieGet_trieSet_ne (tr : M0Trie) {k j : MM0Nat} (hne : j ≠ k) (c : M0Cell) :
    trieGetFn (trieSetFn tr k c) j = trieGetFn tr j := by
  induction k generalizing tr j with
  | z =>
    cases j with
    | z => exact absurd rfl hne
    | b0 m => cases tr <;> rfl
    | b1 m => cases tr <;> rfl
  | b0 n ih =>
    cases j with
    | z => cases tr <;> rfl
    | b0 m =>
      have hm : m ≠ n := fun h => hne (congrArg MM0Nat.b0 h)
      cases tr <;> exact ih _ hm
    | b1 m => cases tr <;> rfl
  | b1 n ih =>
    cases j with
    | z => cases tr <;> rfl
    | b0 m => cases tr <;> rfl
    | b1 m =>
      have hm : m ≠ n := fun h => hne (congrArg MM0Nat.b1 h)
      cases tr <;> exact ih _ hm

theorem sttGet_sttPut_eq (tr : M0SemTermTrie) (k : MM0Nat) (e : M0TermEntry) :
    sttGetFn (sttPutFn tr k e) k = e := by
  induction k generalizing tr with
  | z => cases tr <;> rfl
  | b0 n ih => cases tr <;> exact ih _
  | b1 n ih => cases tr <;> exact ih _

theorem sttGet_sttPut_ne (tr : M0SemTermTrie) {k j : MM0Nat} (hne : j ≠ k) (e : M0TermEntry) :
    sttGetFn (sttPutFn tr k e) j = sttGetFn tr j := by
  induction k generalizing tr j with
  | z =>
    cases j with
    | z => exact absurd rfl hne
    | b0 _ => cases tr <;> rfl
    | b1 _ => cases tr <;> rfl
  | b0 n ih =>
    cases j with
    | z => cases tr <;> rfl
    | b0 m =>
      have hm : m ≠ n := fun h => hne (congrArg MM0Nat.b0 h)
      cases tr <;> exact ih _ hm
    | b1 _ => cases tr <;> rfl
  | b1 n ih =>
    cases j with
    | z => cases tr <;> rfl
    | b0 _ => cases tr <;> rfl
    | b1 m =>
      have hm : m ≠ n := fun h => hne (congrArg MM0Nat.b1 h)
      cases tr <;> exact ih _ hm

theorem htGet_htPut_eq (ht : M0HoleTrie) (k : MM0Nat) (e : M0ThmEntry) :
    htGetFn (htPutFn ht k e) k = e := by
  induction k generalizing ht with
  | z => cases ht <;> rfl
  | b0 n ih => cases ht <;> exact ih _
  | b1 n ih => cases ht <;> exact ih _

theorem htGet_htPut_ne (ht : M0HoleTrie) {k j : MM0Nat} (hne : j ≠ k) (e : M0ThmEntry) :
    htGetFn (htPutFn ht k e) j = htGetFn ht j := by
  induction k generalizing ht j with
  | z =>
    cases j with
    | z => exact absurd rfl hne
    | b0 _ => cases ht <;> rfl
    | b1 _ => cases ht <;> rfl
  | b0 n ih =>
    cases j with
    | z => cases ht <;> rfl
    | b0 m =>
      have hm : m ≠ n := fun h => hne (congrArg MM0Nat.b0 h)
      cases ht <;> exact ih _ hm
    | b1 _ => cases ht <;> rfl
  | b1 n ih =>
    cases j with
    | z => cases ht <;> rfl
    | b0 _ => cases ht <;> rfl
    | b1 m =>
      have hm : m ≠ n := fun h => hne (congrArg MM0Nat.b1 h)
      cases ht <;> exact ih _ hm

end Mettapedia.Languages.MM0.RuleModuleSourceDataDefs
