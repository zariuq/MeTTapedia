module

public import Mettapedia.Languages.Lean.KernelModule.Prim

/-!
# Naturals, binary naturals, comparisons and code lists

The kernel's own heads on unary naturals (order, maximum, predecessor, subtraction), on binary
naturals (`Num`, `PosNum`, read as their values: successor, predecessor, sum, product, comparison,
difference, power, shift), on comparisons, and on lists of name codes (equality, duplicates).
The difference of positives is specified where the first is at least the second; its one caller,
`num.sub`, guards it with `num.le`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

namespace Data

def natLt : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.nat a = some A → Read.nat b = some B → Read.bool w = some (decide (A < B))
  | _, _ => False

def natLe : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.nat a = some A → Read.nat b = some B → Read.bool w = some (decide (A ≤ B))
  | _, _ => False

def natMax : HeadSpec
  | [a, b], w => ∀ A B, Read.nat a = some A → Read.nat b = some B → Read.nat w = some (max A B)
  | _, _ => False

def natPred : HeadSpec
  | [a], w => ∀ A, Read.nat a = some A → Read.nat w = some (A - 1)
  | _, _ => False

def natSub : HeadSpec
  | [a, b], w => ∀ A B, Read.nat a = some A → Read.nat b = some B → Read.nat w = some (A - B)
  | _, _ => False

def posSucc : HeadSpec
  | [p], w => ∀ P, Read.pos p = some P → Read.pos w = some (P + 1)
  | _, _ => False

def numSucc : HeadSpec
  | [n], w => ∀ N, Read.num n = some N → Read.num w = some (N + 1)
  | _, _ => False

def posPred : HeadSpec
  | [p], w => ∀ P, Read.pos p = some P → Read.num w = some (P - 1)
  | _, _ => False

/-- The predecessor of `2 P` from that of `P`, `O = P - 1`: `2 O + 1`. -/
def posPredBit0 : HeadSpec
  | [o], w => ∀ O, Read.num o = some O → Read.num w = some (2 * O + 1)
  | _, _ => False

def posAdd : HeadSpec
  | [a, b], w => ∀ A B, Read.pos a = some A → Read.pos b = some B → Read.pos w = some (A + B)
  | _, _ => False

def numAdd : HeadSpec
  | [a, b], w => ∀ A B, Read.num a = some A → Read.num b = some B → Read.num w = some (A + B)
  | _, _ => False

def posMul : HeadSpec
  | [a, b], w => ∀ A B, Read.pos a = some A → Read.pos b = some B → Read.pos w = some (A * B)
  | _, _ => False

def numMul : HeadSpec
  | [a, b], w => ∀ A B, Read.num a = some A → Read.num b = some B → Read.num w = some (A * B)
  | _, _ => False

def posCmp : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.pos a = some A → Read.pos b = some B → Read.cmp w = some (compare A B)
  | _, _ => False

/-- The comparison of `2 A` with `2 B + 1` from that of `A` with `B`. -/
def posCmpLo : HeadSpec
  | [c], w => ∀ C, Read.cmp c = some C → Read.cmp w = some (if C = .gt then .gt else .lt)
  | _, _ => False

/-- The comparison of `2 A + 1` with `2 B` from that of `A` with `B`. -/
def posCmpHi : HeadSpec
  | [c], w => ∀ C, Read.cmp c = some C → Read.cmp w = some (if C = .lt then .lt else .gt)
  | _, _ => False

def numCmp : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.num a = some A → Read.num b = some B → Read.cmp w = some (compare A B)
  | _, _ => False

def cmpIsEq : HeadSpec
  | [c], w => ∀ C, Read.cmp c = some C → Read.bool w = some C.isEq
  | _, _ => False

def cmpIsLe : HeadSpec
  | [c], w => ∀ C, Read.cmp c = some C → Read.bool w = some C.isLE
  | _, _ => False

def numEq : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.num a = some A → Read.num b = some B → Read.bool w = some (decide (A = B))
  | _, _ => False

def numLe : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.num a = some A → Read.num b = some B → Read.bool w = some (decide (A ≤ B))
  | _, _ => False

def numBit0 : HeadSpec
  | [n], w => ∀ N, Read.num n = some N → Read.num w = some (2 * N)
  | _, _ => False

def numBit1 : HeadSpec
  | [n], w => ∀ N, Read.num n = some N → Read.num w = some (2 * N + 1)
  | _, _ => False

def numPred : HeadSpec
  | [n], w => ∀ N, Read.num n = some N → Read.num w = some (N - 1)
  | _, _ => False

/-- The difference of positives, when the first is at least the second. -/
def posSub : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.pos a = some A → Read.pos b = some B → B ≤ A → Read.num w = some (A - B)
  | _, _ => False

def numSub : HeadSpec
  | [a, b], w => ∀ A B, Read.num a = some A → Read.num b = some B → Read.num w = some (A - B)
  | _, _ => False

/-- The truncated difference `A - B`, given whether `A ≤ B`. -/
def numSub1 : HeadSpec
  | [c, a, b], w =>
    ∀ C A B, Read.bool c = some C → Read.num a = some A → Read.num b = some B →
      C = decide (A ≤ B) → Read.num w = some (A - B)
  | _, _ => False

def posPow : HeadSpec
  | [a, b], w => ∀ A B, Read.pos a = some A → Read.pos b = some B → Read.pos w = some (A ^ B)
  | _, _ => False

def numPow : HeadSpec
  | [a, b], w => ∀ A B, Read.num a = some A → Read.num b = some B → Read.num w = some (A ^ B)
  | _, _ => False

def numShiftLeft : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.num a = some A → Read.num b = some B → Read.num w = some (A <<< B)
  | _, _ => False

def nameEqOpt : HeadSpec
  | [o, n], w =>
    ∀ O N, Read.opt Read.code o = some O → Read.code n = some N →
      Read.bool w = some (decide (O = some N))
  | _, _ => False

def namesEq : HeadSpec
  | [ms, ns], w =>
    ∀ M N, Read.codes ms = some M → Read.codes ns = some N → Read.bool w = some (decide (M = N))
  | _, _ => False

/-- The equality of two code lists, given that of their heads. -/
def namesEqK : HeadSpec
  | [x, ms, ns], w =>
    ∀ X M N, Read.bool x = some X → Read.codes ms = some M → Read.codes ns = some N →
      Read.bool w = some (X && decide (M = N))
  | _, _ => False

def namesNodupB : HeadSpec
  | [ns], w => ∀ L, Read.codes ns = some L → Read.bool w = some (decide L.Nodup)
  | _, _ => False


theorem isEq_compare (a b : ℕ) : (compare a b).isEq = decide (a = b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]; simp; omega
  · rw [compare_eq_iff_eq.mpr rfl]; simp
  · rw [compare_gt_iff_gt.mpr h]; simp; omega

theorem isLE_compare (a b : ℕ) : (compare a b).isLE = decide (a ≤ b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]; simp; omega
  · rw [compare_eq_iff_eq.mpr rfl]; simp
  · rw [compare_gt_iff_gt.mpr h]; simp; omega

theorem compare_bit0_bit1 (a b : ℕ) :
    compare (2 * a) (2 * b + 1) = if compare a b = .gt then .gt else .lt := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by omega)]; rfl
  · rw [compare_eq_iff_eq.mpr rfl, compare_lt_iff_lt.mpr (by omega)]; rfl
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by omega)]; rfl

theorem compare_bit1_bit0 (a b : ℕ) :
    compare (2 * a + 1) (2 * b) = if compare a b = .lt then .lt else .gt := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by omega)]; rfl
  · rw [compare_eq_iff_eq.mpr rfl, compare_gt_iff_gt.mpr (by omega)]; rfl
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by omega)]; rfl

theorem compare_bit0_bit0 (a b : ℕ) : compare (2 * a) (2 * b) = compare a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by omega)]
  · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by omega)]

theorem compare_bit1_bit1 (a b : ℕ) : compare (2 * a + 1) (2 * b + 1) = compare a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by omega)]
  · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by omega)]

/-- The heads of `Data` have their specifications. -/
class Heads (S : KernelModule.Heads) : Prop where
  natLt : S "nat.lt" = Data.natLt
  natLe : S "nat.le" = Data.natLe
  natMax : S "nat.max" = Data.natMax
  natPred : S "nat.pred" = Data.natPred
  natSub : S "nat.sub" = Data.natSub
  posSucc : S "pos.succ" = Data.posSucc
  numSucc : S "num.succ" = Data.numSucc
  posPred : S "pos.pred" = Data.posPred
  posPredBit0 : S "pos.pred.bit0" = Data.posPredBit0
  posAdd : S "pos.add" = Data.posAdd
  numAdd : S "num.add" = Data.numAdd
  posMul : S "pos.mul" = Data.posMul
  numMul : S "num.mul" = Data.numMul
  posCmp : S "pos.cmp" = Data.posCmp
  posCmpLo : S "pos.cmp.lo" = Data.posCmpLo
  posCmpHi : S "pos.cmp.hi" = Data.posCmpHi
  numCmp : S "num.cmp" = Data.numCmp
  cmpIsEq : S "cmp.isEq" = Data.cmpIsEq
  cmpIsLe : S "cmp.isLe" = Data.cmpIsLe
  numEq : S "num.eq" = Data.numEq
  numLe : S "num.le" = Data.numLe
  numBit0 : S "num.bit0" = Data.numBit0
  numBit1 : S "num.bit1" = Data.numBit1
  numPred : S "num.pred" = Data.numPred
  posSub : S "pos.sub" = Data.posSub
  numSub : S "num.sub" = Data.numSub
  numSub1 : S "num.sub.1" = Data.numSub1
  posPow : S "pos.pow" = Data.posPow
  numPow : S "num.pow" = Data.numPow
  numShiftLeft : S "num.shiftLeft" = Data.numShiftLeft
  nameEqOpt : S "name.eqOpt" = Data.nameEqOpt
  namesEq : S "names.eq" = Data.namesEq
  namesEqK : S "names.eq.k" = Data.namesEqK
  namesNodupB : S "names.nodupB" = Data.namesNodupB

end Data

set_option hygiene false in
/-- Rewrite the heads of `Data` to their specifications, and unfold those. -/
macro "data_heads" : tactic => `(tactic| try simp only [
  Data.Heads.natLt (S := S), Data.Heads.natLe (S := S), Data.Heads.natMax (S := S),
  Data.Heads.natPred (S := S), Data.Heads.natSub (S := S), Data.Heads.posSucc (S := S),
  Data.Heads.numSucc (S := S), Data.Heads.posPred (S := S), Data.Heads.posPredBit0 (S := S),
  Data.Heads.posAdd (S := S), Data.Heads.numAdd (S := S), Data.Heads.posMul (S := S),
  Data.Heads.numMul (S := S), Data.Heads.posCmp (S := S), Data.Heads.posCmpLo (S := S),
  Data.Heads.posCmpHi (S := S), Data.Heads.numCmp (S := S), Data.Heads.cmpIsEq (S := S),
  Data.Heads.cmpIsLe (S := S), Data.Heads.numEq (S := S), Data.Heads.numLe (S := S),
  Data.Heads.numBit0 (S := S), Data.Heads.numBit1 (S := S), Data.Heads.numPred (S := S),
  Data.Heads.posSub (S := S), Data.Heads.numSub (S := S), Data.Heads.numSub1 (S := S),
  Data.Heads.posPow (S := S), Data.Heads.numPow (S := S), Data.Heads.numShiftLeft (S := S),
  Data.Heads.nameEqOpt (S := S), Data.Heads.namesEq (S := S), Data.Heads.namesEqK (S := S),
  Data.Heads.namesNodupB (S := S), Data.natLt, Data.natLe, Data.natMax, Data.natPred,
  Data.natSub, Data.posSucc, Data.numSucc, Data.posPred, Data.posPredBit0, Data.posAdd,
  Data.numAdd, Data.posMul, Data.numMul, Data.posCmp, Data.posCmpLo, Data.posCmpHi, Data.numCmp,
  Data.cmpIsEq, Data.cmpIsLe, Data.numEq, Data.numLe, Data.numBit0, Data.numBit1, Data.numPred,
  Data.posSub, Data.numSub, Data.numSub1, Data.posPow, Data.numPow, Data.numShiftLeft,
  Data.nameEqOpt, Data.namesEq, Data.namesEqK, Data.namesNodupB] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels}

theorem «NAT-LT-ZZ» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-LT-ZZ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-LT-ZS» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-LT-ZS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-LT-SZ» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-LT-SZ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-LT-SS» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-LT-SS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-LE-Z» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-LE-Z") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-LE-SZ» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-LE-SZ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-LE-SS» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-LE-SS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-MAX-Z» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-MAX-Z") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-MAX-SZ» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-MAX-SZ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-MAX-SS» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-MAX-SS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-PRED-Z» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-PRED-Z") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-PRED-S» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-PRED-S") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-SUB-Z» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-SUB-Z") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAT-SUB-S» [Data.Heads S] : ValSoundW S H (kernel_row% "NAT-SUB-S") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUCC-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUCC-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUCC-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUCC-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUCC-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUCC-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SUCC-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SUCC-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SUCC-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SUCC-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-PRED-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-PRED-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-PRED-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-PRED-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-PRED-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-PRED-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-PRED-BIT0-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-PRED-BIT0-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-PRED-BIT0-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-PRED-BIT0-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-ONE-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-ONE-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-ONE-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-ONE-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-ONE-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-ONE-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-BIT0-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-BIT0-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-BIT1-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-BIT1-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-BIT0-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-BIT0-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-BIT0-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-BIT0-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-BIT1-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-BIT1-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-ADD-BIT1-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-ADD-BIT1-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-ADD-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-ADD-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-ADD-POS-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-ADD-POS-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-ADD-POS-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-ADD-POS-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-MUL-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-MUL-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-MUL-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-MUL-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-MUL-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-MUL-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-MUL-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-MUL-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-MUL-POS-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-MUL-POS-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-MUL-POS-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-MUL-POS-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-ONE-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-ONE-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-ONE-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-ONE-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-ONE-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-ONE-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-BIT0-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-BIT0-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-BIT1-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-BIT1-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-BIT0-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-BIT0-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-BIT1-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-BIT1-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-BIT0-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-BIT0-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-BIT1-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-BIT1-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-LO-LT» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-LO-LT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-LO-EQ» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-LO-EQ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-LO-GT» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-LO-GT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-HI-LT» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-HI-LT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-HI-EQ» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-HI-EQ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-CMP-HI-GT» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-CMP-HI-GT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-CMP-ZZ» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-CMP-ZZ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-CMP-ZP» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-CMP-ZP") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-CMP-PZ» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-CMP-PZ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-CMP-PP» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-CMP-PP") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «CMP-ISEQ-LT» [Data.Heads S] : ValSoundW S H (kernel_row% "CMP-ISEQ-LT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «CMP-ISEQ-EQ» [Data.Heads S] : ValSoundW S H (kernel_row% "CMP-ISEQ-EQ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «CMP-ISEQ-GT» [Data.Heads S] : ValSoundW S H (kernel_row% "CMP-ISEQ-GT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «CMP-ISLE-LT» [Data.Heads S] : ValSoundW S H (kernel_row% "CMP-ISLE-LT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «CMP-ISLE-EQ» [Data.Heads S] : ValSoundW S H (kernel_row% "CMP-ISLE-EQ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «CMP-ISLE-GT» [Data.Heads S] : ValSoundW S H (kernel_row% "CMP-ISLE-GT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-EQ» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-EQ") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-LE» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-LE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-BIT0-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-BIT0-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-BIT0-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-BIT0-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-BIT1-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-BIT1-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-BIT1-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-BIT1-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-PRED-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-PRED-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-PRED-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-PRED-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-ONE-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-ONE-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-ONE-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-ONE-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-ONE-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-ONE-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-BIT0-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-BIT0-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-BIT1-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-BIT1-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-BIT0-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-BIT0-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-BIT1-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-BIT1-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-BIT1-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-BIT1-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-SUB-BIT0-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-SUB-BIT0-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SUB» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SUB") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SUB-1-T» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SUB-1-T") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SUB-1-F-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SUB-1-F-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SUB-1-F-ZPOS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SUB-1-F-ZPOS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SUB-1-F-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SUB-1-F-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-POW-ONE» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-POW-ONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-POW-BIT0» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-POW-BIT0") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «POS-POW-BIT1» [Data.Heads S] : ValSoundW S H (kernel_row% "POS-POW-BIT1") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-POW-ZERO» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-POW-ZERO") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-POW-ZERO-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-POW-ZERO-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-POW-POS-POS» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-POW-POS-POS") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NUM-SHIFTLEFT» [Data.Heads S] : ValSoundW S H (kernel_row% "NUM-SHIFTLEFT") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAME-EQOPT-NONE» [Data.Heads S] : ValSoundW S H (kernel_row% "NAME-EQOPT-NONE") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAME-EQOPT-SOME» [Prim.Heads S] [Data.Heads S] :
    ValSoundW S H (kernel_row% "NAME-EQOPT-SOME") := by
  row_intro; prim_heads; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-EQ-NN» [Data.Heads S] : ValSoundW S H (kernel_row% "NAMES-EQ-NN") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-EQ-NC» [Data.Heads S] : ValSoundW S H (kernel_row% "NAMES-EQ-NC") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-EQ-CN» [Data.Heads S] : ValSoundW S H (kernel_row% "NAMES-EQ-CN") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-EQ-CC» [Prim.Heads S] [Data.Heads S] :
    ValSoundW S H (kernel_row% "NAMES-EQ-CC") := by
  row_intro; prim_heads; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-EQ-K-F» [Data.Heads S] : ValSoundW S H (kernel_row% "NAMES-EQ-K-F") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-EQ-K-T» [Data.Heads S] : ValSoundW S H (kernel_row% "NAMES-EQ-K-T") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-NODUPB-NIL» [Data.Heads S] : ValSoundW S H (kernel_row% "NAMES-NODUPB-NIL") := by
  row_intro; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

theorem «NAMES-NODUPB-CONS» [Prim.Heads S] [Data.Heads S] :
    ValSoundW S H (kernel_row% "NAMES-NODUPB-CONS") := by
  row_intro; prim_heads; data_heads
  kclose [Prim.compare_succ, Prim.eq_compare_iff, Prim.lt_compare_iff, Prim.gt_compare_iff,
    Data.compare_bit0_bit1, Data.compare_bit1_bit0, Data.compare_bit0_bit0,
    Data.compare_bit1_bit1, Data.isEq_compare, Data.isLE_compare, Nat.shiftLeft_eq]

end Rows

end Mettapedia.Languages.Lean.KernelModule
