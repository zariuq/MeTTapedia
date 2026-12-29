module

public import Mathlib.Data.Nat.Bitwise

/-!
# Decimal prefixes in a word

Place the first input byte in the least significant lane. Subtract
the repeated code for zero and, separately, add the repeated distance
from '9' to the high bit. The first marked lane in the union is the
first non-digit. A borrow or carry may affect later lanes. Only the
position of the first marker has lexical meaning.

The value of the uninterrupted prefix is a base-ten fold in input
order. Prefix lengths and values are independent of whether the
surrounding grammar admits a leading zero, a sign or a suffix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.DecimalWindow

def spread (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d + 256 * spread d n

theorem spread_lt {d : Nat} (small : d < 256) (n : Nat) : spread d n < 256 ^ n := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread, Nat.pow_succ]
    omega

def digit (x : Nat) : Prop := 48 ≤ x % 256 ∧ x % 256 < 58

instance (x : Nat) : Decidable (digit x) := by unfold digit; infer_instance

/-- Serial decision on the first byte followed by the remaining bytes. -/
def run : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if digit x then 1 + run n (x / 256) else 0

def minusZero (n x : Nat) := x + 256 ^ n - spread 48 n

def markers (n x : Nat) :=
  (minusZero n x ||| (x + spread 70 n)) &&& spread 128 n

/-- Number of low lanes without a stop flag. -/
def clear : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, flags => if flags.testBit 7 then 0 else 1 + clear n (flags / 256)

theorem low_bit (n x : Nat) :
    (markers (n+1) x).testBit 7 = true ↔ ¬ digit x := by
  have bound := spread_lt (d := 48) (by decide) n
  rw [markers,Nat.testBit_and,Nat.testBit_or]
  simp only [Nat.testBit_eq_decide_div_mod_eq,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,minusZero,Nat.pow_succ,spread,digit]
  omega

theorem after_digit (n x : Nat) (ok : digit x) :
    minusZero (n+1) x / 256 = minusZero n (x / 256) ∧
    minusZero (n+1) x % 256 = x % 256 - 48 := by
  have bound := spread_lt (d := 48) (by decide) n
  unfold digit at ok
  simp only [minusZero,spread,Nat.pow_succ]
  omega

theorem advance (n x : Nat) (ok : digit x) :
    markers (n+1) x / 256 = markers n (x / 256) := by
  have upper : (x + spread 70 (n+1)) / 256 = x / 256 + spread 70 n := by
    unfold digit at ok
    rw [spread]
    omega
  have mask : spread 128 (n+1) / 256 = spread 128 n := by rw [spread]; omega
  unfold markers
  rw [show (256 : Nat) = 2^8 from rfl, Nat.and_div_two_pow, Nat.or_div_two_pow]
  rw [show (2 : Nat)^8 = 256 from rfl,(after_digit n x ok).1,upper,mask]

theorem clear_eq_run (n x : Nat) : clear n (markers n x) = run n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [clear, run]
    by_cases ok : digit x
    · rw [ite_eq_right (fun h => ((low_bit n x).mp h) ok), ite_eq_left ok, advance n x ok, ih]
    · rw [ite_eq_left ((low_bit n x).mpr ok), ite_eq_right ok]

theorem run_le (n x : Nat) : run n x ≤ n := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    split
    · have := ih (x / 256)
      omega
    · omega

/-- Value of the low n numeric bytes, most significant digit first. -/
def value : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (x % 256) * 10 ^ n + value n (x / 256)

def digits : Nat → Nat → Prop
  | 0, _ => True
  | n+1, x => x % 256 < 10 ∧ digits n (x / 256)

/-- Read the first k ASCII bytes by the scalar recurrence. -/
def read : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (x % 256 - 48) * 10 ^ n + read n (x / 256)

theorem subtract (n x k : Nat) (inside : k ≤ run n x) :
    digits k (minusZero n x) ∧ value k (minusZero n x) = read k x := by
  induction k generalizing n x with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    cases n with
    | zero => simp [run] at inside
    | succ n =>
      rw [run] at inside
      split at inside
      · rename_i ok
        obtain ⟨valid,eq⟩ := ih n (x / 256) (by omega)
        obtain ⟨more,head⟩ := after_digit n x ok
        rw [digits,value,read,more,head,eq]
        unfold digit at ok
        exact ⟨⟨by omega,valid⟩,rfl⟩
      · omega

theorem pad {k x : Nat} (ok : digits k x) (m : Nat) :
    digits (m+k) (256^m * x) ∧ value (m+k) (256^m * x) = value k x := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.succ_add,digits,value,pow_succ',Nat.mul_assoc]
    simp [ih]

/-- Split a mask after a whole number of low bits. -/
theorem split (x m k : Nat) :
    x &&& m = ((x % 2^k) &&& (m % 2^k)) + 2^k * ((x / 2^k) &&& (m / 2^k)) := by
  rw [← Nat.and_mod_two_pow,← Nat.and_div_two_pow,Nat.mod_add_div]

private theorem clip (x m : Nat) (bounded : m < 2^64) :
    x % 2^64 &&& m = x &&& m := by
  have within : x &&& m < 2^64 := lt_of_le_of_lt Nat.and_le_right bounded
  have h := Nat.and_mod_two_pow (a := x) (b := m) (n := 64)
  rw [Nat.mod_eq_of_lt within,Nat.mod_eq_of_lt bounded] at h
  exact h.symm

private theorem select8 (x mask : Nat) :
    x &&& (255 + 65536 * mask) = x % 256 + 65536 * ((x / 65536) &&& mask) := by
  rw [split _ _ 16]
  have low : (255 + 65536 * mask) % 2^16 = 2^8 - 1 := by omega
  have high : (255 + 65536 * mask) / 2^16 = mask := by omega
  rw [low,high,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (show 2^8 ∣ 2^16 by decide)]
  rfl

private theorem select16 (x : Nat) :
    x &&& 0x0000ffff0000ffff = x % 65536 + 4294967296 * (x / 4294967296 % 65536) := by
  rw [split _ _ 32]
  change ((x % 2^32) &&& (2^16-1)) + 2^32 * (x / 2^32 &&& (2^16-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (show 2^16 ∣ 2^32 by decide)]
  rfl

def join (x : Nat) := x * 10 + x / 256

def pair (x : Nat) := (x % 256) * 10 + (x / 256 % 256)

theorem low_pair {n x : Nat} (ok : digits (n+2) x) :
    join x % 256 = pair x ∧ pair x < 100 := by
  rw [digits,digits] at ok
  unfold pair join
  omega

theorem next_pair {n x : Nat} (ok : digits (n+3) x) :
    join x / 65536 = join (x / 65536) := by
  rw [digits,digits,digits] at ok
  have tail : x / 256 / 256 = x / 65536 := Nat.div_div_eq_div_mul ..
  unfold join
  rw [← tail]
  omega

theorem rest_digits {n x : Nat} (ok : digits (n+2) x) : digits n (x / 65536) := by
  rw [digits,digits] at ok
  have h := ok.2.2
  rw [Nat.div_div_eq_div_mul] at h
  exact h

def pairs (x : Nat) := join x % 2^64 &&& 0x00ff00ff00ff00ff

def packed (a b c d : Nat) := a + 65536 * (b + 65536 * (c + 65536 * d))

theorem pairs_eq {x : Nat} (ok : digits 8 x) :
    pairs x = packed (pair x) (pair (x / 65536))
      (pair (x / 65536 / 65536)) (pair (x / 65536 / 65536 / 65536)) := by
  have b := rest_digits ok
  have c := rest_digits b
  have d := rest_digits c
  rw [pairs,clip _ _ (by decide)]
  change (join x &&& (255 + 65536 * (255 + 65536 * (255 + 65536 * (255 + 65536 * 0))))) = _
  rw [select8,select8,select8,select8,next_pair ok,next_pair b,next_pair c,
    (low_pair ok).1,(low_pair b).1,(low_pair c).1,(low_pair d).1]
  simp [packed]

def groups (p : Nat) := (p * 100 + p / 65536) % 2^64 &&& 0x0000ffff0000ffff

def combine (g : Nat) := (g % 2^32 * 10000 + g / 2^32) % 2^32

theorem combine_groups {a b c d : Nat}
    (ha : a < 100) (hb : b < 100) (hc : c < 100) (hd : d < 100) :
    combine (groups (packed a b c d)) = (a * 100 + b) * 10000 + (c * 100 + d) := by
  have fields : packed a b c d / 65536 = b + 65536 * (c + 65536 * d) :=
    ((Nat.div_mod_unique (by decide : 0 < 65536)).mpr
      (show a + 65536 * (b + 65536 * (c + 65536 * d)) = packed a b c d ∧ a < 65536 from
        ⟨rfl,by omega⟩)).1
  let u := a * 100 + b
  let v := c * 100 + d
  let x := packed a b c d * 100 + (b + 65536 * (c + 65536 * d))
  have split32 : x / 4294967296 = v + 65536 * (d * 100) ∧
      x % 4294967296 = u + 65536 * (b * 100 + c) := by
    apply (Nat.div_mod_unique (by decide)).mpr
    unfold x u v packed
    omega
  have lu : u < 10000 := by unfold u; omega
  have lv : v < 10000 := by unfold v; omega
  have folded : groups (packed a b c d) = u + 4294967296 * v := by
    rw [groups,fields,clip _ _ (by decide),select16]
    change x % 65536 + 4294967296 * (x / 4294967296 % 65536) = _
    rw [← Nat.mod_mod_of_dvd x (show 65536 ∣ 4294967296 by decide),split32.2,split32.1,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : u < 65536),Nat.mod_eq_of_lt (by omega : v < 65536)]
  have out : (u + 4294967296 * v) / 2^32 = v ∧ (u + 4294967296 * v) % 2^32 = u :=
    (Nat.div_mod_unique (by decide)).mpr ⟨rfl,by omega⟩
  rw [folded,combine,out.1,out.2,Nat.mod_eq_of_lt (by omega : u * 10000 + v < 2^32)]

theorem fold_eight {x : Nat} (ok : digits 8 x) :
    combine (groups (pairs x)) = value 8 x := by
  have b := rest_digits ok
  have c := rest_digits b
  have d := rest_digits c
  rw [pairs_eq ok, combine_groups (low_pair ok).2 (low_pair b).2 (low_pair c).2 (low_pair d).2]
  simp only [value,pair,Nat.div_div_eq_div_mul,Nat.reduceMul,Nat.reducePow]
  omega

theorem trim (n x : Nat) :
    (digits n (x % 256^n) ↔ digits n x) ∧ value n (x % 256^n) = value n x := by
  induction n generalizing x with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ n ih =>
    rw [digits,digits,value,value,pow_succ',Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,
      (ih _).1,(ih _).2]
    exact ⟨Iff.rfl,rfl⟩

/-- Only bit seven can be set within the first lane. -/
theorem first_lane (n x : Nat) :
    markers (n+1) x % 256 = if digit x then 0 else 128 := by
  have clearLow : markers (n+1) x % 128 = 0 := by
    rw [markers, show (128 : Nat) = 2^7 from rfl, Nat.and_mod_two_pow]
    rw [show spread (2^7) (n+1) % 2^7 = 0 by rw [spread]; omega,Nat.and_zero]
  have first := low_bit n x
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at first
  have parts : markers (n+1) x % 256 = 128 * (markers (n+1) x / 128 % 2) := by
    have div := Nat.mod_add_div (markers (n+1) x % 256) 128
    rw [show (256 : Nat) = 128 * 2 from rfl, Nat.mod_mul_right_mod, clearLow,
      Nat.mod_mul_right_div_self, zero_add] at div
    exact div.symm
  rw [parts]
  rw [show (2 : Nat)^7 = 128 from rfl] at first
  split
  · rename_i ok
    have low : markers (n+1) x / 128 % 2 ≠ 1 := fun h => first.mp h ok
    omega
  · rename_i bad
    rw [first.mpr bad,Nat.mul_one]

/-- This is the trailing-zero specification used to locate the first
flag. A zero mask denotes a full word of digits. -/
theorem first_stop (n x : Nat) :
    run n x = n ∧ markers n x = 0 ∨
    run n x < n ∧ ∃ q, markers n x = 256^(run n x) * (128 + 256*q) := by
  induction n generalizing x with
  | zero => exact .inl ⟨rfl,by simp [markers,spread]⟩
  | succ n ih =>
    have first := first_lane n x
    have parts := Nat.mod_add_div (markers (n+1) x) 256
    rw [first] at parts
    rw [run]
    split
    · rename_i ok
      rw [ite_eq_left ok,zero_add,advance n x ok] at parts
      rcases ih (x / 256) with ⟨full,none⟩ | ⟨early,q,bits⟩
      · rw [none] at parts
        exact .inl ⟨by omega,by omega⟩
      · right
        refine ⟨by omega,q,?_⟩
        rw [← parts,bits,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
    · rename_i bad
      rw [ite_eq_right bad] at parts
      exact .inr ⟨by omega,_,by rw [Nat.pow_zero,one_mul]; exact parts.symm⟩

/-- Arithmetic on a 64-bit word. The high carry of a word addition
is discarded before masking, and the unused high bytes of the input
are discarded when aligning the digits. -/
def wordFlags (x : Nat) :=
  (((x + 2^64 - 0x3030303030303030) % 2^64) |||
    ((x + 0x4646464646464646) % 2^64)) &&& 0x8080808080808080

theorem wordFlags_eq (x : Nat) : wordFlags x = markers 8 x := by
  rw [wordFlags,← Nat.or_mod_two_pow,clip _ _ (by decide)]
  rfl

private theorem opposite (n a b : Nat) (sum : a + b + 1 = 2^n) : a &&& b = 0 := by
  induction n generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at sum
    have ha : a = 0 := by omega
    rw [ha,Nat.zero_and]
  | succ n ih =>
    rw [Nat.pow_succ] at sum
    have high := ih (a/2) (b/2) (by omega)
    rw [← Nat.and_div_two] at high
    have low := Nat.and_mod_two_eq_one (a := a) (b := b)
    omega

private theorem isolate (n k q : Nat) (small : q < 2^n) :
    let x := 2^k * (1 + 2*q)
    x &&& (2^(k + (n+1)) - x) = 2^k := by
  dsimp
  have swap : 2^(n+1) - (1+2*q) = 1 + 2*(2^n - 1 - q) := by
    rw [Nat.pow_succ]
    omega
  have one : (1 + 2*q) &&& (1 + 2*(2^n - 1 - q)) = 1 := by
    have low := Nat.and_mod_two_eq_one (a := 1+2*q) (b := 1+2*(2^n-1-q))
    have high := Nat.and_div_two (a := 1+2*q) (b := 1+2*(2^n-1-q))
    rw [show (1+2*q) / 2 = q by omega,
        show (1+2*(2^n-1-q)) / 2 = 2^n-1-q by omega,
        opposite n q (2^n-1-q) (by omega)] at high
    omega
  rw [Nat.pow_add,← Nat.mul_sub,swap]
  simpa only [Nat.shiftLeft_eq,Nat.mul_comm _ (2^k),one,Nat.mul_one,Nat.one_mul] using
    (Nat.shiftLeft_and_distrib (a := 1+2*q) (b := 1+2*(2^n-1-q)) (i := k)).symm

/-- Select the position of the first marker without a host-specific
bit scan. The isolated flag selects one byte of the reversed counts. -/
def position (stop : Nat) :=
  let unit := (stop &&& ((2^64 - stop) % 2^64)) / 128
  8 - (unit * 0x0807060504030201 % 2^64) / 2^56

theorem position_eq (x : Nat) : position (wordFlags x) = run 8 x := by
  rw [wordFlags_eq]
  rcases first_stop 8 x with ⟨len,zero⟩ | ⟨len,q,mask⟩
  · rw [len,zero]
    rfl
  · have size : markers 8 x < 2^64 :=
      lt_of_le_of_lt Nat.and_le_right (by decide : spread 128 8 < 2^64)
    generalize val : run 8 x = i at len mask ⊢
    have flag : 256^i * (128 + 256*q) = 2^(8*i+7) * (1+2*q) := by
      rw [show (256:Nat) = 2^8 by rfl,← Nat.pow_mul,Nat.pow_add,
        Nat.mul_assoc,show 2^7 * (1+2*q) = 128+2^8*q by omega]
    rw [flag] at mask
    have parts : 64 = 8*i+7+(56-8*i+1) := by omega
    have small : q < 2^(56-8*i) := by
      rw [mask,parts,Nat.pow_add (2:Nat) (8*i+7),Nat.pow_succ _ (56-8*i)] at size
      have := Nat.lt_of_mul_lt_mul_left size
      omega
    have pos : 0 < markers 8 x := by
      rw [mask]
      exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have isolated := isolate (56-8*i) (8*i+7) q small
    dsimp only at isolated
    rw [← mask,← parts] at isolated
    rw [position,Nat.mod_eq_of_lt (by omega : 2^64 - markers 8 x < 2^64),isolated]
    have lookup : ∀ j : Fin 8,
        8 - (2^(8*j.val+7) / 128 * 0x0807060504030201 % 2^64) / 2^56 = j.val := by
      decide
    exact lookup ⟨i,len⟩

def decode (x : Nat) : Nat × Nat :=
  let n := position (wordFlags x)
  if n = 0 then (0,0) else
  let d := (x + 2^64 - 0x3030303030303030) % 2^64
  let aligned := (d <<< (8*(8-n))) % 2^64
  (n,combine (groups (pairs aligned)))

theorem decode_eq (x : Nat) : decode x = (run 8 x, read (run 8 x) x) := by
  have le := run_le 8 x
  obtain ⟨ok,same⟩ := subtract 8 x (run 8 x) le_rfl
  obtain ⟨good,val⟩ := pad ok (8 - run 8 x)
  rw [Nat.sub_add_cancel le] at good val
  unfold decode
  rw [position_eq]
  dsimp only
  split
  · rename_i no
    rw [no]
    rfl
  · have eq : x + 2^64 - 0x3030303030303030 = minusZero 8 x := rfl
    rw [Nat.shiftLeft_eq,Nat.mod_mul_mod, eq, pow_mul, show (2 : Nat)^8 = 256 from rfl,
        Nat.mul_comm (minusZero 8 x),show (2 : Nat)^64 = 256^8 from rfl]
    rw [fold_eight ((trim 8 _).1.mpr good),(trim 8 _).2,val,same]

/-- Joining consecutive windows follows the ordinary positional rule,
including when either window begins with zeroes. -/
theorem append (m n x : Nat) :
    read (m + n) x = read m x * 10^n + read n (x / 256^m) := by
  induction m generalizing x with
  | zero => simp [read]
  | succ m ih =>
    rw [Nat.succ_add,read,read,ih,Nat.pow_add,Nat.add_mul,Nat.mul_assoc,
      pow_succ' 256,Nat.div_div_eq_div_mul,Nat.add_assoc]

theorem value_lt {n x : Nat} (ok : digits n x) : value n x < 10^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [digits] at ok
    have head := Nat.mul_le_mul_right (10^n) (show x % 256 ≤ 9 by omega)
    have rest := ih ok.2
    rw [value,Nat.pow_succ]
    omega

theorem read_lt {n k x : Nat} (ok : k ≤ run n x) : read k x < 10^k := by
  obtain ⟨good,value⟩ := subtract n x k ok
  rw [← value]
  exact value_lt good

/-- All eighteen-digit unsigned fields fit in a signed 64-bit slot. -/
theorem short_field {n k x : Nat} (short : k ≤ 18) (ok : k ≤ run n x) :
    read k x < 2^63 := by
  exact lt_trans (read_lt ok)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 10) short) (by decide))

/-- The extra digit can be accumulated in unsigned arithmetic even
when the signed consumer would have to allocate a large integer. -/
theorem magnitude_field {n k x : Nat} (width : k ≤ 19) (ok : k ≤ run n x) :
    read k x < 2^64 :=
  lt_trans (read_lt ok)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 10) width) (by decide))

theorem skip_zero {n x : Nat} (first : x % 256 = 48) :
    (run (n+1) x = n+1 ↔ run n (x / 256) = n) ∧ read (n+1) x = read n (x / 256) := by
  simp [run,digit,read,first]
  omega

/-- Decide only after validating the suffix. A nonzero leading digit
at this width puts either sign outside the signed interval. -/
theorem long_field {n x : Nat} (width : 19 ≤ n) (nonzero : 48 < x % 256)
    (valid : run (n+1) x = n+1) :
    run n (x / 256) = n ∧ 2^63 < read (n+1) x := by
  rw [run] at valid
  split at valid
  · refine ⟨by omega,?_⟩
    rw [read]
    have big := Nat.pow_le_pow_right (by decide : 0 < 10) width
    have lower := Nat.mul_le_mul_right (10^n) (by omega : 1 ≤ x % 256 - 48)
    rw [one_mul] at lower
    omega
  · omega

theorem signed_magnitude (m : Nat) (negative : Bool) :
    let x : Int := if negative then -(m : Int) else m
    (m ≤ (2^63 - 1) + (if negative then 1 else 0)) ↔ -(2^63) ≤ x ∧ x < 2^63 := by
  cases negative <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

/-- The extra intermediate digit in a ten-digit field fits before
the last digit is tested in a larger word. -/
theorem ninth {n x : Nat} (ok : 9 ≤ run n x) : read 9 x < 2^32 :=
  lt_trans (read_lt ok) (by decide)

theorem eight_digits : decode 0x3837363534333231 = (8,12345678) := by decide
theorem stop_at_comma : decode 0x3837362c34333231 = (4,1234) := by decide
theorem leading_zero : decode 0x2134352c33323130 = (4,123) := by decide
theorem non_ascii : decode 0x30303030303030f0 = (0,0) := by decide

end Mettapedia.Machines.Cursor.DecimalWindow

#print axioms Mettapedia.Machines.Cursor.DecimalWindow.first_stop
#print axioms Mettapedia.Machines.Cursor.DecimalWindow.decode_eq
#print axioms Mettapedia.Machines.Cursor.DecimalWindow.append
#print axioms Mettapedia.Machines.Cursor.DecimalWindow.short_field
