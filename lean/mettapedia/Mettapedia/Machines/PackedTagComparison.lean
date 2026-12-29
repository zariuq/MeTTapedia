module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic

/-!
# Comparing packed tags without borrowing between lanes

A lane contains one tag. Subtracting a word of ones directly from
a word of differences is a test for existence of a zero lane, but
a borrow can spoil the identities of the matching lanes. Set the
high bit of every lane before subtracting and retain a high bit only
where both the original and the decremented high bits are clear.

Width is one plus the index of the high bit. The least significant
lane is the first element in a list. A masked complement is written
with xor, so the calculation also makes sense on natural numbers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PackedTagComparison

def pack (width : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2^width * pack width xs

def copies (width n x : Nat) : Nat := pack width (List.replicate n x)

theorem broadcast (width n x : Nat) :
    copies width n x = copies width n 1 * x := by
  induction n with
  | zero => simp [copies,pack]
  | succ n ih =>
    simp only [copies,List.replicate_succ,pack] at *
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← ih]

theorem split (f : Bool → Bool → Bool) (no : f false false = false)
    {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (m n : Nat) :
    Nat.bitwise f (x + 2^w * m) (y + 2^w * n) =
      Nat.bitwise f x y + 2^w * Nat.bitwise f m n := by
  have times := Nat.mod_add_div (Nat.bitwise f (x + 2^w * m) (y + 2^w * n)) (2^w)
  rw [Nat.bitwise_mod_two_pow no, Nat.bitwise_div_two_pow no,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.zero_add, Nat.zero_add,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at times
  exact times.symm

theorem separate (op : Nat → Nat → Nat) (f : Bool → Bool → Bool)
    (no : f false false = false)
    (bits : ∀ a b i, (op a b).testBit i = f (a.testBit i) (b.testBit i))
    {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (m n : Nat) :
    op (x + 2^w * m) (y + 2^w * n) = op x y + 2^w * op m n := by
  have eq : op = Nat.bitwise f := by
    funext a b
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bits, Nat.testBit_bitwise no]
  rw [eq]
  exact split f no hx hy m n

theorem xor_split {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (m n : Nat) :
    (x + 2^w * m) ^^^ (y + 2^w * n) = (x ^^^ y) + 2^w * (m ^^^ n) :=
  separate (· ^^^ ·) Bool.xor rfl (by intros; simp) hx hy m n

theorem or_split {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (m n : Nat) :
    (x + 2^w * m) ||| (y + 2^w * n) = (x ||| y) + 2^w * (m ||| n) :=
  separate (· ||| ·) (· || ·) rfl (by intros; simp) hx hy m n

theorem and_split {w x y : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (m n : Nat) :
    (x + 2^w * m) &&& (y + 2^w * n) = (x &&& y) + 2^w * (m &&& n) :=
  separate (· &&& ·) (· && ·) rfl (by intros; simp) hx hy m n

theorem high (k : Nat) : 2^k < (2:Nat)^(k+1) := by
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos k
  omega

theorem top (k x : Nat) : x &&& 2^k = if x.testBit k then 2^k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases same : k = i
  · subst i
    cases h : x.testBit k <;> simp [h,Nat.testBit_and]
  · cases h : x.testBit k <;> simp [Nat.testBit_and,same]

theorem lane {k x : Nat} (hx : x < 2^(k+1)) :
    2^k ^^^ ((((x ||| 2^k) - 1) ||| x) &&& 2^k) =
      if x = 0 then 2^k else 0 := by
  have pos := Nat.two_pow_pos k
  rw [top, Nat.testBit_or]
  by_cases low : x < 2^k
  · rw [Nat.or_two_pow_eq_add_of_lt low, Nat.testBit_lt_two_pow low, Bool.or_false]
    by_cases zero : x = 0
    · subst x
      simp [Nat.testBit_lt_two_pow (i := k) (x := 2^k-1) (by omega)]
    · have range : x + 2^k - 1 < 2^(k+1) := by rw [Nat.pow_succ]; omega
      rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) range]
      simp [zero]
  · have ne : x ≠ 0 := by omega
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt low) hx]
    simp [ne]

/-- A word of high bits and a word of low bits define the entire
comparison. There is no branch on a particular lane or tag. -/
def flags (k n word : Nat) : Nat :=
  let highs := copies (k+1) n (2^k)
  let ones := copies (k+1) n 1
  highs ^^^ ((((word ||| highs) - ones) ||| word) &&& highs)

def fits (w : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x < 2 ^ w

theorem copies_succ (w n x : Nat) :
    copies w (n+1) x = x + 2^w * copies w n x := by
  simp only [copies,List.replicate_succ,pack]

theorem pack_bound {w : Nat} {xs : List Nat} (valid : fits w xs) :
    pack w xs < (2^w)^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp valid
    rw [pack,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (2^w)]
    have bound := Nat.mul_le_mul_left (2^w) (show pack w xs + 1 ≤ (2^w)^xs.length from ih rest)
    rw [Nat.mul_add,Nat.mul_one] at bound
    omega

theorem copies_ones_le_high (k n : Nat) :
    copies (k+1) n 1 ≤ copies (k+1) n (2^k) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [copies_succ,copies_succ]
    exact Nat.add_le_add (Nat.two_pow_pos k) (Nat.mul_le_mul_left _ ih)

theorem no_borrow {k x : Nat} (hx : x < 2^(k+1)) (n rest : Nat) :
    ((x + 2^(k+1) * rest) ||| copies (k+1) (n+1) (2^k)) - copies (k+1) (n+1) 1 =
      ((x ||| 2^k) - 1) + 2^(k+1) * ((rest ||| copies (k+1) n (2^k)) - copies (k+1) n 1) := by
  rw [copies_succ,copies_succ,or_split hx (high k),Nat.mul_sub]
  have low : 1 ≤ x ||| 2^k := Nat.le_trans (Nat.two_pow_pos k) Nat.right_le_or
  have high := Nat.mul_le_mul_left (2^(k+1))
    (show copies (k+1) n 1 ≤ rest ||| copies (k+1) n (2^k)
      from Nat.le_trans (copies_ones_le_high k n) Nat.right_le_or)
  omega

theorem flags_cons {k x : Nat} (hx : x < 2^(k+1)) (n rest : Nat) :
    flags k (n+1) (x + 2^(k+1) * rest) =
      (if x = 0 then 2^k else 0) + 2^(k+1) * flags k n rest := by
  have low : (x ||| 2^k) - 1 < 2^(k+1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.or_lt_two_pow hx (high k))
  unfold flags
  dsimp only
  rw [no_borrow hx, copies_succ (k+1) n (2^k), or_split low hx,
    and_split (Nat.or_lt_two_pow low hx) (high k), xor_split (high k) (Nat.and_lt_two_pow _ (high k)),
    lane hx]

theorem different_zero (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x ^^^ (y ^^^ y) := by simp
      _ = y := by rw [← Nat.xor_assoc,h,Nat.zero_xor]
  · rintro rfl
    simp

/-- All lanes are compared against the same query. There are no
false negatives or extra hits, even in adjacent zero lanes. -/
theorem parallel {k q : Nat} {xs : List Nat} (valid : fits (k+1) xs) (query : q < 2^(k+1)) :
    flags k xs.length (pack (k+1) xs ^^^ copies (k+1) xs.length q) =
      pack (k+1) (xs.map fun x => if x = q then 2^k else 0) := by
  induction xs with
  | nil => simp [pack,flags,copies]
  | cons x xs ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp valid
    rw [pack,List.length_cons,copies_succ,xor_split here query,flags_cons (Nat.xor_lt_two_pow here query)]
    simp only [different_zero,ih rest,List.map_cons,pack]

/-- A fixed-width word suffices for the broadcast and its gated
subtraction. No high bit falls outside the last lane. -/
theorem mask_bound {k q : Nat} {xs : List Nat} (valid : fits (k+1) xs) (query : q < 2^(k+1)) :
    flags k xs.length (pack (k+1) xs ^^^ copies (k+1) xs.length q) < (2^(k+1))^xs.length := by
  rw [parallel valid query, ← List.length_map (f := fun x => if x = q then 2^k else 0) (as := xs)]
  apply pack_bound
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  split
  · exact high k
  · exact Nat.two_pow_pos _

theorem packed_at {w : Nat} {xs : List Nat} (valid : fits w xs) (i : Nat) :
    pack w xs / (2^w)^i % 2^w = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp valid
    cases i with
    | zero => simp [pack, Nat.mod_eq_of_lt here]
    | succ i =>
      rw [pack,Nat.pow_succ',← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
        Nat.div_eq_of_lt here, Nat.zero_add,List.getElem?_cons_succ]
      exact ih rest i

/-- Missing lanes read as zero. A zero-padded tail has no false match
when the sought fingerprint is nonzero. -/
theorem lane_iff {k q : Nat} {xs : List Nat} (valid : fits (k+1) xs) (query : q < 2^(k+1)) (i : Nat) :
    flags k xs.length (pack (k+1) xs ^^^ copies (k+1) xs.length q) / (2^(k+1))^i % 2^(k+1) = 2^k ↔
    xs[i]? = some q := by
  let f := fun x => if x = q then 2^k else 0
  have bounded : fits (k+1) (xs.map f) := by
    intro x h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    unfold f
    split
    · exact high k
    · exact Nat.two_pow_pos _
  rw [parallel valid query, packed_at bounded, List.getElem?_map]
  cases xs[i]? with
  | none => simp [Nat.ne_of_lt (Nat.two_pow_pos k)]
  | some a =>
    by_cases same : a = q <;> simp [same,f,Nat.ne_of_lt (Nat.two_pow_pos k)]

/-- Collect the four high bits in the low nibble. Reduction modulo
2^64 makes the truncation in word multiplication explicit. -/
def gather (mask : Nat) : Nat :=
  (mask / 2^15 * 0x0001000200040008 % 2^64) / 2^48 % 16

/-- A low zero followed by a one exposes a borrow across the lane
boundary in a subtraction without the high-bit guard. -/
theorem borrow_example :
    (((0x10000 + 0x0100 : Nat) - 0x0101) &&& (0x8080 ^^^ (0x0100 &&& 0x8080))) = 0x8080 ∧
    flags 7 2 0x0100 = 0x0080 := by
  decide +kernel

/-- The mask can be read one bit at a time, independently of the
choice of packing or the order in which the hits are visited. -/
def bitmap (q : Nat) (xs : List Nat) : Nat :=
  pack 1 (xs.map fun x => if x = q then 1 else 0)

theorem fits_bits (q : Nat) (xs : List Nat) :
    fits 1 (xs.map fun x => if x = q then 1 else 0) := by
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  split <;> decide

theorem bitmap_bound (q : Nat) (xs : List Nat) : bitmap q xs < 2 ^ xs.length := by
  simpa only [bitmap, List.length_map, Nat.pow_one] using pack_bound (fits_bits q xs)

theorem match_iff (q : Nat) (xs : List Nat) (i : Nat) :
    bitmap q xs / 2^i % 2 = 1 ↔ xs[i]? = some q := by
  unfold bitmap
  have lane := packed_at (fits_bits q xs) i
  rw [Nat.pow_one,List.getElem?_map] at lane
  rw [lane]
  cases xs[i]? with
  | none => simp
  | some a => by_cases same : a = q <;> simp [same]

theorem bitmap_cons (q x : Nat) (xs : List Nat) :
    bitmap q (x :: xs) = (if x = q then 1 else 0) + 2 * bitmap q xs := rfl

theorem bitmap_append (q : Nat) (xs ys : List Nat) :
    bitmap q (xs ++ ys) = bitmap q xs + 2 ^ xs.length * bitmap q ys := by
  induction xs with
  | nil => simp [bitmap,pack]
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, bitmap_cons, bitmap_cons, ih,
      Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,Nat.add_assoc]

/-- Independently produced masks can be concatenated with a shift
and bitwise or. This also applies to a short final group. -/
theorem append_or (q : Nat) (xs ys : List Nat) :
    bitmap q (xs ++ ys) = bitmap q xs ||| (2 ^ xs.length * bitmap q ys) := by
  have sep := or_split (bitmap_bound q xs) (Nat.two_pow_pos xs.length) 0 (bitmap q ys)
  rw [bitmap_append]
  simpa using sep.symm

def compareWord (q : Nat) (xs : List Nat) : Nat :=
  flags 15 xs.length (pack 16 xs ^^^ copies 16 xs.length q)

def upper (mask : Nat) : Nat :=
  ((mask / 2^15 * 0x0001000200040008 % 2^64) / 2^44) &&& 0xf0

def lastPair (mask : Nat) : Nat :=
  ((mask / 2^7) &&& 0x100) ||| ((mask / 2^22) &&& 0x200)

theorem nibbles {a b c d q : Nat} (valid : fits 16 [a,b,c,d]) (query : q < 2^16) :
    let m := compareWord q [a,b,c,d]
    gather m = bitmap q [a,b,c,d] ∧ upper m = 16 * bitmap q [a,b,c,d] := by
  dsimp only [compareWord]
  rw [parallel (k := 15) valid query]
  by_cases ha : a = q <;> by_cases hb : b = q <;>
    by_cases hc : c = q <;> by_cases hd : d = q <;>
    simp only [bitmap,List.map_cons,List.map_nil,ha,hb,hc,hd,↓reduceIte] <;> decide +kernel

theorem final_pair {a b q : Nat} (valid : fits 16 [a,b]) (query : q < 2^16) :
    lastPair (compareWord q [a,b]) = 256 * bitmap q [a,b] := by
  unfold compareWord
  rw [parallel (k := 15) valid query]
  by_cases ha : a = q <;> by_cases hb : b = q <;>
    simp only [bitmap,List.map_cons,List.map_nil,ha,hb,↓reduceIte] <;> decide +kernel

/-- Two full words and a half word. The result is a bitmap of
candidates for a full key check. Tags may collide. -/
def ten (q : Nat) (first second tail : List Nat) : Nat :=
  gather (compareWord q first) ||| upper (compareWord q second) ||| lastPair (compareWord q tail)

theorem ten_exact {a b c d e f g h i j q : Nat}
    (valid : fits 16 [a,b,c,d,e,f,g,h,i,j]) (query : q < 2^16) :
    ten q [a,b,c,d] [e,f,g,h] [i,j] = bitmap q [a,b,c,d,e,f,g,h,i,j] := by
  have blocks : fits 16 [a,b,c,d] ∧ fits 16 [e,f,g,h] ∧ fits 16 [i,j] := by
    simpa only [fits,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,and_assoc] using valid
  rw [ten, (nibbles blocks.1 query).1, (nibbles blocks.2.1 query).2, final_pair blocks.2.2 query]
  have low := append_or q [a,b,c,d] [e,f,g,h]
  have high := append_or q ([a,b,c,d] ++ [e,f,g,h]) [i,j]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reducePow] at low high
  simp only [← low, ← high]
  simp only [List.cons_append, List.nil_append]

/-- A partially occupied group can be scanned with the same full
instruction when its suffix is zero and real queries are nonzero. -/
theorem scan_padded {q : Nat} (nonzero : q ≠ 0) (xs : List Nat) (n i : Nat) :
    bitmap q (xs ++ List.replicate n 0) / 2^i % 2 = 1 ↔ xs[i]? = some q := by
  have empty : bitmap q (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, bitmap_cons, ih, ite_eq_right (Ne.symm nonzero)]
  rw [bitmap_append,empty,Nat.mul_zero,Nat.add_zero,match_iff]

theorem zero_query_control : bitmap 0 ([1] ++ List.replicate 1 0) = 2 ∧
    bitmap 0 [1] = 0 := by decide +kernel

end Mettapedia.Machines.PackedTagComparison
