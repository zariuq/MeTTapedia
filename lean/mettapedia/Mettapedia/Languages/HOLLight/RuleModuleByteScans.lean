module

public import Mettapedia.Languages.HOLLight.RuleModuleReader

/-!
# Generic byte-scan and word-conversion block bindings

Proves the soundness of the generic `rulec` components over `word`, `nat`, `slices`, and `bytes`
representations (`rc_slices.h`, `rc_slices.c`, `rc_nat.h`, `rc_bytes.h`):

* `(word-to-nat)`: 8-bit word to natural conversion (`wordToNat_binding`).
* `(nat-le YES NO)`: natural `≤` test (`natLe_binding`).
* `(slice-to-bytes)`: bulk conversion from a `slices` value to an interned `bytes` value
  (`sliceToBytes_binding`).
* `(bytes-take TAKEN NEED)` on immediate `Nat` (`bytesTakeNat_binding`).
* `(bytes-take-bytes)`: direct interning of an `n`-byte slice prefix (`bytesTakeBytes_binding`).
* `(bytes-reject-byte BYTE OK ERR [ERR_TAG])`: `memchr`-backed scan rejecting a byte
  (`bytesRejectByte_binding`).
* `(bytes-drop-while M0 M1 M2 M3)` and `(bytes-span M0 M1 M2 M3 PAIR)`: 256-bit byte-class
  prefix scans (`bytesDropWhile_binding`, `bytesSpan_binding`), plus the single-stop-byte
  `memchr` specialization (`spanMaskIdx_eq_findByteIdx`).
* `(bytes-check-utf8 BAD_LO BAD_HI OK ...)`: strict RFC 3629 UTF-8 and forbidden-ASCII-mask
  validation (`bytesCheckUtf8_binding`).

Every theorem is parameterized by the generic byte/slice models in `RuleModuleReader` so any
text or binary GSLT reader (MM0, Megalodon, TPTP, etc.) can bind these components directly.
-/

@[expose] public section

namespace Mettapedia.Languages.HOLLight.RuleModuleByteScans

open Mettapedia.Languages.HOLLight.RuleModuleReader

/-! ## 1. `(word-to-nat)` -/

/-- Value of a 4-bit nibble `(x3, x2, x1, x0)` (MSB first). -/
def nib4Val (x3 x2 x1 x0 : Bit) : Nat :=
  8 * x3.val + 4 * x2.val + 2 * x1.val + x0.val

/-- The nibble-unpacking specification of `byte.to-nat` on an 8-bit `Byte`. -/
def wordToNatRule : Byte → Nat
  | .byte8 b7 b6 b5 b4 b3 b2 b1 b0 =>
    16 * nib4Val b7 b6 b5 b4 + nib4Val b3 b2 b1 b0

theorem wordToNatRule_eq_val (b : Byte) : wordToNatRule b = b.val := by
  obtain ⟨b7, b6, b5, b4, b3, b2, b1, b0⟩ := b
  cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;>
    cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> rfl

/-- **`(word-to-nat)`**: on any 8-bit immediate word `v < 256`, the rule-level conversion equals
`v` (so the immediate-`Nat` glue `return a0;` and binary-`Nat` glue `rc_bn_from_u64(v)` agree
with the rules). -/
theorem wordToNat_binding {v : Nat} (hv : v < 256) :
    wordToNatRule (Byte.ofWord v) = v ∧
      BinNat.ofNat (wordToNatRule (Byte.ofWord v)) = BinNat.ofNat v := by
  have h : wordToNatRule (Byte.ofWord v) = v := by
    rw [wordToNatRule_eq_val, Byte.val_ofWord v hv]
  exact ⟨h, congrArg BinNat.ofNat h⟩

/-! ## 2. `(nat-le YES NO)` -/

/-- The rule-level `≤` test `!(b < a)`. -/
def natLeRule (a b : Nat) : Bool := !(decide (b < a))

/-- **`(nat-le YES NO)`**: `natLeRule a b = decide (a ≤ b)` on every pair of naturals, and
equivalently `Cmp.ofNats a b ≠ .greater ↔ a ≤ b`. -/
theorem natLe_binding (a b : Nat) :
    natLeRule a b = decide (a ≤ b) ∧
      (Cmp.ofNats a b ≠ .greater ↔ a ≤ b) := by
  refine ⟨?_, ?_⟩
  · unfold natLeRule
    by_cases h : a ≤ b
    · have hlt : ¬ (b < a) := Nat.not_lt.mpr h
      simp [h, hlt]
    · have hlt : b < a := Nat.lt_of_not_le h
      simp [h, hlt]
  · unfold Cmp.ofNats
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]
      exact ⟨fun _ => Nat.le_of_lt hlt, fun _ h => by cases h⟩
    · by_cases heq : a = b
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact ⟨fun _ => Nat.le_refl a, fun _ h => by cases h⟩
      · simp only [hlt, heq, ↓reduceIte]
        exact ⟨fun h => absurd rfl h, fun hle => absurd hle (by omega)⟩

/-! ## 3. `(slice-to-bytes)` -/

/-- Rule-level recursive conversion from `Bytes` (`b.nil` / `b.cons`) to a list of raw bytes
(`Sym` / `RC_REP_BYTES` content). -/
def bytesToU8List : Bytes → List UInt8
  | .nil => []
  | .cons b rest => UInt8.ofNat b.val :: bytesToU8List rest

theorem bytesToU8List_ofList_map (xs : List UInt8) :
    bytesToU8List (.ofList (xs.map Byte.ofU8)) = xs := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, Bytes.ofList, bytesToU8List, Byte.val_ofU8, UInt8.ofNat_toNat, ih]

/-- **`(slice-to-bytes)`**: converting a valid slice via `rc_intern_bytes(rc_sl_data(x), rc_sl_length(x))`
yields the exact byte list computed by the recursive rules on `readBytes buf x`. -/
theorem sliceToBytes_binding (buf : List UInt8) (x : Slice) :
    bytesToU8List (readBytes buf x) = content buf x :=
  bytesToU8List_ofList_map (content buf x)

/-! ## 4. `(bytes-take TAKEN NEED)` on immediate `Nat` -/

/-- Rule-level recursive prefix split `bytes.take n bs`. -/
inductive BytesTakeNat : Nat → Bytes → Option (Bytes × Bytes) → Prop
  | zero (bs : Bytes) : BytesTakeNat 0 bs (some (.nil, bs))
  | succNil (n : Nat) : BytesTakeNat (n + 1) .nil none
  | succConsNone (n : Nat) (b : Byte) (rest : Bytes) :
      BytesTakeNat n rest none → BytesTakeNat (n + 1) (.cons b rest) none
  | succConsSome (n : Nat) (b : Byte) (rest pfx rem : Bytes) :
      BytesTakeNat n rest (some (pfx, rem)) →
      BytesTakeNat (n + 1) (.cons b rest) (some (.cons b pfx, rem))

def bytesTakeNatFn : Nat → Bytes → Option (Bytes × Bytes)
  | 0, bs => some (.nil, bs)
  | _ + 1, .nil => none
  | n + 1, .cons b rest =>
    match bytesTakeNatFn n rest with
    | none => none
    | some (pfx, rem) => some (.cons b pfx, rem)

theorem bytesTakeNat_of_fn : ∀ (n : Nat) (bs : Bytes), BytesTakeNat n bs (bytesTakeNatFn n bs)
  | 0, bs => .zero bs
  | n + 1, .nil => .succNil n
  | n + 1, .cons b rest => by
    simp only [bytesTakeNatFn]
    have hrec := bytesTakeNat_of_fn n rest
    cases h : bytesTakeNatFn n rest with
    | none => rw [h] at hrec; exact .succConsNone n b rest hrec
    | some pr => rw [h] at hrec; exact .succConsSome n b rest pr.1 pr.2 hrec

theorem bytesTakeNat_iff_fn {n : Nat} {bs : Bytes} {r : Option (Bytes × Bytes)} :
    BytesTakeNat n bs r ↔ r = bytesTakeNatFn n bs := by
  constructor
  · intro h
    induction h with
    | zero bs => rfl
    | succNil n => rfl
    | succConsNone n b rest _ ih => simp [bytesTakeNatFn, ← ih]
    | succConsSome n b rest pfx rem _ ih => simp [bytesTakeNatFn, ← ih]
  · intro h
    subst h
    exact bytesTakeNat_of_fn n bs

theorem bytesTakeNatFn_ofList (n : Nat) (xs : List Byte) :
    bytesTakeNatFn n (.ofList xs) =
      if n ≤ xs.length then some (.ofList (xs.take n), .ofList (xs.drop n)) else none := by
  induction n generalizing xs with
  | zero => simp [bytesTakeNatFn]
  | succ n ih =>
    cases xs with
    | nil => simp [bytesTakeNatFn, Bytes.ofList]
    | cons b rest =>
      simp only [Bytes.ofList, bytesTakeNatFn, ih rest, List.length_cons, Nat.succ_le_succ_iff]
      by_cases hle : n ≤ rest.length
      · simp [hle, List.take_succ_cons, List.drop_succ_cons]
      · simp [hle]

/-- **`(bytes-take TAKEN NEED)` on immediate `Nat`**: agrees with `rc_sl_take` / `rc_sl_drop`
when `n ≤ slLength x`, and returns `NEED` (`none`) when `n > slLength x`. -/
theorem bytesTakeNat_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (n : Nat) {r : Option (Bytes × Bytes)} :
    BytesTakeNat n (readBytes buf x) r ↔
      r = if n ≤ slLength x then some (readBytes buf (slTake x n), readBytes buf (slDrop x n))
          else none := by
  rw [bytesTakeNat_iff_fn, readBytes, bytesTakeNatFn_ofList, List.length_map, length_content hx]
  split
  · rename_i hle
    have ht := (content_slTake hx hle hbuf).1
    have hd := (content_slDrop hx hle hbuf).1
    simp only [readBytes, ht, hd, List.map_take, List.map_drop]
  · rfl

/-! ## 4b. `(bytes-take-bytes)` -/

/-- Rule-level composition of `bytes.take` and `bytes.to-sym`, returning `[]` (`sym.nil`) when
the slice has fewer than `n` bytes. -/
inductive BytesTakeBytes : Nat → Bytes → List UInt8 → Prop
  | ok (n : Nat) (bs pfx rem : Bytes) :
      BytesTakeNat n bs (some (pfx, rem)) →
      BytesTakeBytes n bs (bytesToU8List pfx)
  | need (n : Nat) (bs : Bytes) :
      BytesTakeNat n bs none →
      BytesTakeBytes n bs []

/-- Functional view of `BytesTakeBytes`. -/
def bytesTakeBytesFn (n : Nat) (bs : Bytes) : List UInt8 :=
  match bytesTakeNatFn n bs with
  | some (pfx, _) => bytesToU8List pfx
  | none => []

theorem bytesTakeBytes_iff_fn {n : Nat} {bs : Bytes} {r : List UInt8} :
    BytesTakeBytes n bs r ↔ r = bytesTakeBytesFn n bs := by
  constructor
  · intro h
    cases h with
    | ok _ _ ht =>
      have hfn := bytesTakeNat_iff_fn.mp ht
      simp [bytesTakeBytesFn, ← hfn]
    | need ht =>
      have hfn := bytesTakeNat_iff_fn.mp ht
      simp [bytesTakeBytesFn, ← hfn]
  · intro h
    subst h
    unfold bytesTakeBytesFn
    have hrec := bytesTakeNat_of_fn n bs
    cases hfn : bytesTakeNatFn n bs with
    | none =>
      rw [hfn] at hrec
      exact .need n bs hrec
    | some pr =>
      rw [hfn] at hrec
      exact .ok n bs pr.1 pr.2 hrec

/-- **`(bytes-take-bytes)`**: interning the first `n` bytes of a valid slice directly via
`rc_intern_bytes(rc_sl_data(x), n)` (or empty bytes when `n > slLength x`) agrees with the
rule-level composition `bytes.take-sym` of `bytes.take` and `bytes.to-sym`. -/
theorem bytesTakeBytes_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (n : Nat) {r : List UInt8} :
    BytesTakeBytes n (readBytes buf x) r ↔
      r = if n ≤ slLength x then (content buf x).take n else [] := by
  rw [bytesTakeBytes_iff_fn, bytesTakeBytesFn]
  have htake := (bytesTakeNat_binding hx hbuf n (r := bytesTakeNatFn n (readBytes buf x))).mp
    (bytesTakeNat_of_fn n (readBytes buf x))
  rw [htake]
  by_cases hle : n ≤ slLength x
  · simp only [hle, ↓reduceIte, sliceToBytes_binding, (content_slTake hx hle hbuf).1]
  · simp only [hle, ↓reduceIte]

/-! ## 5. `(bytes-reject-byte BYTE OK ERR [ERR_TAG])` -/

/-- Rule-level recursive scan rejecting `target`: `none` means OK, `some at` means `target`
first appears at suffix `at`. -/
inductive BytesRejectByte (target : UInt8) : Bytes → Option Bytes → Prop
  | nil : BytesRejectByte target .nil none
  | hit (b : Byte) (rest : Bytes) :
      b.val = target.toNat → BytesRejectByte target (.cons b rest) (some (.cons b rest))
  | step (b : Byte) (rest : Bytes) (r : Option Bytes) :
      b.val ≠ target.toNat → BytesRejectByte target rest r → BytesRejectByte target (.cons b rest) r

/-- C-level `rc_sl_find_byte` (`memchr`) model: first index of `target`, or `xs.length`. -/
def findByteIdx (target : UInt8) : List UInt8 → Nat
  | [] => 0
  | c :: rest => if c = target then 0 else findByteIdx target rest + 1

theorem findByteIdx_le_length (target : UInt8) (xs : List UInt8) :
    findByteIdx target xs ≤ xs.length := by
  induction xs with
  | nil => simp [findByteIdx]
  | cons c rest ih =>
    simp only [findByteIdx, List.length_cons]
    split <;> omega

theorem bytesRejectByte_ofList (target : UInt8) (xs : List UInt8) {r : Option Bytes} :
    BytesRejectByte target (.ofList (xs.map Byte.ofU8)) r ↔
      r = if findByteIdx target xs = xs.length then none
          else some (.ofList ((xs.drop (findByteIdx target xs)).map Byte.ofU8)) := by
  induction xs generalizing r with
  | nil =>
    simp only [List.map_nil, Bytes.ofList, findByteIdx, List.length_nil, ↓reduceIte]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .nil
  | cons c rest ih =>
    by_cases hEq : c = target
    · subst hEq
      have hv : (Byte.ofU8 c).val = c.toNat := Byte.val_ofU8 c
      simp only [List.map_cons, Bytes.ofList, findByteIdx, ↓reduceIte, List.length_cons,
        Nat.zero_ne_add_one, List.drop_zero]
      constructor
      · intro h
        cases h with
        | hit _ _ _ => rfl
        | step _ _ _ hne _ => exact absurd hv hne
      · intro h; subst h; exact .hit _ _ hv
    · have hv : (Byte.ofU8 c).val ≠ target.toNat := by
        rw [Byte.val_ofU8]
        intro he; exact hEq (UInt8.toNat_inj.mp he)
      simp only [List.map_cons, Bytes.ofList, findByteIdx, hEq, ↓reduceIte, List.length_cons,
        Nat.add_right_cancel_iff, List.drop_succ_cons]
      constructor
      · intro h
        cases h with
        | hit _ _ he => exact absurd he hv
        | step _ _ _ _ hrec => exact ih.mp hrec
      · intro h
        exact .step _ _ _ hv (ih.mpr h)

/-- **`(bytes-reject-byte BYTE OK ERR [ERR_TAG])`**: `rc_sl_find_byte` + `rc_sl_drop` agrees
with the recursive byte-rejection rules on every valid slice. -/
theorem bytesRejectByte_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (target : UInt8) {r : Option Bytes} :
    BytesRejectByte target (readBytes buf x) r ↔
      r = let i := findByteIdx target (content buf x)
          if i = slLength x then none else some (readBytes buf (slDrop x i)) := by
  rw [readBytes, bytesRejectByte_ofList, length_content hx]
  have hle : findByteIdx target (content buf x) ≤ slLength x := by
    rw [← length_content hx]; exact findByteIdx_le_length target (content buf x)
  have hd := (content_slDrop hx hle hbuf).1
  simp only [readBytes, hd]

/-! ## 6. `(bytes-drop-while M0 M1 M2 M3)` and `(bytes-span M0 M1 M2 M3 PAIR)` -/

/-- 256-bit byte-class membership test `(mask[b >> 6] >> (b & 63)) & 1`. -/
def maskContains (m0 m1 m2 m3 : UInt64) (b : UInt8) : Bool :=
  let n := b.toNat
  let word :=
    match n / 64 with
    | 0 => m0
    | 1 => m1
    | 2 => m2
    | _ => m3
  ((word.toNat >>> (n % 64)) &&& 1) != 0

/-- C-level `rc_sl_span_mask` model for an arbitrary byte predicate `P`. -/
def spanMaskIdx (P : UInt8 → Bool) : List UInt8 → Nat
  | [] => 0
  | c :: rest => if P c then spanMaskIdx P rest + 1 else 0

theorem spanMaskIdx_le_length (P : UInt8 → Bool) (xs : List UInt8) :
    spanMaskIdx P xs ≤ xs.length := by
  induction xs with
  | nil => simp [spanMaskIdx]
  | cons c rest ih =>
    simp only [spanMaskIdx, List.length_cons]
    split <;> omega

/-- Single-stop-byte `memchr` specialization: when a mask accepts every byte except `stop`,
`rc_sl_span_mask` and `rc_sl_find_byte(stop)` return the exact same prefix length. -/
theorem spanMaskIdx_eq_findByteIdx (P : UInt8 → Bool) (stop : UInt8)
    (hP : ∀ b, P b = (b != stop)) (xs : List UInt8) :
    spanMaskIdx P xs = findByteIdx stop xs := by
  induction xs with
  | nil => rfl
  | cons c rest ih =>
    simp only [spanMaskIdx, findByteIdx, hP c]
    by_cases h : c = stop
    · simp [h]
    · simp [h, ih]

/-- Rule-level recursive `bytes.drop-while` for predicate `P`. -/
inductive BytesDropWhile (P : UInt8 → Bool) : Bytes → Bytes → Prop
  | nil : BytesDropWhile P .nil .nil
  | stop (b : Byte) (rest : Bytes) :
      P (UInt8.ofNat b.val) = false → BytesDropWhile P (.cons b rest) (.cons b rest)
  | skip (b : Byte) (rest r : Bytes) :
      P (UInt8.ofNat b.val) = true → BytesDropWhile P rest r → BytesDropWhile P (.cons b rest) r

theorem bytesDropWhile_ofList (P : UInt8 → Bool) (xs : List UInt8) {r : Bytes} :
    BytesDropWhile P (.ofList (xs.map Byte.ofU8)) r ↔
      r = .ofList ((xs.drop (spanMaskIdx P xs)).map Byte.ofU8) := by
  induction xs generalizing r with
  | nil =>
    simp only [List.map_nil, Bytes.ofList, spanMaskIdx, List.drop_zero]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .nil
  | cons c rest ih =>
    have hc : UInt8.ofNat (Byte.ofU8 c).val = c := by rw [Byte.val_ofU8, UInt8.ofNat_toNat]
    simp only [List.map_cons, Bytes.ofList, spanMaskIdx]
    cases hPc : P c
    · simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero, List.map_cons, Bytes.ofList]
      have hPc' : P (UInt8.ofNat (Byte.ofU8 c).val) = false := by rw [hc]; exact hPc
      constructor
      · intro h
        cases h with
        | stop _ _ _ => rfl
        | skip _ _ _ ht _ => rw [hPc'] at ht; cases ht
      · intro h; subst h; exact .stop _ _ hPc'
    · simp only [↓reduceIte, List.drop_succ_cons]
      have hPc' : P (UInt8.ofNat (Byte.ofU8 c).val) = true := by rw [hc]; exact hPc
      constructor
      · intro h
        cases h with
        | stop _ _ hf => rw [hPc'] at hf; cases hf
        | skip _ _ _ _ hrec => exact ih.mp hrec
      · intro h; exact .skip _ _ _ hPc' (ih.mpr h)

/-- **`(bytes-drop-while M0 M1 M2 M3)`**: `rc_sl_drop(x, spanMaskIdx P x)` agrees with the
recursive `drop-while` rules on every valid slice. -/
theorem bytesDropWhile_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (P : UInt8 → Bool) {r : Bytes} :
    BytesDropWhile P (readBytes buf x) r ↔
      r = readBytes buf (slDrop x (spanMaskIdx P (content buf x))) := by
  rw [readBytes, bytesDropWhile_ofList]
  have hle : spanMaskIdx P (content buf x) ≤ slLength x := by
    rw [← length_content hx]; exact spanMaskIdx_le_length P (content buf x)
  have hd := (content_slDrop hx hle hbuf).1
  simp only [readBytes, hd]

/-- Rule-level recursive `bytes.span` for predicate `P`. -/
inductive BytesSpan (P : UInt8 → Bool) : Bytes → Bytes × Bytes → Prop
  | nil : BytesSpan P .nil (.nil, .nil)
  | stop (b : Byte) (rest : Bytes) :
      P (UInt8.ofNat b.val) = false → BytesSpan P (.cons b rest) (.nil, .cons b rest)
  | take (b : Byte) (rest pfx rem : Bytes) :
      P (UInt8.ofNat b.val) = true →
      BytesSpan P rest (pfx, rem) →
      BytesSpan P (.cons b rest) (.cons b pfx, rem)

theorem bytesSpan_ofList (P : UInt8 → Bool) (xs : List UInt8) {r : Bytes × Bytes} :
    BytesSpan P (.ofList (xs.map Byte.ofU8)) r ↔
      r = (.ofList ((xs.take (spanMaskIdx P xs)).map Byte.ofU8),
           .ofList ((xs.drop (spanMaskIdx P xs)).map Byte.ofU8)) := by
  induction xs generalizing r with
  | nil =>
    simp only [List.map_nil, Bytes.ofList, spanMaskIdx, List.take_zero, List.drop_zero]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .nil
  | cons c rest ih =>
    have hc : UInt8.ofNat (Byte.ofU8 c).val = c := by rw [Byte.val_ofU8, UInt8.ofNat_toNat]
    simp only [List.map_cons, Bytes.ofList, spanMaskIdx]
    cases hPc : P c
    · simp only [Bool.false_eq_true, ↓reduceIte, List.take_zero, List.drop_zero,
        List.map_nil, List.map_cons, Bytes.ofList]
      have hPc' : P (UInt8.ofNat (Byte.ofU8 c).val) = false := by rw [hc]; exact hPc
      constructor
      · intro h
        cases h with
        | stop _ _ _ => rfl
        | take _ _ _ _ ht _ => rw [hPc'] at ht; cases ht
      · intro h; subst h; exact .stop _ _ hPc'
    · simp only [↓reduceIte, List.take_succ_cons, List.drop_succ_cons, List.map_cons, Bytes.ofList]
      have hPc' : P (UInt8.ofNat (Byte.ofU8 c).val) = true := by rw [hc]; exact hPc
      constructor
      · intro h
        cases h with
        | stop _ _ hf => rw [hPc'] at hf; cases hf
        | take _ _ pfx rem _ hrec =>
          have heq := ih.mp hrec
          cases heq
          rfl
      · intro h
        subst h
        exact .take _ _ _ _ hPc' (ih.mpr rfl)

/-- **`(bytes-span M0 M1 M2 M3 PAIR)`**: `(rc_sl_take(x, i), rc_sl_drop(x, i))` agrees with the
recursive `span` rules on every valid slice. -/
theorem bytesSpan_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (P : UInt8 → Bool) {r : Bytes × Bytes} :
    BytesSpan P (readBytes buf x) r ↔
      r = let i := spanMaskIdx P (content buf x)
          (readBytes buf (slTake x i), readBytes buf (slDrop x i)) := by
  rw [readBytes, bytesSpan_ofList]
  have hle : spanMaskIdx P (content buf x) ≤ slLength x := by
    rw [← length_content hx]; exact spanMaskIdx_le_length P (content buf x)
  have ht := (content_slTake hx hle hbuf).1
  have hd := (content_slDrop hx hle hbuf).1
  simp only [readBytes, ht, hd]

/-! ## 7. `(bytes-check-utf8 BAD_LO BAD_HI OK ...)` -/

/-- Outcome of UTF-8 + forbidden-ASCII-mask validation (rule level). -/
inductive Utf8Outcome
  | ok
  | badAscii (atSlice : Bytes)
  | badUtf8 (atSlice : Bytes)
  deriving DecidableEq, Repr

/-- Outcome of the C index loop `rc_sl_check_utf8`. -/
inductive Utf8IdxRes
  | ok
  | badAscii (pos : Nat)
  | badUtf8 (pos : Nat)
  deriving DecidableEq, Repr

/-- ASCII forbidden-bitmask test (`b < 128`). -/
def isBadAscii (badLo badHi : UInt64) (b : UInt8) : Bool :=
  let n := b.toNat
  let word := if n < 64 then badLo else badHi
  ((word.toNat >>> (n % 64)) &&& 1) != 0

/-- Continuation byte predicate `0x80 ≤ b ≤ 0xBF` (`(b & 0xC0) == 0x80`). -/
def isUtf8Cont (b : UInt8) : Bool :=
  decide (0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF)

theorem isUtf8Cont_eq_mask (b : UInt8) :
    isUtf8Cont b = ((b.toNat &&& 0xC0) == 0x80) := by
  have h : ∀ (u : UInt8), decide (0x80 ≤ u.toNat ∧ u.toNat ≤ 0xBF) = ((u.toNat &&& 0xC0) == 0x80) := by
    decide +kernel
  exact h b

/-- One RFC 3629 multi-byte step on a non-ASCII leading byte (`b ≥ 0x80`): returns the remaining
list after consuming 2, 3, or 4 bytes, or `none` if invalid or truncated. -/
def utf8MultiStep : List UInt8 → Option (List UInt8)
  | b :: rest =>
    let n := b.toNat
    if 0xC2 ≤ n ∧ n ≤ 0xDF then
      match rest with
      | b1 :: r1 => if isUtf8Cont b1 then some r1 else none
      | _ => none
    else if n = 0xE0 then
      match rest with
      | b1 :: b2 :: r2 =>
        if 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF ∧ isUtf8Cont b2 then some r2 else none
      | _ => none
    else if (0xE1 ≤ n ∧ n ≤ 0xEC) ∨ (0xEE ≤ n ∧ n ≤ 0xEF) then
      match rest with
      | b1 :: b2 :: r2 =>
        if isUtf8Cont b1 ∧ isUtf8Cont b2 then some r2 else none
      | _ => none
    else if n = 0xED then
      match rest with
      | b1 :: b2 :: r2 =>
        if 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F ∧ isUtf8Cont b2 then some r2 else none
      | _ => none
    else if n = 0xF0 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF ∧ isUtf8Cont b2 ∧ isUtf8Cont b3 then some r3 else none
      | _ => none
    else if 0xF1 ≤ n ∧ n ≤ 0xF3 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if isUtf8Cont b1 ∧ isUtf8Cont b2 ∧ isUtf8Cont b3 then some r3 else none
      | _ => none
    else if n = 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F ∧ isUtf8Cont b2 ∧ isUtf8Cont b3 then some r3 else none
      | _ => none
    else
      none
  | [] => none

theorem utf8MultiStep_drop {xs rem : List UInt8} (h : utf8MultiStep xs = some rem) :
    ∃ k, 2 ≤ k ∧ k ≤ 4 ∧ k ≤ xs.length ∧ rem = xs.drop k := by
  cases xs with
  | nil => simp [utf8MultiStep] at h
  | cons b rest =>
    simp only [utf8MultiStep] at h
    split at h
    · cases rest with
      | nil => simp at h
      | cons b1 r1 =>
        simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨2, by omega, by omega, by simp, rfl⟩
    · split at h
      · cases rest with
        | nil => simp at h
        | cons b1 r1 =>
          cases r1 with
          | nil => simp at h
          | cons b2 r2 =>
            simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨3, by omega, by omega, by simp, rfl⟩
      · split at h
        · cases rest with
          | nil => simp at h
          | cons b1 r1 =>
            cases r1 with
            | nil => simp at h
            | cons b2 r2 =>
              simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨3, by omega, by omega, by simp, rfl⟩
        · split at h
          · cases rest with
            | nil => simp at h
            | cons b1 r1 =>
              cases r1 with
              | nil => simp at h
              | cons b2 r2 =>
                simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨3, by omega, by omega, by simp, rfl⟩
          · split at h
            · cases rest with
              | nil => simp at h
              | cons b1 r1 =>
                cases r1 with
                | nil => simp at h
                | cons b2 r2 =>
                  cases r2 with
                  | nil => simp at h
                  | cons b3 r3 =>
                    simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨4, by omega, by omega, by simp, rfl⟩
            · split at h
              · cases rest with
                | nil => simp at h
                | cons b1 r1 =>
                  cases r1 with
                  | nil => simp at h
                  | cons b2 r2 =>
                    cases r2 with
                    | nil => simp at h
                    | cons b3 r3 =>
                      simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨4, by omega, by omega, by simp, rfl⟩
              · split at h
                · cases rest with
                  | nil => simp at h
                  | cons b1 r1 =>
                    cases r1 with
                    | nil => simp at h
                    | cons b2 r2 =>
                      cases r2 with
                      | nil => simp at h
                      | cons b3 r3 =>
                        simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨4, by omega, by omega, by simp, rfl⟩
                · simp at h

theorem utf8MultiStep_length_lt {xs rem : List UInt8} (h : utf8MultiStep xs = some rem) :
    rem.length < xs.length := by
  obtain ⟨k, hk2, _, hkle, rfl⟩ := utf8MultiStep_drop h
  rw [List.length_drop]
  omega

/-- Rule-level UTF-8 + forbidden-ASCII-mask validation over a byte list (structurally recursive
on `fuel`; exact once `fuel ≥ xs.length`). -/
def checkUtf8ListAux (badLo badHi : UInt64) : Nat → List UInt8 → Utf8Outcome
  | _, [] => .ok
  | 0, _ => .ok
  | fuel + 1, b :: rest =>
    if b.toNat < 0x80 then
      if isBadAscii badLo badHi b then .badAscii (.ofList ((b :: rest).map Byte.ofU8))
      else checkUtf8ListAux badLo badHi fuel rest
    else
      match utf8MultiStep (b :: rest) with
      | none => .badUtf8 (.ofList ((b :: rest).map Byte.ofU8))
      | some rem => checkUtf8ListAux badLo badHi fuel rem

theorem checkUtf8ListAux_congr (badLo badHi : UInt64) :
    ∀ (f1 f2 : Nat) (xs : List UInt8), xs.length ≤ f1 → xs.length ≤ f2 →
      checkUtf8ListAux badLo badHi f1 xs = checkUtf8ListAux badLo badHi f2 xs
  | f1, f2, [], _, _ => by cases f1 <;> cases f2 <;> rfl
  | 0, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _ :: _, _, h2 => by simp at h2
  | f1 + 1, f2 + 1, b :: rest, h1, h2 => by
    simp only [checkUtf8ListAux]
    split
    · split
      · rfl
      · exact checkUtf8ListAux_congr badLo badHi f1 f2 rest (by simp at h1; omega) (by simp at h2; omega)
    · cases hms : utf8MultiStep (b :: rest) with
      | none => rfl
      | some rem =>
        have hlt := utf8MultiStep_length_lt hms
        exact checkUtf8ListAux_congr badLo badHi f1 f2 rem (by omega) (by omega)

/-- Rule-level UTF-8 + forbidden-ASCII-mask validation over a byte list. -/
def checkUtf8List (badLo badHi : UInt64) (xs : List UInt8) : Utf8Outcome :=
  checkUtf8ListAux badLo badHi xs.length xs

/-- C-level `rc_sl_check_utf8` index-loop model (structurally recursive on `fuel`; exact once
`fuel ≥ xs.length - i`). -/
def checkUtf8IdxAux (badLo badHi : UInt64) (xs : List UInt8) : Nat → Nat → Utf8IdxRes
  | 0, _ => .ok
  | fuel + 1, i =>
    match xs.drop i with
    | [] => .ok
    | b :: rest =>
      if b.toNat < 0x80 then
        if isBadAscii badLo badHi b then .badAscii i
        else checkUtf8IdxAux badLo badHi xs fuel (i + 1)
      else
        match utf8MultiStep (b :: rest) with
        | none => .badUtf8 i
        | some rem => checkUtf8IdxAux badLo badHi xs fuel (i + ((b :: rest).length - rem.length))

def checkUtf8Idx (badLo badHi : UInt64) (xs : List UInt8) (i : Nat) : Utf8IdxRes :=
  checkUtf8IdxAux badLo badHi xs (xs.length - i) i

/-- Interpret a `Utf8IdxRes` back into a `Utf8Outcome` by slicing at the reported offset. -/
def decodeUtf8Idx (buf : List UInt8) (x : Slice) : Utf8IdxRes → Utf8Outcome
  | .ok => .ok
  | .badAscii pos => .badAscii (readBytes buf (slDrop x pos))
  | .badUtf8 pos => .badUtf8 (readBytes buf (slDrop x pos))

theorem checkUtf8IdxAux_spec (badLo badHi : UInt64) (xs : List UInt8) :
    ∀ (fuel i : Nat), i ≤ xs.length → xs.length - i ≤ fuel →
      let r := checkUtf8IdxAux badLo badHi xs fuel i
      (match r with
       | .ok => Utf8Outcome.ok
       | .badAscii pos => Utf8Outcome.badAscii (.ofList ((xs.drop pos).map Byte.ofU8))
       | .badUtf8 pos => Utf8Outcome.badUtf8 (.ofList ((xs.drop pos).map Byte.ofU8))) =
        checkUtf8ListAux badLo badHi fuel (xs.drop i) ∧
      (match r with
       | .ok => True
       | .badAscii pos => pos ≤ xs.length
       | .badUtf8 pos => pos ≤ xs.length)
  | 0, i, hi, hf => by
    have heq : i = xs.length := by omega
    subst heq
    simp [checkUtf8IdxAux, checkUtf8ListAux, List.drop_length]
  | fuel + 1, i, hi, hf => by
    simp only [checkUtf8IdxAux]
    cases hdrop : xs.drop i with
    | nil => simp [checkUtf8ListAux]
    | cons b rest =>
      have hlen_drop : xs.length - i = (b :: rest).length := by
        rw [← List.length_drop, hdrop]
      simp only [checkUtf8ListAux]
      by_cases hasc : b.toNat < 0x80
      · simp only [hasc, ↓reduceIte]
        by_cases hbad : isBadAscii badLo badHi b = true
        · simp only [hbad, ↓reduceIte]
          exact ⟨by simp [hdrop], hi⟩
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hstep : xs.drop (i + 1) = rest := by
            rw [← List.drop_drop, hdrop]; rfl
          have ih := checkUtf8IdxAux_spec badLo badHi xs fuel (i + 1) (by simp at hlen_drop; omega)
            (by simp at hlen_drop; omega)
          rw [hstep] at ih
          exact ih
      · simp only [hasc, ↓reduceIte]
        cases hms : utf8MultiStep (b :: rest) with
        | none =>
          exact ⟨by simp [hdrop], hi⟩
        | some rem =>
          obtain ⟨k, hk2, _, hkle, hrem⟩ := utf8MultiStep_drop hms
          have hk : (b :: rest).length - rem.length = k := by
            rw [hrem, List.length_drop]; omega
          have hstep : xs.drop (i + ((b :: rest).length - rem.length)) = rem := by
            rw [hk, ← List.drop_drop, hdrop, hrem]
          have ih := checkUtf8IdxAux_spec badLo badHi xs fuel
            (i + ((b :: rest).length - rem.length)) (by omega) (by omega)
          rw [hstep] at ih
          exact ih

/-- **`(bytes-check-utf8 BAD_LO BAD_HI OK ...)`**: `rc_sl_check_utf8` composed with `rc_sl_drop`
agrees with the recursive RFC 3629 + forbidden-ASCII-mask specification on every valid slice. -/
theorem bytesCheckUtf8_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (badLo badHi : UInt64) :
    decodeUtf8Idx buf x (checkUtf8Idx badLo badHi (content buf x) 0) =
      checkUtf8List badLo badHi (content buf x) := by
  have hspec := checkUtf8IdxAux_spec badLo badHi (content buf x) (content buf x).length 0
    (Nat.zero_le _) (by omega)
  simp only [List.drop_zero] at hspec
  obtain ⟨heq, hle⟩ := hspec
  change decodeUtf8Idx buf x (checkUtf8IdxAux badLo badHi (content buf x) ((content buf x).length - 0) 0) = _
  simp only [Nat.sub_zero, checkUtf8List]
  rw [← heq]
  unfold decodeUtf8Idx
  cases hres : checkUtf8IdxAux badLo badHi (content buf x) (content buf x).length 0 with
  | ok => rfl
  | badAscii pos =>
    rw [hres] at hle
    have hpos : pos ≤ slLength x := (length_content hx) ▸ hle
    simp only [readBytes, (content_slDrop hx hpos hbuf).1]
  | badUtf8 pos =>
    rw [hres] at hle
    have hpos : pos ≤ slLength x := (length_content hx) ▸ hle
    simp only [readBytes, (content_slDrop hx hpos hbuf).1]

/-! ## 8. Generic `(tagged-le2-chunk DONE MORE SHORT CONS NIL MINAHEAD)` stream decoder -/

/-- Single 2-bit-tagged little-endian command step with `minAhead`-byte read-ahead:
returns `none` if fewer than `minAhead` or `1 + payloadLen` bytes remain, else
`some (op, data, stepLen)` where `op = header &&& 0x3f` and `stepLen = 1 + {0,1,2,4}[header >>> 6]`. -/
def taggedLe2Step (minAhead : Nat) (bs : List UInt8) : Option (Nat × Nat × Nat) :=
  if bs.length < minAhead then none
  else match bs with
    | [] => none
    | h :: rest =>
      let tag := h.toNat / 64
      let op := h.toNat % 64
      match tag with
      | 0 => some (op, 0, 1)
      | 1 => match rest with
        | d0 :: _ => some (op, d0.toNat, 2)
        | [] => none
      | 2 => match rest with
        | d0 :: d1 :: _ => some (op, d0.toNat + 256 * d1.toNat, 3)
        | _ => none
      | _ => match rest with
        | d0 :: d1 :: d2 :: d3 :: _ =>
          some (op, d0.toNat + 256 * d1.toNat + 65536 * d2.toNat + 16777216 * d3.toNat, 5)
        | _ => none

theorem taggedLe2Step_step_bounds {minAhead : Nat} {bs : List UInt8} {op data step : Nat}
    (h : taggedLe2Step minAhead bs = some (op, data, step)) :
    1 ≤ step ∧ step ≤ bs.length := by
  unfold taggedLe2Step at h
  split at h
  · cases h
  · cases bs with
    | nil => cases h
    | cons b rest =>
      dsimp only at h
      split at h
      · cases h; exact ⟨by omega, by simp⟩
      · cases rest with
        | nil => cases h
        | cons d0 r1 => cases h; exact ⟨by omega, by simp⟩
      · cases rest with
        | nil => cases h
        | cons d0 r1 =>
          cases r1 with
          | nil => cases h
          | cons d1 r2 => cases h; exact ⟨by omega, by simp⟩
      · cases rest with
        | nil => cases h
        | cons d0 r1 =>
          cases r1 with
          | nil => cases h
          | cons d1 r2 =>
            cases r2 with
            | nil => cases h
            | cons d2 r3 =>
              cases r3 with
              | nil => cases h
              | cons d3 r4 => cases h; exact ⟨by omega, by simp⟩

/-- Outcome of decoding a bounded chunk of 2-bit-tagged LE commands. -/
inductive TaggedChunkKind where
  | done
  | more
  | short
  deriving DecidableEq, Repr

/-- Decoded chunk result with decoded `(op, data)` commands and remaining `Bytes`. -/
structure TaggedChunkRes where
  kind : TaggedChunkKind
  cmds : List (Nat × Nat)
  rest : Bytes
  deriving DecidableEq

/-- Exact rule-level specification of `MMBReadCmdChunk(limit, slice)` over byte lists:
decodes up to `limit` non-zero commands, stopping at `op = 0` (`done`), `< minAhead` (`short`),
or `limit = 0` (`more`). -/
def taggedLe2ChunkRules (minAhead : Nat) : Nat → List UInt8 → TaggedChunkRes
  | 0, bs => ⟨.more, [], .ofList (bs.map Byte.ofU8)⟩
  | limit + 1, bs =>
    match taggedLe2Step minAhead bs with
    | none => ⟨.short, [], .ofList (bs.map Byte.ofU8)⟩
    | some (0, _, step) => ⟨.done, [], .ofList ((bs.drop step).map Byte.ofU8)⟩
    | some (op + 1, data, step) =>
      let sub := taggedLe2ChunkRules minAhead limit (bs.drop step)
      ⟨sub.kind, (op + 1, data) :: sub.cmds, sub.rest⟩

/-- Imperative C-loop model of `(tagged-le2-chunk ...)` accumulating `(op, data)` pairs in
reverse order along an offset `pos` into `bs`, then reversing (building the list backward)
and returning `(kind, cmds, pos)`. -/
def taggedLe2ChunkLoop (minAhead : Nat) (bs : List UInt8) :
    Nat → Nat → List (Nat × Nat) → TaggedChunkKind × List (Nat × Nat) × Nat
  | 0, pos, acc => (.more, acc.reverse, pos)
  | limit + 1, pos, acc =>
    match taggedLe2Step minAhead (bs.drop pos) with
    | none => (.short, acc.reverse, pos)
    | some (0, _, step) => (.done, acc.reverse, pos + step)
    | some (op + 1, data, step) =>
      taggedLe2ChunkLoop minAhead bs limit (pos + step) ((op + 1, data) :: acc)

theorem taggedLe2ChunkLoop_spec (minAhead : Nat) (bs : List UInt8) :
    ∀ (limit pos : Nat) (acc : List (Nat × Nat)), pos ≤ bs.length →
      let r := taggedLe2ChunkLoop minAhead bs limit pos acc
      let spec := taggedLe2ChunkRules minAhead limit (bs.drop pos)
      r.1 = spec.kind ∧
      r.2.1 = acc.reverse ++ spec.cmds ∧
      Bytes.ofList ((bs.drop r.2.2).map Byte.ofU8) = spec.rest ∧
      r.2.2 ≤ bs.length
  | 0, pos, acc, hpos => by
    simp [taggedLe2ChunkLoop, taggedLe2ChunkRules, hpos]
  | limit + 1, pos, acc, hpos => by
    simp only [taggedLe2ChunkLoop, taggedLe2ChunkRules]
    cases hs : taggedLe2Step minAhead (bs.drop pos) with
    | none => simp [hpos]
    | some val =>
      obtain ⟨op, data, step⟩ := val
      have ⟨_, hstep_le⟩ := taggedLe2Step_step_bounds hs
      rw [List.length_drop] at hstep_le
      cases op with
      | zero =>
        simp only [List.append_nil, List.drop_drop, true_and]
        omega
      | succ op' =>
        have ih := taggedLe2ChunkLoop_spec minAhead bs limit (pos + step)
          ((op' + 1, data) :: acc) (by omega)
        obtain ⟨hk, hc, hr, hle⟩ := ih
        simp only [List.drop_drop]
        refine ⟨hk, ?_, hr, hle⟩
        simpa [List.reverse_cons, List.append_assoc] using hc

/-- **`(tagged-le2-chunk DONE MORE SHORT CONS NIL MINAHEAD)`**: the C chunk decoder loop
composed with `rc_sl_drop` agrees with the recursive rule specification on every valid slice. -/
theorem taggedLe2Chunk_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (minAhead limit : Nat) :
    let r := taggedLe2ChunkLoop minAhead (content buf x) limit 0 []
    TaggedChunkRes.mk r.1 r.2.1 (readBytes buf (slDrop x r.2.2)) =
      taggedLe2ChunkRules minAhead limit (content buf x) := by
  have hspec := taggedLe2ChunkLoop_spec minAhead (content buf x) limit 0 [] (Nat.zero_le _)
  simp only [List.drop_zero, List.reverse_nil, List.nil_append] at hspec
  obtain ⟨hk, hc, hr, hle⟩ := hspec
  have hpos : (taggedLe2ChunkLoop minAhead (content buf x) limit 0 []).2.2 ≤ slLength x :=
    (length_content hx) ▸ hle
  cases hres : taggedLe2ChunkRules minAhead limit (content buf x) with
  | mk k cmds rest =>
    rw [hres] at hk hc hr
    dsimp only at hk hc hr ⊢
    congr 1
    simp only [readBytes, (content_slDrop hx hpos hbuf).1, hr]

/-- Single-command full-stream model (matching the original `MMBReadCmdLoop` rules). -/
def taggedLe2Stream (minAhead : Nat) : Nat → List UInt8 → Bool × List (Nat × Nat) × List UInt8
  | 0, bs => (false, [], bs)
  | fuel + 1, bs =>
    match taggedLe2Step minAhead bs with
    | none => (false, [], bs)
    | some (0, _, step) => (true, [], bs.drop step)
    | some (op + 1, data, step) =>
      let (ok, cmds, rest) := taggedLe2Stream minAhead fuel (bs.drop step)
      (ok, (op + 1, data) :: cmds, rest)

/-- Chunked full-stream equivalence: decoding one bounded chunk of `limit` commands and
continuing with `taggedLe2Stream` on the remainder yields the exact same stream `(ok, cmds, rest)`
as running single-step `taggedLe2Stream` from the start (with sufficient fuel). -/
theorem taggedLe2Chunk_stream_equiv (minAhead : Nat) :
    ∀ (limit fuel : Nat) (bs : List UInt8),
      let ch := taggedLe2ChunkRules minAhead limit bs
      let r := taggedLe2ChunkLoop minAhead bs limit 0 []
      match ch.kind with
      | .done =>
        taggedLe2Stream minAhead (limit + fuel) bs = (true, ch.cmds, bs.drop r.2.2)
      | .short =>
        taggedLe2Stream minAhead (limit + fuel) bs = (false, ch.cmds, bs.drop r.2.2)
      | .more =>
        let (ok, tail, finalRest) := taggedLe2Stream minAhead fuel (bs.drop r.2.2)
        taggedLe2Stream minAhead (limit + fuel) bs = (ok, ch.cmds ++ tail, finalRest)
  | 0, fuel, bs => by
    simp [taggedLe2ChunkRules, taggedLe2ChunkLoop]
  | limit + 1, fuel, bs => by
    have hstep_add : limit + 1 + fuel = (limit + fuel) + 1 := by omega
    rw [hstep_add]
    simp only [taggedLe2ChunkRules, taggedLe2ChunkLoop, taggedLe2Stream, List.drop_zero]
    cases hs : taggedLe2Step minAhead bs with
    | none => simp
    | some val =>
      obtain ⟨op, data, step⟩ := val
      cases op with
      | zero => simp
      | succ op' =>
        have hpos_eq :
            (taggedLe2ChunkLoop minAhead bs limit (0 + step) [(op' + 1, data)]).2.2 =
              step + (taggedLe2ChunkLoop minAhead (bs.drop step) limit 0 []).2.2 := by
          have gen : ∀ (lim p q : Nat) (acc1 acc2 : List (Nat × Nat)),
              (taggedLe2ChunkLoop minAhead bs lim (p + q) acc1).2.2 =
                p + (taggedLe2ChunkLoop minAhead (bs.drop p) lim q acc2).2.2 := by
            intro lim
            induction lim with
            | zero => intros; simp [taggedLe2ChunkLoop]
            | succ lim' ih =>
              intro p q acc1 acc2
              simp only [taggedLe2ChunkLoop, List.drop_drop]
              cases taggedLe2Step minAhead (bs.drop (p + q)) with
              | none => rfl
              | some v =>
                obtain ⟨o, d, s⟩ := v
                cases o with
                | zero => simp; omega
                | succ o' =>
                  dsimp only
                  have ha : p + q + s = p + (q + s) := by omega
                  rw [ha]
                  exact ih p (q + s) _ _
          simpa using gen limit step 0 [(op' + 1, data)] []
        have ih := taggedLe2Chunk_stream_equiv minAhead limit fuel (bs.drop step)
        rw [hpos_eq, ← List.drop_drop]
        cases hch : taggedLe2ChunkRules minAhead limit (bs.drop step) with
        | mk kind cmds rest =>
          rw [hch] at ih
          dsimp only at ih ⊢
          cases kind <;> simp [hch, ih, List.drop_drop]

/-! ## 9. Sized 2-bit tagged LE command (`tagged-le2` arity 4) and fixed-width LE record/word readers

Models and binding theorems for:
- `(tagged-le2 DECODED NEED MINAHEAD)` with 4-ary `DECODED(op, size, data, rest)` (binding
  `MMBReadCmdRaw`, `MINAHEAD = 1`);
- `(bytes-read-le-word DECODED NEED)` (binding `ReadFixedLE(width, slice)` for arbitrary width);
- `(bytes-read-le-record WIDTH OK SHORT (BIT0 BIT1) (LO W) ...)` (fixed-width 1..8 byte LE
  bitfield record decoding, binding `MMBTermEntryDecode` and `MMBThmEntryDecode`);
- `(bytes-read-le-words WIDTH OK SHORT CONS NIL REJECT_MASK BAD)` (counted fixed-width LE word
  array decoding with reserved-bit mask guard, binding `MMBReadTypeWordsVec`). -/

/-- Outcome of a 4-ary sized 2-bit-tagged LE command decode (`MMBReadCmdRaw`). -/
inductive TaggedLe2SizedRes where
  | need
  | ok (opByte : UInt8) (size data : Nat) (rest : List UInt8)
  deriving DecidableEq, Repr

/-- Exact rule model of `MMBReadCmdRaw` (`MMBCmdRawEmpty`, `MMBCmdRaw0/1/2/4`, and short cases). -/
def taggedLe2SizedRules : List UInt8 → TaggedLe2SizedRes
  | [] => .need
  | h :: rest =>
    let opByte := UInt8.ofNat (h.toNat % 64)
    match h.toNat / 64 with
    | 0 => .ok opByte 1 0 rest
    | 1 =>
      match rest with
      | d0 :: r => .ok opByte 2 d0.toNat r
      | [] => .need
    | 2 =>
      match rest with
      | d0 :: d1 :: r => .ok opByte 3 (d0.toNat + 256 * d1.toNat) r
      | _ => .need
    | _ =>
      match rest with
      | d0 :: d1 :: d2 :: d3 :: r =>
        .ok opByte 5 (d0.toNat + 256 * (d1.toNat + 256 * (d2.toNat + 256 * d3.toNat))) r
      | _ => .need

/-- C-side model of 4-ary `(tagged-le2 DECODED NEED MINAHEAD)` with `minAhead ≥ 1`. -/
def taggedLe2SizedC (minAhead : Nat) (bs : List UInt8) : TaggedLe2SizedRes :=
  match taggedLe2Step minAhead bs with
  | none => .need
  | some (op, data, step) => .ok (UInt8.ofNat op) step data (bs.drop step)

/-- Binding theorem for 4-ary `(tagged-le2 DECODED NEED 1)` (binding `MMBReadCmdRaw`). -/
theorem taggedLe2Sized_binding (bs : List UInt8) :
    taggedLe2SizedC 1 bs = taggedLe2SizedRules bs := by
  cases bs with
  | nil => rfl
  | cons h rest =>
    have hlt : h.toNat < 256 := h.toNat_lt
    have htag : h.toNat / 64 = 0 ∨ h.toNat / 64 = 1 ∨ h.toNat / 64 = 2 ∨ h.toNat / 64 = 3 := by omega
    rcases htag with ht | ht | ht | ht
    · simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
    · cases rest with
      | nil => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
      | cons d0 r => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
    · cases rest with
      | nil => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
      | cons d0 r1 =>
        cases r1 with
        | nil => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
        | cons d1 r => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
    · cases rest with
      | nil => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
      | cons d0 r1 =>
        cases r1 with
        | nil => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
        | cons d1 r2 =>
          cases r2 with
          | nil => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
          | cons d2 r3 =>
            cases r3 with
            | nil => simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
            | cons d3 r =>
              simp [taggedLe2SizedC, taggedLe2SizedRules, taggedLe2Step, ht]
              omega

/-- Recursive little-endian unsigned natural value of a byte list (matches `PackByte` / `FixedJoin`). -/
def leNatVal : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * leNatVal rest

/-- Exact rule model of `ReadFixedLE(width, slice)` from `ByteArithmetic.module`. -/
def readFixedLeRules : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | w + 1, b :: rest =>
    match readFixedLeRules w rest with
    | none => none
    | some (hi, rem) => some (b.toNat + 256 * hi, rem)

/-- C-side little-endian accumulator loop over a slice: evaluates `leNatVal (bs.take w)` from
index `i` down to `0` (for `w > 8`, matching `rc_bn_word_pack`; for `w ≤ 8`, matching `uint64_t`
shift-or / little-endian `memcpy`). -/
def leNatLoop (bs : List UInt8) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => leNatLoop bs i (bs[i]!.toNat + 256 * acc)

theorem leNatVal_append_singleton (xs : List UInt8) (b : UInt8) :
    leNatVal (xs ++ [b]) = leNatVal xs + 256 ^ xs.length * b.toNat := by
  induction xs with
  | nil => simp [leNatVal]
  | cons a rest ih =>
    simp only [List.cons_append, leNatVal, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ rest.length), Nat.add_assoc]

theorem leNatLoop_eq (bs : List UInt8) :
    ∀ (k : Nat), k ≤ bs.length → ∀ (acc : Nat),
      leNatLoop bs k acc = leNatVal (bs.take k) + 256 ^ k * acc
  | 0, _, acc => by simp [leNatLoop, leNatVal]
  | k + 1, hk, acc => by
    have hk' : k ≤ bs.length := Nat.le_of_succ_le hk
    have hlt : k < bs.length := Nat.lt_of_succ_le hk
    have htake : bs.take (k + 1) = bs.take k ++ [bs[k]!] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]
      simp [getElem!_pos bs k hlt]
    rw [leNatLoop, leNatLoop_eq bs k hk' (bs[k]!.toNat + 256 * acc), htake,
      leNatVal_append_singleton, List.length_take_of_le hk', Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

theorem readFixedLeRules_eq (w : Nat) (bs : List UInt8) :
    readFixedLeRules w bs =
      if w ≤ bs.length then some (leNatVal (bs.take w), bs.drop w) else none := by
  induction w generalizing bs with
  | zero => simp [readFixedLeRules, leNatVal]
  | succ w ih =>
    cases bs with
    | nil => simp [readFixedLeRules]
    | cons b rest =>
      simp only [readFixedLeRules, ih rest, List.length_cons, Nat.succ_le_succ_iff]
      by_cases h : w ≤ rest.length
      · simp [h, leNatVal]
      · simp [h]

/-- Binding theorem for `(bytes-read-le-word DECODED NEED)` on a valid slice:
when `w ≤ slLength x`, `leNatLoop` yields the exact `Nat` value and `slDrop x w` yields the exact
remaining `Bytes` produced by `ReadFixedLE(w, readBytes buf x)`. -/
theorem bytesReadLeWord_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (w : Nat) :
    let bs := content buf x
    match readFixedLeRules w bs with
    | none => bs.length < w
    | some (v, rem) =>
      w ≤ slLength x ∧
      leNatLoop bs w 0 = v ∧
      readBytes buf (slDrop x w) = Bytes.ofList (rem.map Byte.ofU8) := by
  dsimp only
  rw [readFixedLeRules_eq]
  have hlen : (content buf x).length = slLength x := length_content hx
  by_cases h : w ≤ (content buf x).length
  · simp only [h, ↓reduceIte]
    have hwx : w ≤ slLength x := hlen ▸ h
    refine ⟨hwx, ?_, ?_⟩
    · simpa using leNatLoop_eq (content buf x) w h 0
    · simp only [readBytes, (content_slDrop hx hwx hbuf).1]
  · simp only [h, ↓reduceIte]
    omega

/-- Bit-slice extraction `(w / 2^lo) % 2^width` matching C's `(w >> lo) & mask(width)`. -/
def extractBits (w lo width : Nat) : Nat := (w / 2 ^ lo) % 2 ^ width

/-- Generic 8-byte little-endian bitfield identities for `(bytes-read-le-record 8 ...)`:
every byte-level `PackByte` / `Byte8` decomposition of an 8-byte little-endian record equals
`extractBits` on the single 64-bit word `leNatVal [b0, b1, b2, b3, b4, b5, b6, b7]`. -/
theorem le8_extractBits_identities (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w := leNatVal [b0, b1, b2, b3, b4, b5, b6, b7]
    extractBits w 0 16 = b0.toNat + 256 * b1.toNat ∧
    extractBits w 23 1 = b2.toNat / 128 ∧
    extractBits w 16 7 = b2.toNat % 128 ∧
    extractBits w 32 32 = b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)) ∧
    extractBits w 55 1 = b6.toNat / 128 ∧
    extractBits w 63 1 = b7.toNat / 128 ∧
    extractBits w 56 7 = b7.toNat % 128 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  dsimp only [leNatVal, extractBits]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem nat_and_two_pow_ne_zero_iff (n k : Nat) :
    (n &&& (2 ^ k) ≠ 0) ↔ n.testBit k = true := by
  have hz : (n &&& (2 ^ k) = 0) ↔ n.testBit k = false := by
    constructor
    · intro h
      have hb := congrArg (fun m => m.testBit k) h
      simp [Nat.testBit_and, Nat.testBit_two_pow_self] at hb
      exact hb
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hik : k = i
      · subst hik; simp [h]
      · simp [hik]
  cases htb : n.testBit k
  · simp [hz.mpr htb]
  · simp [show n &&& 2 ^ k ≠ 0 from fun h => by have := hz.mp h; rw [htb] at this; cases this]

/-- Reserved-bit-55 mask check `(w &&& (1 <<< 55)) != 0` on an 8-byte LE word equals `b6 / 128 = 1`. -/
theorem le8_bit55_iff (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w := leNatVal [b0, b1, b2, b3, b4, b5, b6, b7]
    (w &&& (1 <<< 55) ≠ 0) ↔ b6.toNat / 128 = 1 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  dsimp only
  have htest : (leNatVal [b0, b1, b2, b3, b4, b5, b6, b7]).testBit 55 = decide (b6.toNat / 128 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    dsimp only [leNatVal]
    have hdiv : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
        256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * 0)))))))) / 2 ^ 55
        = b6.toNat / 128 + 2 * b7.toNat := by omega
    rw [hdiv]
    cases hb6 : b6.toNat / 128 with
    | zero => simp
    | succ n =>
      have hn : n = 0 := by omega
      subst hn
      simp
  have hpow : (1 <<< 55 : Nat) = 2 ^ 55 := by decide
  rw [hpow, nat_and_two_pow_ne_zero_iff, htest]
  simp

/-- Outcome of counted fixed-width LE word-array decoding with a reserved-bit mask guard
(`(bytes-read-le-words WIDTH OK SHORT CONS NIL REJECT_MASK BAD)`). -/
inductive FixedLeVecRes where
  | short
  | bad
  | ok (words : List Nat) (rest : List UInt8)
  deriving DecidableEq, Repr

/-- Exact recursive rule specification matching `MMBTypeWordsVecGo`: reads `count` consecutive
`width`-byte little-endian words in order, returning `.short` on premature EOF and `.bad` on the
first word with `(w &&& rejectMask) ≠ 0`. -/
def bytesReadLeWordsRules (width rejectMask : Nat) : Nat → List UInt8 → FixedLeVecRes
  | 0, bs => .ok [] bs
  | count + 1, bs =>
    if bs.length < width then .short
    else
      let w := leNatVal (bs.take width)
      if (w &&& rejectMask) != 0 then .bad
      else
        match bytesReadLeWordsRules width rejectMask count (bs.drop width) with
        | .short => .short
        | .bad => .bad
        | .ok ws rest => .ok (w :: ws) rest

/-- Exact C-loop model of `(bytes-read-le-words ...)` advancing `pos` by `width` per word and
reversing the accumulated words at the end. -/
def bytesReadLeWordsLoop (width rejectMask : Nat) (bs : List UInt8) :
    Nat → Nat → List Nat → FixedLeVecRes
  | 0, pos, acc => .ok acc.reverse (bs.drop pos)
  | count + 1, pos, acc =>
    if bs.length - pos < width then .short
    else
      let w := leNatLoop (bs.drop pos) width 0
      if (w &&& rejectMask) != 0 then .bad
      else bytesReadLeWordsLoop width rejectMask bs count (pos + width) (w :: acc)

theorem bytesReadLeWordsLoop_spec (width rejectMask : Nat) (bs : List UInt8) :
    ∀ (count pos : Nat) (acc : List Nat),
      bytesReadLeWordsLoop width rejectMask bs count pos acc =
        match bytesReadLeWordsRules width rejectMask count (bs.drop pos) with
        | .short => .short
        | .bad => .bad
        | .ok ws rest => .ok (acc.reverse ++ ws) rest
  | 0, pos, acc => by simp [bytesReadLeWordsLoop, bytesReadLeWordsRules]
  | count + 1, pos, acc => by
    simp only [bytesReadLeWordsLoop, bytesReadLeWordsRules, List.length_drop]
    by_cases hlt : bs.length - pos < width
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hle : width ≤ (bs.drop pos).length := by simp; omega
      have hw : leNatLoop (bs.drop pos) width 0 = leNatVal ((bs.drop pos).take width) := by
        simpa using leNatLoop_eq (bs.drop pos) width hle 0
      rw [hw]
      by_cases hbad : ((leNatVal ((bs.drop pos).take width) &&& rejectMask) != 0) = true
      · simp [hbad]
      · simp only [hbad]
        have ih := bytesReadLeWordsLoop_spec width rejectMask bs count (pos + width)
          (leNatVal ((bs.drop pos).take width) :: acc)
        rw [ih, List.drop_drop]
        have hadd : pos + width = width + pos := Nat.add_comm pos width
        rw [hadd]
        cases bytesReadLeWordsRules width rejectMask count (bs.drop (width + pos)) <;>
          simp [List.reverse_cons, List.append_assoc]

/-- Binding theorem for `(bytes-read-le-words WIDTH OK SHORT CONS NIL REJECT_MASK BAD)`:
the C loop agrees with the recursive word-array rules on every `(count, slice)`, including short
slices and reserved-bit rejections before EOF, and on `.ok` the dropped slice equals the rules'
remaining `Bytes`. -/
theorem bytesReadLeWords_binding {buf : List UInt8} {x : Slice} (hx : SliceValid buf x)
    (hbuf : buf.length ≤ slMax) (width rejectMask count : Nat) :
    let bs := content buf x
    bytesReadLeWordsLoop width rejectMask bs count 0 [] =
      bytesReadLeWordsRules width rejectMask count bs ∧
    (∀ ws rem,
      bytesReadLeWordsRules width rejectMask count bs = .ok ws rem →
      count * width ≤ slLength x ∧
      readBytes buf (slDrop x (count * width)) = Bytes.ofList (rem.map Byte.ofU8)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have h := bytesReadLeWordsLoop_spec width rejectMask (content buf x) count 0 []
    rw [List.drop_zero] at h
    rw [h]
    cases bytesReadLeWordsRules width rejectMask count (content buf x) <;> simp
  · intro ws rem hok
    have hdrop : ∀ (c : Nat) (ys : List UInt8) (ws' : List Nat) (rem' : List UInt8),
        bytesReadLeWordsRules width rejectMask c ys = .ok ws' rem' →
        c * width ≤ ys.length ∧ rem' = ys.drop (c * width) := by
      intro c
      induction c with
      | zero =>
        intro ys ws' rem' h
        simp only [bytesReadLeWordsRules, FixedLeVecRes.ok.injEq] at h
        simp [h.2]
      | succ c ih =>
        intro ys ws' rem' h
        simp only [bytesReadLeWordsRules] at h
        by_cases h1 : ys.length < width
        · simp [h1] at h
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : ((leNatVal (ys.take width) &&& rejectMask) != 0) = true
          · simp [h2] at h
          · simp only [h2] at h
            cases hr : bytesReadLeWordsRules width rejectMask c (ys.drop width) with
            | short => simp [hr] at h
            | bad => simp [hr] at h
            | ok ws0 rem0 =>
              simp only [hr] at h
              cases h
              obtain ⟨hle0, hrem0⟩ := ih (ys.drop width) ws0 rem' hr
              rw [List.length_drop] at hle0
              rw [List.drop_drop] at hrem0
              refine ⟨?_, ?_⟩
              · rw [Nat.succ_mul]; omega
              · rw [hrem0, Nat.succ_mul, Nat.add_comm]
    obtain ⟨hle, hrem_eq⟩ := hdrop count (content buf x) ws rem hok
    have hcx : count * width ≤ slLength x := (length_content hx) ▸ hle
    refine ⟨hcx, ?_⟩
    simp only [readBytes, (content_slDrop hx hcx hbuf).1, hrem_eq]

/-! ## 10. Positive and negative examples -/

/-- Positive and negative examples for 4-ary `taggedLe2SizedRules`, `readFixedLeRules`,
`le8_extractBits_identities`, and `bytesReadLeWordsRules`:
- 4-ary `tagged-le2` decodes 1-byte (`0x05`) and 2-byte (`0x41 0x07`) commands with exact sizes `1`/`2`
  and rejects a truncated 2-byte command (`0x41`);
- `bytesReadLeWordsRules 8 (1 <<< 55)` accepts a valid 2-word (16-byte) buffer, rejects a truncated
  15-byte buffer with `.short`, and rejects a buffer whose first word has bit 55 set with `.bad`
  even when the second word is truncated! -/
example :
    taggedLe2SizedC 1 [0x41, 0x07, 0x05] = .ok 0x01 2 7 [0x05] ∧
    taggedLe2SizedC 1 [0x41] = .need := by
  decide

example :
    readFixedLeRules 4 [0x78, 0x56, 0x34, 0x12, 0xFF] = some (0x12345678, [0xFF]) ∧
    readFixedLeRules 4 [0x78, 0x56, 0x34] = none := by
  decide

example :
    let valid2 : List UInt8 :=
      [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x81,
       0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02]
    let badThenShort : List UInt8 :=
      [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x01]
    bytesReadLeWordsLoop 8 (1 <<< 55) valid2 2 0 [] =
      .ok [0x8100000000000003, 0x0200000000000005] [] ∧
    bytesReadLeWordsLoop 8 (1 <<< 55) (valid2.take 15) 2 0 [] = .short ∧
    bytesReadLeWordsLoop 8 (1 <<< 55) badThenShort 2 0 [] = .bad := by
  decide

/-- Positive example: `taggedLe2ChunkRules` decodes a 2-command stream ending in `op = 0`
(with 5-byte read-ahead padding), agreeing with `taggedLe2ChunkLoop`. -/
example :
    let bs : List UInt8 := [0x41, 0x07, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00]
    (taggedLe2ChunkRules 5 16 bs).kind = .done ∧
    (taggedLe2ChunkRules 5 16 bs).cmds = [(1, 7), (2, 0)] ∧
    (taggedLe2ChunkLoop 5 bs 16 0 []).2.1 = [(1, 7), (2, 0)] := by
  decide

/-- Negative example: a 4-byte tail fails 5-byte read-ahead with `.short`. -/
example :
    let bs : List UInt8 := [0x01, 0x02, 0x03, 0x04]
    (taggedLe2ChunkRules 5 16 bs).kind = .short ∧
    (taggedLe2ChunkRules 5 16 bs).cmds = [] := by
  decide

/-- Positive example: `wordToNatRule` maps `0x41` (`'A'`) to `65`. -/
example : wordToNatRule (Byte.ofWord 0x41) = 65 := (wordToNat_binding (by omega)).1

/-- Positive and negative examples: `findByteIdx` accepts a NUL-free buffer and rejects NUL at 2. -/
example : findByteIdx 0x00 [0x61, 0x62, 0x63] = 3 := rfl
example : findByteIdx 0x00 [0x61, 0x62, 0x00, 0x63] = 2 := rfl

/-- Positive and negative examples for `checkUtf8Idx` with forbidden-blank mask `0x3A00`
(`\t`, `\v`, `\f`, `\r`): valid ASCII and 2/3/4-byte UTF-8 pass; tab, overlong `0xC0 0xAF`,
surrogate `0xED 0xA0 0x80`, and truncated 3-byte sequences fail at the exact byte offset. -/
example : checkUtf8Idx 0x3a00 0 [0x61, 0x20, 0x0a, 0xC3, 0xA9, 0xE2, 0x8A, 0xA2, 0xF0, 0x9D, 0x90, 0x80] 0 = .ok := rfl
example : checkUtf8Idx 0x3a00 0 [0x61, 0x09, 0x62] 0 = .badAscii 1 := rfl
example : checkUtf8Idx 0x3a00 0 [0x61, 0xC0, 0xAF] 0 = .badUtf8 1 := rfl
example : checkUtf8Idx 0x3a00 0 [0xED, 0xA0, 0x80] 0 = .badUtf8 0 := rfl
example : checkUtf8Idx 0x3a00 0 [0xE2, 0x8A] 0 = .badUtf8 0 := rfl

/-- Positive and negative examples: ASCII identifier mask `[0-9A-Za-z_]` matches `'_'` and `'9'`,
rejects `' '`. -/
example : maskContains 0x03ff000000000000 0x07fffffe87fffffe 0 0 0x5f = true := rfl
example : maskContains 0x03ff000000000000 0x07fffffe87fffffe 0 0 0x39 = true := rfl
example : maskContains 0x03ff000000000000 0x07fffffe87fffffe 0 0 0x20 = false := rfl

/-- Positive and negative examples for `(bytes-take-bytes)`: taking 2 bytes from `"abc"` yields
`[0x61, 0x62]`; taking 4 bytes (past end) yields `[]`. -/
example : bytesTakeBytesFn 2 (.ofList ([0x61, 0x62, 0x63].map Byte.ofU8)) = [0x61, 0x62] := rfl
example : bytesTakeBytesFn 4 (.ofList ([0x61, 0x62, 0x63].map Byte.ofU8)) = [] := rfl

end Mettapedia.Languages.HOLLight.RuleModuleByteScans
