module

public import Mettapedia.Languages.MM0.SpecGrammarStage1
public import Mettapedia.Languages.MM0.SpecGrammarStage2
public import Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer

public meta import Mettapedia.Languages.MM0.SpecGrammarStage1
import all Mettapedia.Languages.MM0.SpecGrammarStage1
public meta import Mettapedia.Languages.MM0.SpecGrammarStage2
import all Mettapedia.Languages.MM0.SpecGrammarStage2
public meta import Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
import all Mettapedia.Languages.MM0.SpecParserSoundness.OuterLexer
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import Batteries.Data.UInt
@[expose] public section

/-!
# Stage 0/1 Concrete-Syntax `.mm0` Statement Printer & Exact Round-Trip (Phase D.4, Layer 1)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecPrinterRoundTrip

open Mettapedia.GSLT.Readers.TreeCheck (Tree Derives DerivesItems)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness
  (SExpr isForbiddenWs specCheckBytes ValidUtf8)
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.SpecParserSoundness

/-! ## Section 1: Stage 0/1 Byte/ASCII Foundations & All-11-Statement Printer -/

/-- Every character of `s` is 7-bit ASCII (`< 128`). -/
def IsAsciiString (s : String) : Prop :=
  ∀ c ∈ s.toList, c.toNat < 128

/-- Every character of `s` is a single raw byte (`< 256`). -/
def IsByteString (s : String) : Prop :=
  ∀ c ∈ s.toList, c.toNat < 256

theorem isByteString_of_ascii {s : String} (h : IsAsciiString s) : IsByteString s :=
  fun c hc => Nat.lt_trans (h c hc) (by omega)

theorem rawStringToBytes_append (a b : String) :
    rawStringToBytes (a ++ b) = rawStringToBytes a ++ rawStringToBytes b := by
  simp [rawStringToBytes, String.toList_append, List.map_append]

theorem bytesToRawString_rawStringToBytes {s : String} (h : IsByteString s) :
    bytesToRawString (rawStringToBytes s) = s := by
  have hmap : (s.toList.map fun c => Char.ofNat (UInt8.ofNat c.toNat).toNat) = s.toList := by
    have key : ∀ cs : List Char, (∀ c ∈ cs, c.toNat < 256) →
        (cs.map fun c => Char.ofNat (UInt8.ofNat c.toNat).toNat) = cs := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c cr ih =>
          have hc : c.toNat < 256 := hcs c List.mem_cons_self
          have hmod : (UInt8.ofNat c.toNat).toNat = c.toNat := by
            simp [Nat.mod_eq_of_lt hc]
          rw [List.map_cons, hmod, Char.ofNat_toNat]
          exact congrArg (c :: ·) (ih fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    exact key s.toList h
  unfold bytesToRawString rawStringToBytes
  rw [List.map_map]
  change String.ofList (s.toList.map fun c => Char.ofNat (UInt8.ofNat c.toNat).toNat) = s
  rw [hmap, String.ofList_toList]

private theorem list_toByteArray_toList (xs : List UInt8) : xs.toByteArray.toList = xs := by
  have h1 : ∀ (ys : List UInt8) (acc : ByteArray), (List.toByteArray.loop ys acc).data.toList = acc.data.toList ++ ys := by
    intro ys
    induction ys with
    | nil => intro acc; simp [List.toByteArray.loop]
    | cons y yr ih =>
        intro acc
        rw [List.toByteArray.loop, ih]
        simp [ByteArray.push, Array.push, List.append_assoc]
  have h2 : ∀ (b : ByteArray) (i : Nat) (acc : List UInt8), i ≤ b.size →
      ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    intro b i acc hi
    have key : ∀ (d : Nat) (i : Nat) (acc : List UInt8), i + d = b.size →
        ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
      intro d
      induction d with
      | zero =>
          intro i acc hEq
          unfold ByteArray.toList.loop
          have hnot : ¬ (i < b.size) := by omega
          simp only [hnot, ↓reduceIte]
          have hge : b.data.toList.length ≤ i := by
            have : b.size = b.data.toList.length := rfl; omega
          rw [List.drop_eq_nil_of_le hge, List.append_nil]
      | succ d ih =>
          intro i acc hEq
          unfold ByteArray.toList.loop
          have hlt : i < b.size := by omega
          simp only [hlt, ↓reduceIte]
          rw [ih (i + 1) (b.get! i :: acc) (by omega)]
          have hget : b.get! i = b.data.toList[i]'(by exact hlt) := by
            simp [ByteArray.get!, hlt]
          rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget, ← List.drop_eq_getElem_cons]
    exact key (b.size - i) i acc (by omega)
  have hb := h2 xs.toByteArray 0 [] (Nat.zero_le _)
  have ha := h1 xs ByteArray.empty
  simp only [ByteArray.toList] at hb ⊢
  rw [hb, List.reverse_nil, List.nil_append, List.drop_zero]
  change (List.toByteArray.loop xs ByteArray.empty).data.toList = xs
  rw [ha]
  rfl

/-- For any ASCII string, UTF-8 encoding coincides byte-for-byte with `rawStringToBytes`. -/
theorem ascii_toUTF8_eq_rawStringToBytes {s : String} (h : IsAsciiString s) :
    s.toUTF8.toList = rawStringToBytes s := by
  unfold IsAsciiString at h
  have h1 : s = String.ofList s.toList := String.ofList_toList.symm
  rw [rawStringToBytes]
  conv_lhs => rw [h1]
  simp only [String.toUTF8, String.toByteArray_ofList, List.utf8Encode, list_toByteArray_toList]
  generalize s.toList = cs at h ⊢
  induction cs with
  | nil => rfl
  | cons c cr ih =>
      have hc : c.toNat < 128 := h c List.mem_cons_self
      have hchar : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
        unfold String.utf8EncodeChar
        have hle : c.toNat ≤ 0x7f := by omega
        simp [hle]
      simp only [List.flatMap_cons, hchar, List.singleton_append, List.map_cons]
      exact congrArg (UInt8.ofNat c.toNat :: ·) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Structurally recursive string join with separator (matches `String.intercalate` without
opaque helper recursion). -/
def joinSep (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: y :: rest => x ++ sep ++ joinSep sep (y :: rest)

theorem isAsciiString_append {a b : String} (ha : IsAsciiString a) (hb : IsAsciiString b) :
    IsAsciiString (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem isAsciiString_joinSep {sep : String} {xs : List String}
    (hsep : IsAsciiString sep) (hxs : ∀ x ∈ xs, IsAsciiString x) :
    IsAsciiString (joinSep sep xs) := by
  induction xs with
  | nil => intro c hc; simp [joinSep] at hc
  | cons x rest ih =>
      cases rest with
      | nil => exact hxs x List.mem_cons_self
      | cons y ys =>
          exact isAsciiString_append
            (isAsciiString_append (hxs x List.mem_cons_self) hsep)
            (ih fun z hz => hxs z (List.mem_cons_of_mem _ hz))

theorem validUtf8_append {a b : List UInt8} (ha : ValidUtf8 a) (hb : ValidUtf8 b) :
    ValidUtf8 (a ++ b) := by
  induction ha with
  | nil => exact hb
  | ascii h _ ih => exact .ascii h ih
  | two h1 h2 h3 h4 _ ih => exact .two h1 h2 h3 h4 ih
  | threeE0 h1 h2 h3 h4 _ ih => exact .threeE0 h1 h2 h3 h4 ih
  | threeMid h1 h2 h3 h4 h5 _ ih => exact .threeMid h1 h2 h3 h4 h5 ih
  | threeED h1 h2 h3 h4 _ ih => exact .threeED h1 h2 h3 h4 ih
  | fourF0 h1 h2 h3 h4 h5 h6 _ ih => exact .fourF0 h1 h2 h3 h4 h5 h6 ih
  | fourMid h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact .fourMid h1 h2 h3 h4 h5 h6 h7 h8 ih
  | fourF4 h1 h2 h3 h4 h5 h6 _ ih => exact .fourF4 h1 h2 h3 h4 h5 h6 ih

theorem validUtf8_of_all_ascii {bs : List UInt8} (h : ∀ b ∈ bs, b < 0x80) : ValidUtf8 bs := by
  induction bs with
  | nil => exact .nil
  | cons b br ih =>
      exact .ascii (h b List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem bytesValid_append {a b : List UInt8}
    (ha : ValidUtf8 a ∧ ∀ x ∈ a, x ≠ 0 ∧ isForbiddenWs x = false)
    (hb : ValidUtf8 b ∧ ∀ x ∈ b, x ≠ 0 ∧ isForbiddenWs x = false) :
    ValidUtf8 (a ++ b) ∧ ∀ x ∈ a ++ b, x ≠ 0 ∧ isForbiddenWs x = false :=
  ⟨validUtf8_append ha.1 hb.1, fun x hx => (List.mem_append.mp hx).elim (ha.2 x) (hb.2 x)⟩

/-! ### Section 1a: Positive Decimal Numerals (`Nat.repr`) -/

private theorem digitChar_isAsciiDigit {d : Nat} (hd : d < 10) :
    isAsciiDigit (Nat.digitChar d) = true := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

private theorem digitChar_isAsciiPosDigit {d : Nat} (h1 : 0 < d) (h2 : d < 10) :
    isAsciiPosDigit (Nat.digitChar d) = true := by
  match d with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | 0 => omega
  | _ + 10 => omega

private theorem digitChar_val' {d : Nat} (hd : d < 10) : (Nat.digitChar d).toNat - 48 = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

theorem toDigitsCore_pos_spec :
    ∀ fuel n ds, 0 < n → n < fuel → (∀ c ∈ ds, isAsciiDigit c = true) →
      ∃ c cs, Nat.toDigitsCore 10 fuel n ds = c :: cs ∧
        isAsciiPosDigit c = true ∧ (∀ x ∈ cs, isAsciiDigit x = true) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt _; omega
  | succ fuel ih =>
      intro n ds hpos hlt hds
      have hstep := Nat.toDigitsCore.eq_2 10 n ds fuel
      by_cases hdiv : n / 10 = 0
      · have h1 : Nat.toDigitsCore 10 (fuel + 1) n ds = (n % 10).digitChar :: ds := by
          rw [hstep]; simp only [hdiv, ↓reduceIte]
        have hn10 : n < 10 := by omega
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hn10
        rw [h1, hmod]
        exact ⟨Nat.digitChar n, ds, rfl, digitChar_isAsciiPosDigit hpos hn10, hds⟩
      · have h1 : Nat.toDigitsCore 10 (fuel + 1) n ds =
            Nat.toDigitsCore 10 fuel (n / 10) ((n % 10).digitChar :: ds) := by
          rw [hstep]; simp only [hdiv, ↓reduceIte]
        rw [h1]
        apply ih (n / 10) ((n % 10).digitChar :: ds) (by omega) (by omega)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact digitChar_isAsciiDigit (Nat.mod_lt n (by omega))
        · exact hds x htl

theorem isNumTok_natRepr_succ (n : Nat) : isNumTok (Nat.repr (n + 1)) = true := by
  unfold isNumTok Nat.repr Nat.toDigits
  rw [String.toList_ofList]
  obtain ⟨c, cs, heq, hc, hcs⟩ := toDigitsCore_pos_spec (n + 2) (n + 1) [] (by omega) (by omega) (by simp)
  rw [heq]
  simp only [hc, Bool.true_and, List.all_eq_true]
  exact hcs

private theorem list_forIn_isNat_digits' (cs : List Char)
    (hdig : ∀ c ∈ cs, isAsciiDigit c = true) (b0 : Bool) :
    forIn (m := Id) cs (none, b0) (fun c s =>
      if c = '_' then
        if (!s.snd) = true then pure (ForInStep.done (some false, s.snd))
        else pure (ForInStep.yield (none, false))
      else if c.isDigit = true then pure (ForInStep.yield (none, true))
      else pure (ForInStep.done (some false, s.snd))) =
    (none, if cs.isEmpty then b0 else true) := by
  have hchar : ∀ c : Char, isAsciiDigit c = true → c.isDigit = true ∧ c ≠ '_' := by
    intro c hc
    simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
    constructor
    · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc.1, hc.2⟩
    · intro hEq; subst hEq; have : '_'.toNat = 95 := rfl; omega
  induction cs generalizing b0 with
  | nil => rfl
  | cons c rest ih =>
      have ⟨hd, hne⟩ := hchar c (hdig c List.mem_cons_self)
      have hrec := ih (fun x hx => hdig x (List.mem_cons_of_mem _ hx)) true
      simp only [List.forIn_cons, hne, ↓reduceIte, hd, pure] at hrec ⊢
      cases rest with
      | nil => rfl
      | cons _ _ => exact hrec

private theorem foldl_toDigitsCore :
    ∀ fuel n ds, n < fuel → (∀ c ∈ ds, isAsciiDigit c = true) →
      (Nat.toDigitsCore 10 fuel n ds).foldl
        (fun acc c => if c = '_' then acc else acc * 10 + (c.toNat - '0'.toNat)) 0 =
      ds.foldl (fun acc c => if c = '_' then acc else acc * 10 + (c.toNat - '0'.toNat)) n := by
  have hneU : ∀ d, d < 10 → Nat.digitChar d ≠ '_' := by
    intro d hd; match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | _ + 10 => omega
  intro fuel
  induction fuel with
  | zero => intro _ _ h _; omega
  | succ fuel ih =>
      intro n ds h hds
      have hstep := Nat.toDigitsCore.eq_2 10 n ds fuel
      by_cases hdiv : n / 10 = 0
      · have h1 : Nat.toDigitsCore 10 (fuel + 1) n ds = (n % 10).digitChar :: ds := by
          rw [hstep]; simp only [hdiv, ↓reduceIte]
        have hn10 : n < 10 := by omega
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hn10
        rw [h1, hmod, List.foldl_cons]
        simp only [hneU n hn10, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        have hval : (Nat.digitChar n).toNat - '0'.toNat = n := digitChar_val' hn10
        rw [hval]
      · have h1 : Nat.toDigitsCore 10 (fuel + 1) n ds =
            Nat.toDigitsCore 10 fuel (n / 10) ((n % 10).digitChar :: ds) := by
          rw [hstep]; simp only [hdiv, ↓reduceIte]
        have hmod10 : n % 10 < 10 := Nat.mod_lt n (by omega)
        rw [h1]
        have hds' : ∀ c ∈ (n % 10).digitChar :: ds, isAsciiDigit c = true := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | htl
          · exact digitChar_isAsciiDigit hmod10
          · exact hds c htl
        rw [ih (n / 10) ((n % 10).digitChar :: ds) (by omega) hds', List.foldl_cons]
        simp only [hneU (n % 10) hmod10, ↓reduceIte]
        have hval : (Nat.digitChar (n % 10)).toNat - '0'.toNat = n % 10 := digitChar_val' hmod10
        rw [hval, Nat.mul_comm (n / 10) 10, Nat.div_add_mod n 10]

theorem toNat?_natRepr_succ (n : Nat) : (Nat.repr (n + 1)).toNat? = some (n + 1) := by
  obtain ⟨c, cs, hdigs, hcPos, hcsDig⟩ :=
    toDigitsCore_pos_spec (n + 2) (n + 1) [] (by omega) (by omega) (by simp)
  have hlist : (Nat.repr (n + 1)).toList = Nat.toDigitsCore 10 (n + 2) (n + 1) [] := by
    unfold Nat.repr Nat.toDigits; exact String.toList_ofList
  have hallDig : ∀ x ∈ Nat.toDigitsCore 10 (n + 2) (n + 1) [], isAsciiDigit x = true := by
    rw [hdigs]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · simp only [isAsciiPosDigit, Bool.and_eq_true, decide_eq_true_eq] at hcPos
      simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq]; omega
    · exact hcsDig x htl
  have hisNat : (Nat.repr (n + 1)).toSlice.isNat = true := by
    unfold String.Slice.isNat
    dsimp only
    rw [String.Slice.forIn_eq_forIn_toList, String.copy_toSlice, hlist]
    have hstep := list_forIn_isNat_digits' (Nat.toDigitsCore 10 (n + 2) (n + 1) []) hallDig false
    simp only [bind]
    rw [hstep, hdigs]
    rfl
  unfold String.toNat? String.Slice.toNat?
  simp only [hisNat, ↓reduceIte]
  rw [String.Slice.foldl_eq_foldl_toList, String.copy_toSlice, hlist]
  congr 1
  exact foldl_toDigitsCore (n + 2) (n + 1) [] (by omega) (by simp)

/-! ### Section 1b: Stage 0/1 Token Lexer Round-Trip -/

/-- A single Stage 1 token guaranteed to lex back to itself when separated by ASCII spaces/newlines. -/
inductive ValidStage1Token : String → Prop where
  | delim {b : UInt8} (hb : isSingleDelimByte b = true) :
      ValidStage1Token (bytesToRawString [b])
  | ident {s : String} (hs : isIdTok s = true) : ValidStage1Token s
  | blank : ValidStage1Token "_"
  | zero : ValidStage1Token "0"
  | num {s : String} (hs : isNumTok s = true) : ValidStage1Token s
  | math {s : String} (hs : isMathTokUtf8 s = true) : ValidStage1Token s

private theorem identStart_byte_props (b : UInt8) (h : isIdentStartByte b = true) :
    b ≠ 0 ∧ isForbiddenWs b = false := by revert b h; decide

private theorem digit_byte_props (b : UInt8) (h : isDigitByte b = true) :
    b ≠ 0 ∧ isForbiddenWs b = false := by revert b h; decide

private theorem posDigit_byte_props (b : UInt8) (h : isPosDigitByte b = true) :
    b ≠ 0 ∧ isForbiddenWs b = false := by revert b h; decide

private theorem isAsciiIdentStart_byte {c : Char} (h : isAsciiIdentStart c = true) :
    c.toNat < 128 ∧ isIdentStartByte (UInt8.ofNat c.toNat) = true ∧
    UInt8.ofNat c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false := by
  simp only [isAsciiIdentStart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hlt : c.toNat < 128 := by omega
  have hval : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp [Nat.mod_eq_of_lt (by omega : c.toNat < 256)]
  have his : isIdentStartByte (UInt8.ofNat c.toNat) = true := by
    simp only [isIdentStartByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      UInt8.le_iff_toNat_le, UInt8.ext_iff, hval,
      show (65 : UInt8).toNat = 65 from rfl, show (90 : UInt8).toNat = 90 from rfl,
      show (97 : UInt8).toNat = 97 from rfl, show (122 : UInt8).toNat = 122 from rfl,
      show (95 : UInt8).toNat = 95 from rfl]
    omega
  have hp := identStart_byte_props _ his
  exact ⟨hlt, his, hp.1, hp.2⟩

theorem isAsciiDigit_byte {c : Char} (h : isAsciiDigit c = true) :
    c.toNat < 128 ∧ isDigitByte (UInt8.ofNat c.toNat) = true ∧
    UInt8.ofNat c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false := by
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlt : c.toNat < 128 := by omega
  have hval : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp [Nat.mod_eq_of_lt (by omega : c.toNat < 256)]
  have hid : isDigitByte (UInt8.ofNat c.toNat) = true := by
    simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hval]
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57
    omega
  have hp := digit_byte_props _ hid
  exact ⟨hlt, hid, hp.1, hp.2⟩

theorem isAsciiPosDigit_byte {c : Char} (h : isAsciiPosDigit c = true) :
    c.toNat < 128 ∧ isPosDigitByte (UInt8.ofNat c.toNat) = true ∧
    UInt8.ofNat c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false := by
  simp only [isAsciiPosDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlt : c.toNat < 128 := by omega
  have hval : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp [Nat.mod_eq_of_lt (by omega : c.toNat < 256)]
  have hid : isPosDigitByte (UInt8.ofNat c.toNat) = true := by
    simp only [isPosDigitByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hval]
    change 49 ≤ c.toNat ∧ c.toNat ≤ 57
    omega
  have hp := posDigit_byte_props _ hid
  exact ⟨hlt, hid, hp.1, hp.2⟩

theorem isAsciiIdentRest_byte {c : Char} (h : isAsciiIdentRest c = true) :
    c.toNat < 128 ∧ isIdentRestByte (UInt8.ofNat c.toNat) = true ∧
    UInt8.ofNat c.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat c.toNat) = false := by
  simp only [isAsciiIdentRest, Bool.or_eq_true] at h
  rcases h with hs | hd
  · obtain ⟨h1, h2, h3, h4⟩ := isAsciiIdentStart_byte hs
    exact ⟨h1, by simp [isIdentRestByte, h2], h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := isAsciiDigit_byte hd
    exact ⟨h1, by simp [isIdentRestByte, h2], h3, h4⟩

theorem isAsciiString_of_isIdTok {s : String} (h : isIdTok s = true) : IsAsciiString s := by
  intro c hc
  unfold isIdTok at h
  cases hl : s.toList with
  | nil => simp [hl] at h
  | cons c0 cs =>
      rw [hl] at h hc
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hc with rfl | htl
      · exact (isAsciiIdentStart_byte h.1.1).1
      · exact (isAsciiIdentRest_byte ((List.all_eq_true.mp h.1.2) c htl)).1

theorem isAsciiString_of_isNumTok {s : String} (h : isNumTok s = true) : IsAsciiString s := by
  intro c hc
  unfold isNumTok at h
  cases hl : s.toList with
  | nil => simp [hl] at h
  | cons c0 cs =>
      rw [hl] at h hc
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hc with rfl | htl
      · exact (isAsciiPosDigit_byte h.1).1
      · exact (isAsciiDigit_byte ((List.all_eq_true.mp h.2) c htl)).1

private theorem singleDelim_valid (b : UInt8) (hb : isSingleDelimByte b = true) :
    b < 0x80 ∧ b ≠ 0 ∧ isForbiddenWs b = false := by
  revert b hb; decide

private theorem validStage1Token_step {t : String} {rest : List UInt8} {rtoks : List String}
    (ht : ValidStage1Token t)
    (hstop : ∀ c r, rest = c :: r → isIdentRestByte c = false)
    (hrest : Stage1ValidLex rest rtoks) :
    Stage1ValidLex (rawStringToBytes t ++ rest) (t :: rtoks) := by
  cases ht with
  | @delim b hb =>
      have hbv := singleDelim_valid b hb
      have hbytes : rawStringToBytes (bytesToRawString [b]) = [b] := rawStringToBytes_bytesToRawString [b]
      rw [hbytes]
      refine ⟨.ascii hbv.1 hrest.1, ?_, .delim hb hrest.2.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨hbv.2.1, hbv.2.2⟩
      · exact hrest.2.1 x htl
  | blank =>
      have hbytes : rawStringToBytes "_" = [0x5F] := rfl
      have h5f : bytesToRawString [0x5F] = "_" := rfl
      rw [hbytes]
      refine ⟨.ascii (by decide) hrest.1, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | htl
        · decide
        · exact hrest.2.1 x htl
      · have hlex := LexesTo.ident (b := 0x5F) (more := []) (by decide) (by simp) hstop hrest.2.2
        simpa only [h5f, List.nil_append, List.singleton_append] using hlex
  | zero =>
      have hbytes : rawStringToBytes "0" = [0x30] := rfl
      rw [hbytes]
      refine ⟨.ascii (by decide) hrest.1, ?_, .numZero hstop hrest.2.2⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | htl
      · decide
      · exact hrest.2.1 x htl
  | ident hs =>
      have hascii : IsAsciiString t := isAsciiString_of_isIdTok hs
      have hrt := bytesToRawString_rawStringToBytes (isByteString_of_ascii hascii)
      unfold isIdTok at hs
      cases hl : t.toList with
      | nil => simp [hl] at hs
      | cons c0 cs =>
          rw [hl] at hs
          simp only [Bool.and_eq_true] at hs
          obtain ⟨hbLt, hbStart, hbN0, hbNoFw⟩ := isAsciiIdentStart_byte hs.1.1
          have hcsAll := List.all_eq_true.mp hs.1.2
          have hraw : rawStringToBytes t = UInt8.ofNat c0.toNat :: cs.map (fun c => UInt8.ofNat c.toNat) := by
            simp [rawStringToBytes, hl]
          have hpreValid : ValidUtf8 (rawStringToBytes t) ∧
              ∀ x ∈ rawStringToBytes t, x ≠ 0 ∧ isForbiddenWs x = false := by
            rw [hraw]
            refine ⟨validUtf8_of_all_ascii ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hm
              · exact UInt8.lt_iff_toNat_lt.mpr (by simp [Nat.mod_eq_of_lt (by omega : c0.toNat < 256)]; exact hbLt)
              · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                have hcLt := (isAsciiIdentRest_byte (hcsAll c hc)).1
                exact UInt8.lt_iff_toNat_lt.mpr (by simp [Nat.mod_eq_of_lt (by omega : c.toNat < 256)]; exact hcLt)
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hm
              · exact ⟨hbN0, hbNoFw⟩
              · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                have hcb := isAsciiIdentRest_byte (hcsAll c hc)
                exact ⟨hcb.2.2.1, hcb.2.2.2⟩
          obtain ⟨hu, hnf⟩ := bytesValid_append hpreValid ⟨hrest.1, hrest.2.1⟩
          refine ⟨hu, hnf, ?_⟩
          rw [hraw, List.cons_append]
          have hlex := LexesTo.ident hbStart
            (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (isAsciiIdentRest_byte (hcsAll c hc)).2.1)
            hstop hrest.2.2
          rwa [← hraw, hrt] at hlex
  | num hs =>
      have hascii : IsAsciiString t := isAsciiString_of_isNumTok hs
      have hrt := bytesToRawString_rawStringToBytes (isByteString_of_ascii hascii)
      unfold isNumTok at hs
      cases hl : t.toList with
      | nil => simp [hl] at hs
      | cons c0 cs =>
          rw [hl] at hs
          simp only [Bool.and_eq_true] at hs
          obtain ⟨hbLt, hbPos, hbN0, hbNoFw⟩ := isAsciiPosDigit_byte hs.1
          have hcsAll := List.all_eq_true.mp hs.2
          have hraw : rawStringToBytes t = UInt8.ofNat c0.toNat :: cs.map (fun c => UInt8.ofNat c.toNat) := by
            simp [rawStringToBytes, hl]
          have hpreValid : ValidUtf8 (rawStringToBytes t) ∧
              ∀ x ∈ rawStringToBytes t, x ≠ 0 ∧ isForbiddenWs x = false := by
            rw [hraw]
            refine ⟨validUtf8_of_all_ascii ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hm
              · exact UInt8.lt_iff_toNat_lt.mpr (by simp [Nat.mod_eq_of_lt (by omega : c0.toNat < 256)]; exact hbLt)
              · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                have hcLt := (isAsciiDigit_byte (hcsAll c hc)).1
                exact UInt8.lt_iff_toNat_lt.mpr (by simp [Nat.mod_eq_of_lt (by omega : c.toNat < 256)]; exact hcLt)
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hm
              · exact ⟨hbN0, hbNoFw⟩
              · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                have hcb := isAsciiDigit_byte (hcsAll c hc)
                exact ⟨hcb.2.2.1, hcb.2.2.2⟩
          obtain ⟨hu, hnf⟩ := bytesValid_append hpreValid ⟨hrest.1, hrest.2.1⟩
          refine ⟨hu, hnf, ?_⟩
          rw [hraw, List.cons_append]
          have hlex := LexesTo.numPos hbPos
            (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (isAsciiDigit_byte (hcsAll c hc)).2.1)
            hstop hrest.2.2
          rwa [← hraw, hrt] at hlex
  | math hs =>
      unfold isMathTokUtf8 at hs
      cases hl : t.toList with
      | nil => simp [hl] at hs
      | cons c0 cs =>
          rw [hl] at hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨⟨⟨rfl, hlast⟩, hmid⟩, hchk⟩ := hs
          have hcsNe : cs ≠ [] := by intro he; rw [he] at hlast; simp at hlast
          have hcsSplit : cs = cs.dropLast ++ ['$'] := by
            have h1 := List.dropLast_append_getLast hcsNe
            have hgl : cs.getLast hcsNe = '$' := by
              rw [List.getLast?_eq_some_getLast hcsNe] at hlast
              exact Option.some.inj hlast
            rw [hgl] at h1; exact h1.symm
          have hbyteS : IsByteString t := by
            intro c hc
            rw [hl] at hc
            rcases List.mem_cons.mp hc with rfl | htl
            · decide
            · rw [hcsSplit, List.mem_append, List.mem_singleton] at htl
              rcases htl with hdl | rfl
              · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hmid c hdl)).2 |> of_decide_eq_true
              · decide
          have hrt := bytesToRawString_rawStringToBytes hbyteS
          have hraw : rawStringToBytes t =
              0x24 :: (cs.dropLast.map fun c => UInt8.ofNat c.toNat) ++ [0x24] := by
            conv_lhs => rw [rawStringToBytes, hl, hcsSplit]
            rw [List.map_cons, List.map_append, List.map_singleton]
            rfl
          have hbv : ValidUtf8 (rawStringToBytes t) ∧
              ∀ x ∈ rawStringToBytes t, x ≠ 0 ∧ isForbiddenWs x = false := by
            have hraw0 : rawStringToBytes t = ('$'::cs).map fun ch => UInt8.ofNat ch.toNat := by
              simp [rawStringToBytes, hl]
            rw [hraw0]
            exact (specCheckBytes_iff _).mp hchk
          obtain ⟨hu, hnf⟩ := bytesValid_append hbv ⟨hrest.1, hrest.2.1⟩
          refine ⟨hu, hnf, ?_⟩
          have hnoDollar : ∀ x ∈ cs.dropLast.map (fun c => UInt8.ofNat c.toNat), x ≠ 0x24 := by
            intro x hx
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            have hpair := List.all_eq_true.mp hmid c hc
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpair
            intro heq
            have hnat : c.toNat = '$'.toNat := by
              have h1 := congrArg UInt8.toNat heq
              simp [Nat.mod_eq_of_lt hpair.2] at h1
              exact h1
            exact hpair.1 (Char.ext (UInt32.ext hnat))
          have hlex := LexesTo.math hnoDollar hrest.2.2
          rw [← hraw, hrt] at hlex
          simpa only [hraw, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using hlex

private theorem stage1ValidLex_blank_cons {b : UInt8} {bs : List UInt8} {toks : List String}
    (hb : isBlankByte b = true) (h : Stage1ValidLex bs toks) :
    Stage1ValidLex (b :: bs) toks := by
  have hinfo : b < 0x80 ∧ b ≠ 0 ∧ isForbiddenWs b = false := by revert b hb; decide
  refine ⟨.ascii hinfo.1 h.1, ?_, .blank hb h.2.2⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | htl
  · exact ⟨hinfo.2.1, hinfo.2.2⟩
  · exact h.2.1 x htl

theorem stage1ValidLex_joinTokens {toks : List String} {rest : List UInt8} {rtoks : List String}
    (htoks : ∀ t ∈ toks, ValidStage1Token t)
    (hstop : ∀ c r, rest = c :: r → isIdentRestByte c = false)
    (hrest : Stage1ValidLex rest rtoks) :
    Stage1ValidLex (rawStringToBytes (joinSep " " toks) ++ rest) (toks ++ rtoks) := by
  induction toks with
  | nil =>
      simpa [joinSep, rawStringToBytes] using hrest
  | cons t ts ih =>
      cases ts with
      | nil =>
          simpa [joinSep] using validStage1Token_step (htoks t List.mem_cons_self) hstop hrest
      | cons t2 tr =>
          change Stage1ValidLex (rawStringToBytes (t ++ " " ++ joinSep " " (t2 :: tr)) ++ rest)
            (t :: (t2 :: tr) ++ rtoks)
          rw [rawStringToBytes_append, rawStringToBytes_append, List.append_assoc, List.append_assoc]
          have hsp : rawStringToBytes " " = [0x20] := rfl
          rw [hsp, List.singleton_append]
          have htail := ih (fun x hx => htoks x (List.mem_cons_of_mem _ hx))
          have htail' := stage1ValidLex_blank_cons (b := 0x20) (by decide) htail
          exact validStage1Token_step (htoks t List.mem_cons_self)
            (fun c _ hc => by cases hc; decide) htail'

/-! ### Section 1c: Token & Parse-Tree Emitters for All 11 Non-IO `RawStmt` Forms -/

def printPrecTok : RawPrec → String
  | .num 0 => "0"
  | .num (n + 1) => Nat.repr (n + 1)
  | .max => "max"

def precTree : RawPrec → Tree
  | .num 0 => .node "prec_zero" []
  | .num (n + 1) => .node "prec_number" [.leaf "num_tok" (Nat.repr (n + 1))]
  | .max => .node "prec_max" []

def idsTree : List String → Tree
  | [] => .node "ids_empty" []
  | x :: xs => .node "ids_more" [.leaf "id_tok" x, idsTree xs]

def bidsTokens : List (Option String) → List String
  | [] => []
  | some x :: xs => x :: bidsTokens xs
  | none :: xs => "_" :: bidsTokens xs

def bidsTree : List (Option String) → Tree
  | [] => .node "bids_empty" []
  | some x :: xs => .node "bids_more" [.leaf "id_tok" x, bidsTree xs]
  | none :: xs => .node "bids_blank" [bidsTree xs]

def dummyIdsTokens : List (Option String × Bool) → List String
  | [] => []
  | (some x, true) :: xs => "." :: x :: dummyIdsTokens xs
  | (some x, false) :: xs => x :: dummyIdsTokens xs
  | (none, _) :: xs => "_" :: dummyIdsTokens xs

def dummyIdsTree : List (Option String × Bool) → Tree
  | [] => .node "dummy_ids_empty" []
  | (some x, true) :: xs => .node "dummy_ids_more" [.node "dummy_dot" [.leaf "id_tok" x], dummyIdsTree xs]
  | (some x, false) :: xs => .node "dummy_ids_more" [.node "dummy_plain" [.leaf "id_tok" x], dummyIdsTree xs]
  | (none, _) :: xs => .node "dummy_ids_more" [.node "dummy_blank" [], dummyIdsTree xs]

def typTokens (s : String) (deps : List String) : List String :=
  s :: deps

def typTree (s : String) (deps : List String) : Tree :=
  .node "typ_deps" [.leaf "id_tok" s, idsTree deps]

def arrowTokens : List RawArrowItem → List String
  | [.type s d] => typTokens s d
  | .type s d :: rest => typTokens s d ++ ">" :: arrowTokens rest
  | _ => []

def arrowTree : List RawArrowItem → Tree
  | [.type s d] => .node "arrow_last" [typTree s d]
  | .type s d :: rest => .node "arrow_more" [typTree s d, arrowTree rest]
  | _ => .node "arrow_last" [typTree "" []]

def farrowTokens : List RawArrowItem → List String
  | [.formula m] => [m]
  | .type s d :: rest => typTokens s d ++ ">" :: farrowTokens rest
  | .formula m :: rest => m :: ">" :: farrowTokens rest
  | [] => []

def farrowTree : List RawArrowItem → Tree
  | [.formula m] => .node "farrow_last" [.leaf "math_tok" m]
  | .type s d :: rest => .node "farrow_type" [typTree s d, farrowTree rest]
  | .formula m :: rest => .node "farrow_hyp" [.leaf "math_tok" m, farrowTree rest]
  | [] => .node "farrow_last" [.leaf "math_tok" ""]

def tbinderGroupTokens : RawGroup → List String
  | .vars bs =>
      match bs with
      | [] => ["(", ":", "", ")"]
      | b :: _ =>
          if b.bound then "{" :: bs.filterMap RawBinder.name ++ ":" :: typTokens b.sort b.deps ++ ["}"]
          else "(" :: bidsTokens (bs.map RawBinder.name) ++ ":" :: typTokens b.sort b.deps ++ [")"]
  | .hyps _ _ => []

def tbinderGroupTree : RawGroup → Tree
  | .vars bs =>
      match bs with
      | [] => .node "tbinder_regular" [bidsTree [], typTree "" []]
      | b :: _ =>
          if b.bound then .node "tbinder_bound" [idsTree (bs.filterMap RawBinder.name), typTree b.sort b.deps]
          else .node "tbinder_regular" [bidsTree (bs.map RawBinder.name), typTree b.sort b.deps]
  | .hyps _ _ => .node "tbinder_regular" [bidsTree [], typTree "" []]

def tbindersTokens : List RawGroup → List String
  | [] => []
  | g :: gs => tbinderGroupTokens g ++ tbindersTokens gs

def tbindersTree : List RawGroup → Tree
  | [] => .node "tbinders_empty" []
  | g :: gs => .node "tbinders_more" [tbinderGroupTree g, tbindersTree gs]

def dbinderGroupTokens : RawGroup → List String
  | .vars bs =>
      match bs with
      | [] => ["(", ":", "", ")"]
      | b :: _ =>
          let dxs := bs.map fun x => (x.name, x.dummy)
          if b.bound then "{" :: dummyIdsTokens dxs ++ ":" :: typTokens b.sort b.deps ++ ["}"]
          else "(" :: dummyIdsTokens dxs ++ ":" :: typTokens b.sort b.deps ++ [")"]
  | .hyps _ _ => []

def dbinderGroupTree : RawGroup → Tree
  | .vars bs =>
      match bs with
      | [] => .node "dbinder_regular" [dummyIdsTree [], typTree "" []]
      | b :: _ =>
          let dxs := bs.map fun x => (x.name, x.dummy)
          if b.bound then .node "dbinder_bound" [dummyIdsTree dxs, typTree b.sort b.deps]
          else .node "dbinder_regular" [dummyIdsTree dxs, typTree b.sort b.deps]
  | .hyps _ _ => .node "dbinder_regular" [dummyIdsTree [], typTree "" []]

def dbindersTokens : List RawGroup → List String
  | [] => []
  | g :: gs => dbinderGroupTokens g ++ dbindersTokens gs

def dbindersTree : List RawGroup → Tree
  | [] => .node "dbinders_empty" []
  | g :: gs => .node "dbinders_more" [dbinderGroupTree g, dbindersTree gs]

def fbinderGroupTokens : RawGroup → List String
  | .vars bs =>
      match bs with
      | [] => ["(", ":", "", ")"]
      | b :: _ =>
          if b.bound then "{" :: bs.filterMap RawBinder.name ++ ":" :: typTokens b.sort b.deps ++ ["}"]
          else "(" :: bidsTokens (bs.map RawBinder.name) ++ ":" :: typTokens b.sort b.deps ++ [")"]
  | .hyps cnt m => "(" :: List.replicate cnt "_" ++ [":", m, ")"]

def fbinderGroupTree : RawGroup → Tree
  | .vars bs =>
      match bs with
      | [] => .node "fbinder_regular" [bidsTree [], typTree "" []]
      | b :: _ =>
          if b.bound then .node "fbinder_bound" [idsTree (bs.filterMap RawBinder.name), typTree b.sort b.deps]
          else .node "fbinder_regular" [bidsTree (bs.map RawBinder.name), typTree b.sort b.deps]
  | .hyps cnt m => .node "fbinder_hyp" [bidsTree (List.replicate cnt none), .leaf "math_tok" m]

def fbindersTokens : List RawGroup → List String
  | [] => []
  | g :: gs => fbinderGroupTokens g ++ fbindersTokens gs

def fbindersTree : List RawGroup → Tree
  | [] => .node "fbinders_empty" []
  | g :: gs => .node "fbinders_more" [fbinderGroupTree g, fbindersTree gs]

def nlitsTokens : List RawNLit → List String
  | [] => []
  | .const m p :: rest => "(" :: m :: ":" :: printPrecTok p :: ")" :: nlitsTokens rest
  | .var x :: rest => x :: nlitsTokens rest

def nlitsTree : List RawNLit → Tree
  | [] => .node "nlits_empty" []
  | .const m p :: rest =>
      .node "nlits_more"
        [.node "nlit_const" [.node "prec_const_one" [.leaf "math_tok" m, precTree p]], nlitsTree rest]
  | .var x :: rest =>
      .node "nlits_more" [.node "nlit_var" [.leaf "id_tok" x], nlitsTree rest]

/-- Stage 1 token list for every non-I/O `RawStmt`. -/
def rawStmtTokens : RawStmt → List String
  | .sort name p s pr f =>
      (if p then ["pure"] else []) ++
      (if s then ["strict"] else []) ++
      (if pr then ["provable"] else []) ++
      (if f then ["free"] else []) ++
      ["sort", name, ";"]
  | .term name gs ar =>
      ["term", name] ++ tbindersTokens gs ++ [":"] ++ arrowTokens ar ++ [";"]
  | .def_ name gs ar none =>
      ["def", name] ++ dbindersTokens gs ++ [":"] ++ arrowTokens ar ++ [";"]
  | .def_ name gs ar (some m) =>
      ["def", name] ++ dbindersTokens gs ++ [":"] ++ arrowTokens ar ++ ["=", m, ";"]
  | .axiom_ name gs ar =>
      ["axiom", name] ++ fbindersTokens gs ++ [":"] ++ farrowTokens ar ++ [";"]
  | .theorem_ name gs ar =>
      ["theorem", name] ++ fbindersTokens gs ++ [":"] ++ farrowTokens ar ++ [";"]
  | .delimiter l r =>
      ["delimiter", l, r, ";"]
  | .prefix_ f m p =>
      ["prefix", f, ":", m, "prec", printPrecTok p, ";"]
  | .infix_ false f m p =>
      ["infixl", f, ":", m, "prec", printPrecTok p, ";"]
  | .infix_ true f m p =>
      ["infixr", f, ":", m, "prec", printPrecTok p, ";"]
  | .coercion f a b =>
      ["coercion", f, ":", a, ">", b, ";"]
  | .notation f gs rs rd hm hp lits =>
      ["notation", f] ++ tbindersTokens gs ++ [":"] ++ typTokens rs rd ++
      ["=", "(", hm, ":", printPrecTok hp, ")"] ++ nlitsTokens lits ++ [";"]
  | .input_ _ => []
  | .output_ _ => []

/-- Exact Stage 1 derivation tree for every non-I/O `RawStmt`. -/
def rawStmtTree : RawStmt → Tree
  | .sort name p s pr f =>
      .node "statement_sort"
        [ .node (if p then "pure_yes" else "pure_no") [],
          .node (if s then "strict_yes" else "strict_no") [],
          .node (if pr then "provable_yes" else "provable_no") [],
          .node (if f then "free_yes" else "free_no") [],
          .leaf "id_tok" name ]
  | .term name gs ar =>
      .node "statement_term" [.leaf "id_tok" name, tbindersTree gs, arrowTree ar]
  | .def_ name gs ar none =>
      .node "statement_def_abstract" [.leaf "id_tok" name, dbindersTree gs, arrowTree ar]
  | .def_ name gs ar (some m) =>
      .node "statement_def_value" [.leaf "id_tok" name, dbindersTree gs, arrowTree ar, .leaf "math_tok" m]
  | .axiom_ name gs ar =>
      .node "statement_axiom" [.leaf "id_tok" name, fbindersTree gs, farrowTree ar]
  | .theorem_ name gs ar =>
      .node "statement_theorem" [.leaf "id_tok" name, fbindersTree gs, farrowTree ar]
  | .delimiter l r =>
      .node "statement_delimiter_lr" [.leaf "math_tok" l, .leaf "math_tok" r]
  | .prefix_ f m p =>
      .node "statement_prefix" [.leaf "id_tok" f, .leaf "math_tok" m, precTree p]
  | .infix_ false f m p =>
      .node "statement_infixl" [.leaf "id_tok" f, .leaf "math_tok" m, precTree p]
  | .infix_ true f m p =>
      .node "statement_infixr" [.leaf "id_tok" f, .leaf "math_tok" m, precTree p]
  | .coercion f a b =>
      .node "statement_coercion" [.leaf "id_tok" f, .leaf "id_tok" a, .leaf "id_tok" b]
  | .notation f gs rs rd hm hp lits =>
      .node "statement_notation"
        [ .leaf "id_tok" f, tbindersTree gs, typTree rs rd,
          .node "prec_const_one" [.leaf "math_tok" hm, precTree hp], nlitsTree lits ]
  | .input_ _ => .node "file_empty" []
  | .output_ _ => .node "file_empty" []

def rawStmtsTree : List RawStmt → Tree
  | [] => .node "file_empty" []
  | s :: rest => .node "file_more" [rawStmtTree s, rawStmtsTree rest]

/-- Standalone concrete-syntax `.mm0` printer for a single `RawStmt`. -/
def printRawStmt (s : RawStmt) : String :=
  joinSep " " (rawStmtTokens s)

/-- Standalone concrete-syntax `.mm0` printer for a list of `RawStmt`s. -/
def printRawStmts (stmts : List RawStmt) : String :=
  joinSep "\n" (stmts.map printRawStmt)

/-! ### Section 1d: Syntactic Validity & Stage 0/1 Exact Round-Trip Proof -/

/-- Well-formedness of a `term` / `notation` binder group for Stage 1 round-trip. -/
def ValidTBinderGroup : RawGroup → Prop
  | .vars (b :: bs) =>
      isIdTok b.sort = true ∧ (∀ d ∈ b.deps, isIdTok d = true) ∧
      (∀ x ∈ b :: bs, x.sort = b.sort ∧ x.deps = b.deps ∧ x.bound = b.bound ∧ x.dummy = false) ∧
      (if b.bound then ∀ x ∈ b :: bs, ∃ nm, x.name = some nm ∧ isIdTok nm = true
       else ∀ x ∈ b :: bs, ∀ nm, x.name = some nm → isIdTok nm = true)
  | _ => False

/-- Well-formedness of a `def` binder group for Stage 1 round-trip. -/
def ValidDBinderGroup : RawGroup → Prop
  | .vars (b :: bs) =>
      isIdTok b.sort = true ∧ (∀ d ∈ b.deps, isIdTok d = true) ∧
      (∀ x ∈ b :: bs, x.sort = b.sort ∧ x.deps = b.deps ∧ x.bound = b.bound) ∧
      (∀ x ∈ b :: bs, match x.name with
        | some nm => isIdTok nm = true
        | none => x.dummy = false)
  | _ => False

/-- Well-formedness of an `axiom` / `theorem` binder group for Stage 1 round-trip. -/
def ValidFBinderGroup : RawGroup → Prop
  | .vars bs => ValidTBinderGroup (.vars bs)
  | .hyps _ m => isMathTokUtf8 m = true

/-- Well-formedness of a `term` / `def` arrow item list. -/
inductive ValidArrow : List RawArrowItem → Prop where
  | last {s : String} {d : List String}
      (hs : isIdTok s = true) (hd : ∀ x ∈ d, isIdTok x = true) :
      ValidArrow [.type s d]
  | more {s : String} {d : List String} {rest : List RawArrowItem}
      (hs : isIdTok s = true) (hd : ∀ x ∈ d, isIdTok x = true) (hr : ValidArrow rest) :
      ValidArrow (.type s d :: rest)

/-- Well-formedness of an `axiom` / `theorem` formula-arrow item list. -/
inductive ValidFArrow : List RawArrowItem → Prop where
  | last {m : String} (hm : isMathTokUtf8 m = true) :
      ValidFArrow [.formula m]
  | type {s : String} {d : List String} {rest : List RawArrowItem}
      (hs : isIdTok s = true) (hd : ∀ x ∈ d, isIdTok x = true) (hr : ValidFArrow rest) :
      ValidFArrow (.type s d :: rest)
  | hyp {m : String} {rest : List RawArrowItem}
      (hm : isMathTokUtf8 m = true) (hr : ValidFArrow rest) :
      ValidFArrow (.formula m :: rest)

/-- Well-formedness of a `notation` literal item. -/
def ValidNLit : RawNLit → Prop
  | .const m _ => isMathTokUtf8 m = true
  | .var x => isIdTok x = true

/-- Syntactic validity of a Stage 1 non-I/O `RawStmt` for exact print-parse invertibility. -/
def ValidRawStmt : RawStmt → Prop
  | .sort name _ _ _ _ => isIdTok name = true
  | .term name gs ar =>
      isIdTok name = true ∧ (∀ g ∈ gs, ValidTBinderGroup g) ∧ ValidArrow ar
  | .def_ name gs ar none =>
      isIdTok name = true ∧ (∀ g ∈ gs, ValidDBinderGroup g) ∧ ValidArrow ar
  | .def_ name gs ar (some m) =>
      isIdTok name = true ∧ (∀ g ∈ gs, ValidDBinderGroup g) ∧ ValidArrow ar ∧ isMathTokUtf8 m = true
  | .axiom_ name gs ar =>
      isIdTok name = true ∧ (∀ g ∈ gs, ValidFBinderGroup g) ∧ ValidFArrow ar
  | .theorem_ name gs ar =>
      isIdTok name = true ∧ (∀ g ∈ gs, ValidFBinderGroup g) ∧ ValidFArrow ar
  | .delimiter l r => isMathTokUtf8 l = true ∧ isMathTokUtf8 r = true
  | .prefix_ f m _ => isIdTok f = true ∧ isMathTokUtf8 m = true
  | .infix_ _ f m _ => isIdTok f = true ∧ isMathTokUtf8 m = true
  | .coercion f a b => isIdTok f = true ∧ isIdTok a = true ∧ isIdTok b = true
  | .notation f gs rs rd hm _ lits =>
      isIdTok f = true ∧ (∀ g ∈ gs, ValidTBinderGroup g) ∧
      isIdTok rs = true ∧ (∀ d ∈ rd, isIdTok d = true) ∧
      isMathTokUtf8 hm = true ∧ (∀ l ∈ lits, ValidNLit l)
  | .input_ _ => False
  | .output_ _ => False

theorem validTok_delim_str {s : String} {b : UInt8}
    (hs : s = bytesToRawString [b]) (hb : isSingleDelimByte b = true) :
    ValidStage1Token s := hs ▸ .delim hb

private theorem validTok_prec (p : RawPrec) : ValidStage1Token (printPrecTok p) := by
  cases p with
  | max => exact .ident (by decide)
  | num n =>
      cases n with
      | zero => exact .zero
      | succ k => exact .num (isNumTok_natRepr_succ k)

private theorem prec_derives (p : RawPrec) :
    Derives mm0Stage1Grammar "prec" [printPrecTok p] (precTree p) ∧
    decodePrec (precTree p) = some p := by
  cases p with
  | max =>
      refine ⟨Derives.node ⟨"prec_max", "prec", [.lit "max"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
        (.lit "max" .nil), rfl⟩
  | num n =>
      cases n with
      | zero =>
          refine ⟨Derives.node ⟨"prec_zero", "prec", [.lit "0"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
            (.lit "0" .nil), rfl⟩
      | succ k =>
          refine ⟨Derives.node ⟨"prec_number", "prec", [.tok "num_tok"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
            (.tok "num_tok" (Nat.repr (k + 1))
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, isNumTok_natRepr_succ k]) .nil), ?_⟩
          simp [precTree, decodePrec, decodeLeaf, toNat?_natRepr_succ k]

theorem derivesItems_cast {g : GSLT.Readers.TreeCheck.Grammar} {syms : List GSLT.Readers.SLR.Sym}
    {toks1 toks2 : List String} {ts : List Tree}
    (d : DerivesItems g syms toks1 ts) (h : toks1 = toks2) : DerivesItems g syms toks2 ts := h ▸ d

private theorem ids_derives {xs : List String} (h : ∀ x ∈ xs, isIdTok x = true) :
    (∀ t ∈ xs, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "ids" xs (idsTree xs) ∧
    decodeIds (idsTree xs) = some xs := by
  induction xs with
  | nil =>
      refine ⟨by simp, Derives.node ⟨"ids_empty", "ids", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons x rest ih =>
      have hx := h x List.mem_cons_self
      obtain ⟨hv, hd, hdec⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ .ident hx) (hv t), ?_, ?_⟩
      · exact Derives.node ⟨"ids_more", "ids", [.tok "id_tok", .nt "ids"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
          (derivesItems_cast
            (DerivesItems.tok "id_tok" x (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hx]) (.nt "ids" hd .nil))
            (by simp))
      · simp [idsTree, decodeIds, decodeLeaf, hdec]

private theorem bids_derives {xs : List (Option String)}
    (h : ∀ x ∈ xs, ∀ nm, x = some nm → isIdTok nm = true) :
    (∀ t ∈ bidsTokens xs, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "bids" (bidsTokens xs) (bidsTree xs) ∧
    decodeBids (bidsTree xs) = some xs := by
  induction xs with
  | nil =>
      refine ⟨by simp [bidsTokens],
        Derives.node ⟨"bids_empty", "bids", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons x rest ih =>
      obtain ⟨hv, hd, hdec⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      cases x with
      | none =>
          refine ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ .blank) (hv t), ?_, ?_⟩
          · exact Derives.node ⟨"bids_blank", "bids", [.lit "_", .nt "bids"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
              (derivesItems_cast (DerivesItems.lit "_" (.nt "bids" hd .nil)) (by simp [bidsTokens]))
          · simp [bidsTree, decodeBids, hdec]
      | some nm =>
          have hnm := h (some nm) List.mem_cons_self nm rfl
          refine ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ .ident hnm) (hv t), ?_, ?_⟩
          · exact Derives.node ⟨"bids_more", "bids", [.tok "id_tok", .nt "bids"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
              (derivesItems_cast
                (DerivesItems.tok "id_tok" nm (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                  (by simp [mm0Stage1Grammar, inSortUtf8, hnm]) (.nt "bids" hd .nil))
                (by simp [bidsTokens]))
          · simp [bidsTree, decodeBids, decodeLeaf, hdec]

private theorem dummyIds_derives {xs : List (Option String × Bool)}
    (h : ∀ p ∈ xs, match p.1 with | some nm => isIdTok nm = true | none => p.2 = false) :
    (∀ t ∈ dummyIdsTokens xs, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "dummy_ids" (dummyIdsTokens xs) (dummyIdsTree xs) ∧
    decodeDummyIds (dummyIdsTree xs) = some xs := by
  induction xs with
  | nil =>
      refine ⟨by simp [dummyIdsTokens],
        Derives.node ⟨"dummy_ids_empty", "dummy_ids", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons p rest ih =>
      rcases p with ⟨onm, dum⟩
      have hp := h (onm, dum) List.mem_cons_self
      obtain ⟨hv, hd, hdec⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      cases onm with
      | none =>
          dsimp only at hp; subst hp
          refine ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ .blank) (hv t), ?_, ?_⟩
          · exact Derives.node ⟨"dummy_ids_more", "dummy_ids", [.nt "dummy_id", .nt "dummy_ids"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (derivesItems_cast
                (DerivesItems.nt "dummy_id"
                  (Derives.node ⟨"dummy_blank", "dummy_id", [.lit "_"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                    (.lit "_" .nil))
                  (.nt "dummy_ids" hd .nil))
                (by simp [dummyIdsTokens]))
          · simp [dummyIdsTree, decodeDummyIds, decodeDummyId, hdec]
      | some nm =>
          dsimp only at hp
          cases dum with
          | false =>
              refine ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ .ident hp) (hv t), ?_, ?_⟩
              · exact Derives.node ⟨"dummy_ids_more", "dummy_ids", [.nt "dummy_id", .nt "dummy_ids"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (derivesItems_cast
                    (DerivesItems.nt "dummy_id"
                      (Derives.node ⟨"dummy_plain", "dummy_id", [.tok "id_tok"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                        (.tok "id_tok" nm (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                          (by simp [mm0Stage1Grammar, inSortUtf8, hp]) .nil))
                      (.nt "dummy_ids" hd .nil))
                    (by simp [dummyIdsTokens]))
              · simp [dummyIdsTree, decodeDummyIds, decodeDummyId, decodeLeaf, hdec]
          | true =>
              refine ⟨?_, ?_, ?_⟩
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact validTok_delim_str (b := 0x2E) rfl (by decide)
                · exact (List.mem_cons.mp ht').elim (fun e => e ▸ .ident hp) (hv t)
              · exact Derives.node ⟨"dummy_ids_more", "dummy_ids", [.nt "dummy_id", .nt "dummy_ids"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (derivesItems_cast
                    (DerivesItems.nt "dummy_id"
                      (Derives.node ⟨"dummy_dot", "dummy_id", [.lit ".", .tok "id_tok"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                        (.lit "." (.tok "id_tok" nm (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                          (by simp [mm0Stage1Grammar, inSortUtf8, hp]) .nil)))
                      (.nt "dummy_ids" hd .nil))
                    (by simp [dummyIdsTokens]))
              · simp [dummyIdsTree, decodeDummyIds, decodeDummyId, decodeLeaf, hdec]

theorem typ_derives {s : String} {d : List String}
    (hs : isIdTok s = true) (hd : ∀ x ∈ d, isIdTok x = true) :
    (∀ t ∈ typTokens s d, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "typ" (typTokens s d) (typTree s d) ∧
    decodeTyp (typTree s d) = some (s, d) := by
  obtain ⟨hv, hder, hdec⟩ := ids_derives hd
  refine ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ .ident hs) (hv t), ?_, ?_⟩
  · exact Derives.node ⟨"typ_deps", "typ", [.tok "id_tok", .nt "ids"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
      (derivesItems_cast
        (DerivesItems.tok "id_tok" s (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
          (by simp [mm0Stage1Grammar, inSortUtf8, hs]) (.nt "ids" hder .nil))
        (by simp [typTokens]))
  · simp [typTree, decodeTyp, decodeLeaf, hdec]

private theorem arrow_derives {ar : List RawArrowItem} (h : ValidArrow ar) :
    (∀ t ∈ arrowTokens ar, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "arrow" (arrowTokens ar) (arrowTree ar) ∧
    decodeArrow (arrowTree ar) = some ar := by
  induction h with
  | last hs hd =>
      obtain ⟨hv, hder, hdec⟩ := typ_derives hs hd
      refine ⟨hv, Derives.node ⟨"arrow_last", "arrow", [.nt "typ"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
        (derivesItems_cast (DerivesItems.nt "typ" hder .nil) (by simp [arrowTokens])), ?_⟩
      simp [arrowTree, decodeArrow, hdec]
  | @more s d rest hs hd hr ih =>
      obtain ⟨hvT, hderT, hdecT⟩ := typ_derives hs hd
      obtain ⟨hvR, hderR, hdecR⟩ := ih
      have hne : rest ≠ [] := by cases hr <;> simp
      cases rest with
      | nil => exact absurd rfl hne
      | cons r0 rs =>
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            simp only [arrowTokens, List.mem_append, List.mem_cons] at ht
            rcases ht with h1 | rfl | h2
            · exact hvT t h1
            · exact validTok_delim_str (b := 0x3E) rfl (by decide)
            · exact hvR t h2
          · exact Derives.node ⟨"arrow_more", "arrow", [.nt "typ", .lit ">", .nt "arrow"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (derivesItems_cast
                (DerivesItems.nt "typ" hderT (.lit ">" (.nt "arrow" hderR .nil)))
                (by simp [arrowTokens]))
          · simp [arrowTree, decodeArrow, hdecT, hdecR]

private theorem farrow_derives {ar : List RawArrowItem} (h : ValidFArrow ar) :
    (∀ t ∈ farrowTokens ar, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "farrow" (farrowTokens ar) (farrowTree ar) ∧
    decodeFArrow (farrowTree ar) = some ar := by
  induction h with
  | last hm =>
      refine ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact .math hm,
        Derives.node ⟨"farrow_last", "farrow", [.tok "math_tok"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
          (.tok "math_tok" _ (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
            (by simp [mm0Stage1Grammar, inSortUtf8, hm]) .nil),
        by simp [farrowTree, decodeFArrow, decodeLeaf]⟩
  | @type s d rest hs hd hr ih =>
      obtain ⟨hvT, hderT, hdecT⟩ := typ_derives hs hd
      obtain ⟨hvR, hderR, hdecR⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [farrowTokens, List.mem_append, List.mem_cons] at ht
        rcases ht with h1 | rfl | h2
        · exact hvT t h1
        · exact validTok_delim_str (b := 0x3E) rfl (by decide)
        · exact hvR t h2
      · exact Derives.node ⟨"farrow_type", "farrow", [.nt "typ", .lit ">", .nt "farrow"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (derivesItems_cast
            (DerivesItems.nt "typ" hderT (.lit ">" (.nt "farrow" hderR .nil)))
            (by simp [farrowTokens]))
      · simp [farrowTree, decodeFArrow, hdecT, hdecR]
  | @hyp m rest hm hr ih =>
      obtain ⟨hvR, hderR, hdecR⟩ := ih
      have hne : rest ≠ [] := by cases hr <;> simp
      cases rest with
      | nil => exact absurd rfl hne
      | cons r0 rs =>
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            simp only [farrowTokens, List.mem_cons] at ht
            rcases ht with rfl | rfl | h2
            · exact .math hm
            · exact validTok_delim_str (b := 0x3E) rfl (by decide)
            · exact hvR t h2
          · exact Derives.node ⟨"farrow_hyp", "farrow", [.tok "math_tok", .lit ">", .nt "farrow"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (derivesItems_cast
                (DerivesItems.tok "math_tok" m (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                  (by simp [mm0Stage1Grammar, inSortUtf8, hm]) (.lit ">" (.nt "farrow" hderR .nil)))
                (by simp [farrowTokens]))
          · simp [farrowTree, decodeFArrow, decodeLeaf, hdecR]

private theorem tbinderGroup_derives {g : RawGroup} (h : ValidTBinderGroup g) :
    (∀ t ∈ tbinderGroupTokens g, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "tbinder" (tbinderGroupTokens g) (tbinderGroupTree g) ∧
    decodeTBinder (tbinderGroupTree g) = some g := by
  cases g with
  | hyps _ _ => exact False.elim h
  | vars bs =>
      cases bs with
      | nil => exact False.elim h
      | cons b rest =>
          obtain ⟨hs, hd, hall, hnames⟩ := h
          obtain ⟨hvT, hderT, hdecT⟩ := typ_derives hs hd
          cases hbd : b.bound with
          | true =>
              simp only [hbd, ↓reduceIte] at hnames
              have hidsOk : ∀ nm ∈ (b :: rest).filterMap RawBinder.name, isIdTok nm = true := by
                intro nm hnm
                obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hnm
                obtain ⟨nm', heq, htok⟩ := hnames x hx
                rw [heq] at hxn; cases Option.some.inj hxn; exact htok
              obtain ⟨hvI, hderI, hdecI⟩ := ids_derives hidsOk
              have hreconstruct : ((b :: rest).filterMap RawBinder.name).map
                  (fun x => ({ name := some x, sort := b.sort, bound := true, deps := b.deps, dummy := false } : RawBinder)) =
                  b :: rest := by
                have key : ∀ xs : List RawBinder,
                    (∀ x ∈ xs, x.sort = b.sort ∧ x.deps = b.deps ∧ x.bound = true ∧ x.dummy = false) →
                    (∀ x ∈ xs, ∃ nm, x.name = some nm ∧ isIdTok nm = true) →
                    (xs.filterMap RawBinder.name).map
                      (fun x => ({ name := some x, sort := b.sort, bound := true, deps := b.deps, dummy := false } : RawBinder)) = xs := by
                  intro xs h1 h2
                  induction xs with
                  | nil => rfl
                  | cons y yr ihy =>
                      obtain ⟨hys, hyd, hyb, hydm⟩ := h1 y List.mem_cons_self
                      obtain ⟨nm, hyn, _⟩ := h2 y List.mem_cons_self
                      simp only [List.filterMap_cons, hyn, List.map_cons, List.cons.injEq]
                      refine ⟨?_, ihy (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
                        (fun z hz => h2 z (List.mem_cons_of_mem _ hz))⟩
                      cases y; simp_all
                exact key (b :: rest) (by simpa [hbd] using hall) hnames
              refine ⟨?_, ?_, ?_⟩
              · intro t ht
                simp only [tbinderGroupTokens, hbd, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
                rcases ht with ((rfl | h1) | rfl | h2) | rfl
                · exact validTok_delim_str (b := 0x7B) rfl (by decide)
                · exact hvI t h1
                · exact validTok_delim_str (b := 0x3A) rfl (by decide)
                · exact hvT t h2
                · exact validTok_delim_str (b := 0x7D) rfl (by decide)
              · simp only [tbinderGroupTokens, tbinderGroupTree, hbd, ↓reduceIte]
                exact Derives.node ⟨"tbinder_bound", "tbinder", [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (by simpa only [List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "{" (.nt "ids" hderI (.lit ":" (.nt "typ" hderT (.lit "}" .nil)))))
              · simp only [tbinderGroupTree, hbd, ↓reduceIte, decodeTBinder, hdecT, hdecI, bind, Option.bind, pure]
                rw [hreconstruct]
          | false =>
              simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hnames
              have hbidsOk : ∀ x ∈ (b :: rest).map RawBinder.name, ∀ nm, x = some nm → isIdTok nm = true := by
                intro x hx nm hEq
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                exact hnames y hy nm hEq
              obtain ⟨hvB, hderB, hdecB⟩ := bids_derives hbidsOk
              have hreconstruct : ((b :: rest).map RawBinder.name).map
                  (fun x => ({ name := x, sort := b.sort, bound := false, deps := b.deps, dummy := false } : RawBinder)) =
                  b :: rest := by
                rw [List.map_map]
                have key : ∀ xs : List RawBinder,
                    (∀ x ∈ xs, x.sort = b.sort ∧ x.deps = b.deps ∧ x.bound = false ∧ x.dummy = false) →
                    xs.map (fun y => ({ name := y.name, sort := b.sort, bound := false, deps := b.deps, dummy := false } : RawBinder)) = xs := by
                  intro xs h1
                  induction xs with
                  | nil => rfl
                  | cons y yr ihy =>
                      obtain ⟨hys, hyd, hyb, hydm⟩ := h1 y List.mem_cons_self
                      simp only [List.map_cons, List.cons.injEq]
                      exact ⟨by cases y; simp_all, ihy fun z hz => h1 z (List.mem_cons_of_mem _ hz)⟩
                exact key (b :: rest) (by simpa [hbd] using hall)
              refine ⟨?_, ?_, ?_⟩
              · intro t ht
                simp only [tbinderGroupTokens, hbd, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
                rcases ht with ((rfl | h1) | rfl | h2) | rfl
                · exact validTok_delim_str (b := 0x28) rfl (by decide)
                · exact hvB t h1
                · exact validTok_delim_str (b := 0x3A) rfl (by decide)
                · exact hvT t h2
                · exact validTok_delim_str (b := 0x29) rfl (by decide)
              · simp only [tbinderGroupTokens, tbinderGroupTree, hbd, Bool.false_eq_true, ↓reduceIte]
                exact Derives.node ⟨"tbinder_regular", "tbinder", [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (by simpa only [List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "(" (.nt "bids" hderB (.lit ":" (.nt "typ" hderT (.lit ")" .nil)))))
              · simp only [tbinderGroupTree, hbd, Bool.false_eq_true, ↓reduceIte, decodeTBinder, hdecT, hdecB, bind, Option.bind, pure]
                rw [hreconstruct]

private theorem tbinders_derives {gs : List RawGroup} (h : ∀ g ∈ gs, ValidTBinderGroup g) :
    (∀ t ∈ tbindersTokens gs, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "tbinders" (tbindersTokens gs) (tbindersTree gs) ∧
    decodeTBinders (tbindersTree gs) = some gs := by
  induction gs with
  | nil =>
      refine ⟨by simp [tbindersTokens],
        Derives.node ⟨"tbinders_empty", "tbinders", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons g rest ih =>
      obtain ⟨hv1, hd1, hdec1⟩ := tbinderGroup_derives (h g List.mem_cons_self)
      obtain ⟨hv2, hd2, hdec2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨fun t ht => (List.mem_append.mp ht).elim (hv1 t) (hv2 t), ?_, ?_⟩
      · exact Derives.node ⟨"tbinders_more", "tbinders", [.nt "tbinder", .nt "tbinders"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [tbindersTokens, List.append_nil] using
            DerivesItems.nt "tbinder" hd1 (.nt "tbinders" hd2 .nil))
      · simp [tbindersTree, decodeTBinders, hdec1, hdec2]

private theorem dbinderGroup_derives {g : RawGroup} (h : ValidDBinderGroup g) :
    (∀ t ∈ dbinderGroupTokens g, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "dbinder" (dbinderGroupTokens g) (dbinderGroupTree g) ∧
    decodeDBinder (dbinderGroupTree g) = some g := by
  cases g with
  | hyps _ _ => exact False.elim h
  | vars bs =>
      cases bs with
      | nil => exact False.elim h
      | cons b rest =>
          obtain ⟨hs, hd, hall, hnames⟩ := h
          obtain ⟨hvT, hderT, hdecT⟩ := typ_derives hs hd
          have hdxsOk : ∀ p ∈ (b :: rest).map (fun x => (x.name, x.dummy)),
              match p.1 with | some nm => isIdTok nm = true | none => p.2 = false := by
            intro p hp
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
            exact hnames x hx
          obtain ⟨hvD, hderD, hdecD⟩ := dummyIds_derives hdxsOk
          have hrec : ∀ bnd : Bool, b.bound = bnd →
              ((b :: rest).map fun x => (x.name, x.dummy)).map
                (fun (n, dum) => ({ name := n, sort := b.sort, bound := bnd, deps := b.deps, dummy := dum } : RawBinder)) =
              b :: rest := by
            intro bnd hbnd
            rw [List.map_map]
            have key : ∀ xs : List RawBinder,
                (∀ x ∈ xs, x.sort = b.sort ∧ x.deps = b.deps ∧ x.bound = bnd) →
                xs.map (fun y => ({ name := y.name, sort := b.sort, bound := bnd, deps := b.deps, dummy := y.dummy } : RawBinder)) = xs := by
              intro xs h1
              induction xs with
              | nil => rfl
              | cons y yr ihy =>
                  obtain ⟨hys, hyd, hyb⟩ := h1 y List.mem_cons_self
                  simp only [List.map_cons, List.cons.injEq]
                  exact ⟨by cases y; simp_all, ihy fun z hz => h1 z (List.mem_cons_of_mem _ hz)⟩
            exact key (b :: rest) (by simpa [hbnd] using hall)
          cases hbd : b.bound with
          | true =>
              refine ⟨?_, ?_, ?_⟩
              · intro t ht
                simp only [dbinderGroupTokens, hbd, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
                rcases ht with ((rfl | h1) | rfl | h2) | rfl
                · exact validTok_delim_str (b := 0x7B) rfl (by decide)
                · exact hvD t h1
                · exact validTok_delim_str (b := 0x3A) rfl (by decide)
                · exact hvT t h2
                · exact validTok_delim_str (b := 0x7D) rfl (by decide)
              · simp only [dbinderGroupTokens, dbinderGroupTree, hbd, ↓reduceIte]
                exact Derives.node ⟨"dbinder_bound", "dbinder", [.lit "{", .nt "dummy_ids", .lit ":", .nt "typ", .lit "}"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (by simpa only [List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "{" (.nt "dummy_ids" hderD (.lit ":" (.nt "typ" hderT (.lit "}" .nil)))))
              · simp only [dbinderGroupTree, hbd, ↓reduceIte, decodeDBinder, hdecT, hdecD, bind, Option.bind, pure]
                rw [hrec true hbd]
          | false =>
              refine ⟨?_, ?_, ?_⟩
              · intro t ht
                simp only [dbinderGroupTokens, hbd, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
                rcases ht with ((rfl | h1) | rfl | h2) | rfl
                · exact validTok_delim_str (b := 0x28) rfl (by decide)
                · exact hvD t h1
                · exact validTok_delim_str (b := 0x3A) rfl (by decide)
                · exact hvT t h2
                · exact validTok_delim_str (b := 0x29) rfl (by decide)
              · simp only [dbinderGroupTokens, dbinderGroupTree, hbd, Bool.false_eq_true, ↓reduceIte]
                exact Derives.node ⟨"dbinder_regular", "dbinder", [.lit "(", .nt "dummy_ids", .lit ":", .nt "typ", .lit ")"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (by simpa only [List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "(" (.nt "dummy_ids" hderD (.lit ":" (.nt "typ" hderT (.lit ")" .nil)))))
              · simp only [dbinderGroupTree, hbd, Bool.false_eq_true, ↓reduceIte, decodeDBinder, hdecT, hdecD, bind, Option.bind, pure]
                rw [hrec false hbd]

private theorem dbinders_derives {gs : List RawGroup} (h : ∀ g ∈ gs, ValidDBinderGroup g) :
    (∀ t ∈ dbindersTokens gs, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "dbinders" (dbindersTokens gs) (dbindersTree gs) ∧
    decodeDBinders (dbindersTree gs) = some gs := by
  induction gs with
  | nil =>
      refine ⟨by simp [dbindersTokens],
        Derives.node ⟨"dbinders_empty", "dbinders", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons g rest ih =>
      obtain ⟨hv1, hd1, hdec1⟩ := dbinderGroup_derives (h g List.mem_cons_self)
      obtain ⟨hv2, hd2, hdec2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨fun t ht => (List.mem_append.mp ht).elim (hv1 t) (hv2 t), ?_, ?_⟩
      · exact Derives.node ⟨"dbinders_more", "dbinders", [.nt "dbinder", .nt "dbinders"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [dbindersTokens, List.append_nil] using
            DerivesItems.nt "dbinder" hd1 (.nt "dbinders" hd2 .nil))
      · simp [dbindersTree, decodeDBinders, hdec1, hdec2]

private theorem bidsTokens_replicate_none (cnt : Nat) :
    bidsTokens (List.replicate cnt none) = List.replicate cnt "_" := by
  induction cnt with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bidsTokens, ih]

private theorem fbinderGroup_derives {g : RawGroup} (h : ValidFBinderGroup g) :
    (∀ t ∈ fbinderGroupTokens g, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "fbinder" (fbinderGroupTokens g) (fbinderGroupTree g) ∧
    decodeFBinder (fbinderGroupTree g) = some g := by
  cases g with
  | hyps cnt m =>
      have hm : isMathTokUtf8 m = true := h
      obtain ⟨_, hderB, hdecB⟩ := bids_derives (xs := List.replicate cnt none) (by
        intro x hx nm heq; rw [List.mem_replicate.mp hx |>.2] at heq; cases heq)
      rw [bidsTokens_replicate_none] at hderB
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [fbinderGroupTokens, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at ht
        rcases ht with (rfl | ⟨_, rfl⟩) | rfl | rfl | rfl
        · exact validTok_delim_str (b := 0x28) rfl (by decide)
        · exact .blank
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact .math hm
        · exact validTok_delim_str (b := 0x29) rfl (by decide)
      · exact Derives.node ⟨"fbinder_hyp", "fbinder", [.lit "(", .nt "bids", .lit ":", .tok "math_tok", .lit ")"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [fbinderGroupTokens, List.cons_append, List.append_assoc, List.nil_append] using
            DerivesItems.lit "(" (.nt "bids" hderB (.lit ":" (.tok "math_tok" m
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hm]) (.lit ")" .nil)))))
      · simp [fbinderGroupTree, decodeFBinder, hdecB, decodeLeaf]
  | vars bs =>
      have htb := tbinderGroup_derives (g := .vars bs) h
      cases bs with
      | nil => exact False.elim h
      | cons b rest =>
          obtain ⟨hs, hd, hall, hnames⟩ := h
          obtain ⟨hvT, hderT, hdecT⟩ := typ_derives hs hd
          cases hbd : b.bound with
          | true =>
              simp only [hbd, ↓reduceIte] at hnames
              have hidsOk : ∀ nm ∈ (b :: rest).filterMap RawBinder.name, isIdTok nm = true := by
                intro nm hnm
                obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hnm
                obtain ⟨nm', heq, htok⟩ := hnames x hx
                rw [heq] at hxn; cases Option.some.inj hxn; exact htok
              obtain ⟨_, hderI, hdecI⟩ := ids_derives hidsOk
              refine ⟨htb.1, ?_, ?_⟩
              · simp only [fbinderGroupTokens, fbinderGroupTree, hbd, ↓reduceIte]
                exact Derives.node ⟨"fbinder_bound", "fbinder", [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (by simpa only [List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "{" (.nt "ids" hderI (.lit ":" (.nt "typ" hderT (.lit "}" .nil)))))
              · have htbDec := htb.2.2
                simp only [tbinderGroupTree, hbd, ↓reduceIte, decodeTBinder, hdecT, hdecI, bind, Option.bind, pure] at htbDec
                simpa only [fbinderGroupTree, hbd, ↓reduceIte, decodeFBinder, hdecT, hdecI, bind, Option.bind, pure] using htbDec
          | false =>
              simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hnames
              have hbidsOk : ∀ x ∈ (b :: rest).map RawBinder.name, ∀ nm, x = some nm → isIdTok nm = true := by
                intro x hx nm hEq
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                exact hnames y hy nm hEq
              obtain ⟨_, hderB, hdecB⟩ := bids_derives hbidsOk
              refine ⟨htb.1, ?_, ?_⟩
              · simp only [fbinderGroupTokens, fbinderGroupTree, hbd, Bool.false_eq_true, ↓reduceIte]
                exact Derives.node ⟨"fbinder_regular", "fbinder", [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"]⟩
                  (by rw [stage1_prod_eq]; rfl) _ _
                  (by simpa only [List.cons_append, List.append_assoc, List.nil_append] using
                    DerivesItems.lit "(" (.nt "bids" hderB (.lit ":" (.nt "typ" hderT (.lit ")" .nil)))))
              · have htbDec := htb.2.2
                simp only [tbinderGroupTree, hbd, Bool.false_eq_true, ↓reduceIte, decodeTBinder, hdecT, hdecB, bind, Option.bind, pure] at htbDec
                simpa only [fbinderGroupTree, hbd, Bool.false_eq_true, ↓reduceIte, decodeFBinder, hdecT, hdecB, bind, Option.bind, pure] using htbDec

private theorem fbinders_derives {gs : List RawGroup} (h : ∀ g ∈ gs, ValidFBinderGroup g) :
    (∀ t ∈ fbindersTokens gs, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "fbinders" (fbindersTokens gs) (fbindersTree gs) ∧
    decodeFBinders (fbindersTree gs) = some gs := by
  induction gs with
  | nil =>
      refine ⟨by simp [fbindersTokens],
        Derives.node ⟨"fbinders_empty", "fbinders", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons g rest ih =>
      obtain ⟨hv1, hd1, hdec1⟩ := fbinderGroup_derives (h g List.mem_cons_self)
      obtain ⟨hv2, hd2, hdec2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨fun t ht => (List.mem_append.mp ht).elim (hv1 t) (hv2 t), ?_, ?_⟩
      · exact Derives.node ⟨"fbinders_more", "fbinders", [.nt "fbinder", .nt "fbinders"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [fbindersTokens, List.append_nil] using
            DerivesItems.nt "fbinder" hd1 (.nt "fbinders" hd2 .nil))
      · simp [fbindersTree, decodeFBinders, hdec1, hdec2]

private theorem nlits_derives {lits : List RawNLit} (h : ∀ l ∈ lits, ValidNLit l) :
    (∀ t ∈ nlitsTokens lits, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "nlits" (nlitsTokens lits) (nlitsTree lits) ∧
    decodeNLits (nlitsTree lits) = some lits := by
  induction lits with
  | nil =>
      refine ⟨by simp [nlitsTokens],
        Derives.node ⟨"nlits_empty", "nlits", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons l rest ih =>
      obtain ⟨hvR, hdR, hdecR⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases l with
      | var x =>
          have hx : isIdTok x = true := h (.var x) List.mem_cons_self
          refine ⟨fun t ht => (List.mem_cons.mp ht).elim (fun e => e ▸ .ident hx) (hvR t), ?_, ?_⟩
          · exact Derives.node ⟨"nlits_more", "nlits", [.nt "nlit", .nt "nlits"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (derivesItems_cast
                (DerivesItems.nt "nlit"
                  (Derives.node ⟨"nlit_var", "nlit", [.tok "id_tok"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                    (.tok "id_tok" x (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                      (by simp [mm0Stage1Grammar, inSortUtf8, hx]) .nil))
                  (.nt "nlits" hdR .nil))
                (by simp [nlitsTokens]))
          · simp [nlitsTree, decodeNLits, decodeNLit, decodeLeaf, hdecR]
      | const m p =>
          have hm : isMathTokUtf8 m = true := h (.const m p) List.mem_cons_self
          obtain ⟨hdP, hdecP⟩ := prec_derives p
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            simp only [nlitsTokens, List.mem_cons] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl | hr
            · exact validTok_delim_str (b := 0x28) rfl (by decide)
            · exact .math hm
            · exact validTok_delim_str (b := 0x3A) rfl (by decide)
            · exact validTok_prec p
            · exact validTok_delim_str (b := 0x29) rfl (by decide)
            · exact hvR t hr
          · exact Derives.node ⟨"nlits_more", "nlits", [.nt "nlit", .nt "nlits"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (derivesItems_cast
                (DerivesItems.nt "nlit"
                  (Derives.node ⟨"nlit_const", "nlit", [.nt "prec_const"]⟩ (by rw [stage1_prod_eq]; rfl) _ _
                    (DerivesItems.nt "prec_const"
                      (Derives.node ⟨"prec_const_one", "prec_const", [.lit "(", .tok "math_tok", .lit ":", .nt "prec", .lit ")"]⟩
                        (by rw [stage1_prod_eq]; rfl) _ _
                        (DerivesItems.lit "(" (.tok "math_tok" m
                          (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                          (by simp [mm0Stage1Grammar, inSortUtf8, hm])
                          (.lit ":" (.nt "prec" hdP (.lit ")" .nil)))))) .nil))
                  (.nt "nlits" hdR .nil))
                (by simp [nlitsTokens]))
          · simp [nlitsTree, decodeNLits, decodeNLit, decodePrecConst, decodeLeaf, hdecP, hdecR]

theorem rawStmt_derives {s : RawStmt} (hs : ValidRawStmt s) :
    (∀ t ∈ rawStmtTokens s, ValidStage1Token t) ∧
    Derives mm0Stage1Grammar "statement" (rawStmtTokens s) (rawStmtTree s) ∧
    decodeStmt (rawStmtTree s) = some s := by
  cases s with
  | input_ _ => exact False.elim hs
  | output_ _ => exact False.elim hs
  | sort name p s pr f =>
      have hnm : isIdTok name = true := hs
      have hpDer : Derives mm0Stage1Grammar "mod_pure" (if p then ["pure"] else [])
          (.node (if p then "pure_yes" else "pure_no") []) := by
        cases p with
        | true => exact Derives.node ⟨"pure_yes", "mod_pure", [.lit "pure"]⟩ (by rw [stage1_prod_eq]; rfl) _ _ (.lit "pure" .nil)
        | false => exact Derives.node ⟨"pure_no", "mod_pure", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil
      have hsDer : Derives mm0Stage1Grammar "mod_strict" (if s then ["strict"] else [])
          (.node (if s then "strict_yes" else "strict_no") []) := by
        cases s with
        | true => exact Derives.node ⟨"strict_yes", "mod_strict", [.lit "strict"]⟩ (by rw [stage1_prod_eq]; rfl) _ _ (.lit "strict" .nil)
        | false => exact Derives.node ⟨"strict_no", "mod_strict", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil
      have hprDer : Derives mm0Stage1Grammar "mod_provable" (if pr then ["provable"] else [])
          (.node (if pr then "provable_yes" else "provable_no") []) := by
        cases pr with
        | true => exact Derives.node ⟨"provable_yes", "mod_provable", [.lit "provable"]⟩ (by rw [stage1_prod_eq]; rfl) _ _ (.lit "provable" .nil)
        | false => exact Derives.node ⟨"provable_no", "mod_provable", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil
      have hfDer : Derives mm0Stage1Grammar "mod_free" (if f then ["free"] else [])
          (.node (if f then "free_yes" else "free_no") []) := by
        cases f with
        | true => exact Derives.node ⟨"free_yes", "mod_free", [.lit "free"]⟩ (by rw [stage1_prod_eq]; rfl) _ _ (.lit "free" .nil)
        | false => exact Derives.node ⟨"free_no", "mod_free", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with (((h1 | h2) | h3) | h4) | (rfl | rfl | rfl)
        · cases p <;> simp at h1; subst h1; exact .ident (by decide)
        · cases s <;> simp at h2; subst h2; exact .ident (by decide)
        · cases pr <;> simp at h3; subst h3; exact .ident (by decide)
        · cases f <;> simp at h4; subst h4; exact .ident (by decide)
        · exact .ident (by decide)
        · exact .ident hnm
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_sort", "statement",
          [.nt "mod_pure", .nt "mod_strict", .nt "mod_provable", .nt "mod_free", .lit "sort", .tok "id_tok", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (derivesItems_cast
            (DerivesItems.nt "mod_pure" hpDer (.nt "mod_strict" hsDer (.nt "mod_provable" hprDer
              (.nt "mod_free" hfDer (.lit "sort" (.tok "id_tok" name
                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                (by simp [mm0Stage1Grammar, inSortUtf8, hnm]) (.lit ";" .nil)))))))
            (by simp [rawStmtTokens]))
      · cases p <;> cases s <;> cases pr <;> cases f <;> simp [rawStmtTree, decodeStmt, decodeFlag, decodeLeaf]
  | term name gs ar =>
      obtain ⟨hnm, hgs, har⟩ := hs
      obtain ⟨hvG, hdG, hdecG⟩ := tbinders_derives hgs
      obtain ⟨hvA, hdA, hdecA⟩ := arrow_derives har
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
        · exact .ident (by decide)
        · exact .ident hnm
        · exact hvG t hg
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact hvA t ha
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_term", "statement",
          [.lit "term", .tok "id_tok", .nt "tbinders", .lit ":", .nt "arrow", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [rawStmtTokens, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
            DerivesItems.lit "term" (.tok "id_tok" name
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hnm])
              (.nt "tbinders" hdG (.lit ":" (.nt "arrow" hdA (.lit ";" .nil))))))
      · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecG, hdecA]
  | def_ name gs ar val =>
      cases val with
      | none =>
          obtain ⟨hnm, hgs, har⟩ := hs
          obtain ⟨hvG, hdG, hdecG⟩ := dbinders_derives hgs
          obtain ⟨hvA, hdA, hdecA⟩ := arrow_derives har
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
            · exact .ident (by decide)
            · exact .ident hnm
            · exact hvG t hg
            · exact validTok_delim_str (b := 0x3A) rfl (by decide)
            · exact hvA t ha
            · exact validTok_delim_str (b := 0x3B) rfl (by decide)
          · exact Derives.node ⟨"statement_def_abstract", "statement",
              [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (by simpa only [rawStmtTokens, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
                DerivesItems.lit "def" (.tok "id_tok" name
                  (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                  (by simp [mm0Stage1Grammar, inSortUtf8, hnm])
                  (.nt "dbinders" hdG (.lit ":" (.nt "arrow" hdA (.lit ";" .nil))))))
          · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecG, hdecA]
      | some m =>
          obtain ⟨hnm, hgs, har, hm⟩ := hs
          obtain ⟨hvG, hdG, hdecG⟩ := dbinders_derives hgs
          obtain ⟨hvA, hdA, hdecA⟩ := arrow_derives har
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl | rfl | rfl
            · exact .ident (by decide)
            · exact .ident hnm
            · exact hvG t hg
            · exact validTok_delim_str (b := 0x3A) rfl (by decide)
            · exact hvA t ha
            · exact validTok_delim_str (b := 0x3D) rfl (by decide)
            · exact .math hm
            · exact validTok_delim_str (b := 0x3B) rfl (by decide)
          · exact Derives.node ⟨"statement_def_value", "statement",
              [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (by simpa only [rawStmtTokens, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
                DerivesItems.lit "def" (.tok "id_tok" name
                  (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                  (by simp [mm0Stage1Grammar, inSortUtf8, hnm])
                  (.nt "dbinders" hdG (.lit ":" (.nt "arrow" hdA
                    (.lit "=" (.tok "math_tok" m
                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                      (by simp [mm0Stage1Grammar, inSortUtf8, hm]) (.lit ";" .nil))))))))
          · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecG, hdecA]
  | axiom_ name gs ar =>
      obtain ⟨hnm, hgs, har⟩ := hs
      obtain ⟨hvG, hdG, hdecG⟩ := fbinders_derives hgs
      obtain ⟨hvA, hdA, hdecA⟩ := farrow_derives har
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
        · exact .ident (by decide)
        · exact .ident hnm
        · exact hvG t hg
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact hvA t ha
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_axiom", "statement",
          [.lit "axiom", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [rawStmtTokens, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
            DerivesItems.lit "axiom" (.tok "id_tok" name
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hnm])
              (.nt "fbinders" hdG (.lit ":" (.nt "farrow" hdA (.lit ";" .nil))))))
      · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecG, hdecA]
  | theorem_ name gs ar =>
      obtain ⟨hnm, hgs, har⟩ := hs
      obtain ⟨hvG, hdG, hdecG⟩ := fbinders_derives hgs
      obtain ⟨hvA, hdA, hdecA⟩ := farrow_derives har
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ((((rfl | rfl) | hg) | rfl) | ha) | rfl
        · exact .ident (by decide)
        · exact .ident hnm
        · exact hvG t hg
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact hvA t ha
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_theorem", "statement",
          [.lit "theorem", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [rawStmtTokens, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
            DerivesItems.lit "theorem" (.tok "id_tok" name
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hnm])
              (.nt "fbinders" hdG (.lit ":" (.nt "farrow" hdA (.lit ";" .nil))))))
      · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecG, hdecA]
  | delimiter l r =>
      obtain ⟨hl, hr⟩ := hs
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact .ident (by decide)
        · exact .math hl
        · exact .math hr
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_delimiter_lr", "statement",
          [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (.lit "delimiter" (.tok "math_tok" l
            (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
            (by simp [mm0Stage1Grammar, inSortUtf8, hl])
            (.tok "math_tok" r
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hr]) (.lit ";" .nil))))
      · simp [rawStmtTree, decodeStmt, decodeLeaf]
  | prefix_ f m p =>
      obtain ⟨hf, hm⟩ := hs
      obtain ⟨hdP, hdecP⟩ := prec_derives p
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .ident (by decide)
        · exact .ident hf
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact .math hm
        · exact .ident (by decide)
        · exact validTok_prec p
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_prefix", "statement",
          [.lit "prefix", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (.lit "prefix" (.tok "id_tok" f
            (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
            (by simp [mm0Stage1Grammar, inSortUtf8, hf])
            (.lit ":" (.tok "math_tok" m
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hm])
              (.lit "prec" (.nt "prec" hdP (.lit ";" .nil)))))))
      · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecP]
  | infix_ right f m p =>
      obtain ⟨hf, hm⟩ := hs
      obtain ⟨hdP, hdecP⟩ := prec_derives p
      cases right with
      | false =>
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            simp only [rawStmtTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact .ident (by decide)
            · exact .ident hf
            · exact validTok_delim_str (b := 0x3A) rfl (by decide)
            · exact .math hm
            · exact .ident (by decide)
            · exact validTok_prec p
            · exact validTok_delim_str (b := 0x3B) rfl (by decide)
          · exact Derives.node ⟨"statement_infixl", "statement",
              [.lit "infixl", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (.lit "infixl" (.tok "id_tok" f
                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                (by simp [mm0Stage1Grammar, inSortUtf8, hf])
                (.lit ":" (.tok "math_tok" m
                  (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                  (by simp [mm0Stage1Grammar, inSortUtf8, hm])
                  (.lit "prec" (.nt "prec" hdP (.lit ";" .nil)))))))
          · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecP]
      | true =>
          refine ⟨?_, ?_, ?_⟩
          · intro t ht
            simp only [rawStmtTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact .ident (by decide)
            · exact .ident hf
            · exact validTok_delim_str (b := 0x3A) rfl (by decide)
            · exact .math hm
            · exact .ident (by decide)
            · exact validTok_prec p
            · exact validTok_delim_str (b := 0x3B) rfl (by decide)
          · exact Derives.node ⟨"statement_infixr", "statement",
              [.lit "infixr", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"]⟩
              (by rw [stage1_prod_eq]; rfl) _ _
              (.lit "infixr" (.tok "id_tok" f
                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                (by simp [mm0Stage1Grammar, inSortUtf8, hf])
                (.lit ":" (.tok "math_tok" m
                  (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                  (by simp [mm0Stage1Grammar, inSortUtf8, hm])
                  (.lit "prec" (.nt "prec" hdP (.lit ";" .nil)))))))
          · simp [rawStmtTree, decodeStmt, decodeLeaf, hdecP]
  | coercion f a b =>
      obtain ⟨hf, ha, hb⟩ := hs
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact .ident (by decide)
        · exact .ident hf
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact .ident ha
        · exact validTok_delim_str (b := 0x3E) rfl (by decide)
        · exact .ident hb
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_coercion", "statement",
          [.lit "coercion", .tok "id_tok", .lit ":", .tok "id_tok", .lit ">", .tok "id_tok", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (.lit "coercion" (.tok "id_tok" f
            (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
            (by simp [mm0Stage1Grammar, inSortUtf8, hf])
            (.lit ":" (.tok "id_tok" a
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, ha])
              (.lit ">" (.tok "id_tok" b
                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                (by simp [mm0Stage1Grammar, inSortUtf8, hb]) (.lit ";" .nil)))))))
      · simp [rawStmtTree, decodeStmt, decodeLeaf]
  | «notation» f gs rs rd hm hp lits =>
      obtain ⟨hf, hgs, hrs, hrd, hhm, hlits⟩ := hs
      obtain ⟨hvG, hdG, hdecG⟩ := tbinders_derives hgs
      obtain ⟨hvT, hdT, hdecT⟩ := typ_derives hrs hrd
      obtain ⟨hdP, hdecP⟩ := prec_derives hp
      obtain ⟨hvL, hdL, hdecL⟩ := nlits_derives hlits
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [rawStmtTokens, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with ((((((rfl | rfl) | hg) | rfl) | hty) | (rfl | rfl | rfl | rfl | rfl | rfl)) | hl) | rfl
        · exact .ident (by decide)
        · exact .ident hf
        · exact hvG t hg
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact hvT t hty
        · exact validTok_delim_str (b := 0x3D) rfl (by decide)
        · exact validTok_delim_str (b := 0x28) rfl (by decide)
        · exact .math hhm
        · exact validTok_delim_str (b := 0x3A) rfl (by decide)
        · exact validTok_prec hp
        · exact validTok_delim_str (b := 0x29) rfl (by decide)
        · exact hvL t hl
        · exact validTok_delim_str (b := 0x3B) rfl (by decide)
      · exact Derives.node ⟨"statement_notation", "statement",
          [.lit "notation", .tok "id_tok", .nt "tbinders", .lit ":", .nt "typ",
           .lit "=", .nt "prec_const", .nt "nlits", .lit ";"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (derivesItems_cast
            (DerivesItems.lit "notation" (.tok "id_tok" f
              (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
              (by simp [mm0Stage1Grammar, inSortUtf8, hf])
              (.nt "tbinders" hdG (.lit ":" (.nt "typ" hdT (.lit "="
                (.nt "prec_const"
                  (Derives.node ⟨"prec_const_one", "prec_const", [.lit "(", .tok "math_tok", .lit ":", .nt "prec", .lit ")"]⟩
                    (by rw [stage1_prod_eq]; rfl) _ _
                    (DerivesItems.lit "(" (.tok "math_tok" hm
                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                      (by simp [mm0Stage1Grammar, inSortUtf8, hhm])
                      (.lit ":" (.nt "prec" hdP (.lit ")" .nil))))))
                  (.nt "nlits" hdL (.lit ";" .nil)))))))))
            (by simp [rawStmtTokens]))
      · simp [rawStmtTree, decodeStmt, decodeLeaf, decodePrecConst, hdecG, hdecT, hdecP, hdecL]

/-- **Stage 0/1 Exact Print-Parse Invertibility Theorem (`printRawStmts_stage1Reads`):**
Every well-formed sequence of Stage 1 `.mm0` statements (covering all 11 non-I/O statement forms)
prints to valid bytes that parse back via `Stage1Reads` to the exact original statements, uniquely. -/
theorem printRawStmts_stage1Reads (stmts : List RawStmt) (hv : ∀ s ∈ stmts, ValidRawStmt s) :
    Stage1Reads (rawStringToBytes (printRawStmts stmts)) stmts ∧
    (∀ stmts', Stage1Reads (rawStringToBytes (printRawStmts stmts)) stmts' → stmts' = stmts) := by
  suffices key : Stage1ValidLex (rawStringToBytes (printRawStmts stmts)) (stmts.flatMap rawStmtTokens) ∧
      Derives mm0Stage1Grammar "mm0_file" (stmts.flatMap rawStmtTokens) (rawStmtsTree stmts) ∧
      decodeFileTree (rawStmtsTree stmts) = some stmts by
    have hread : Stage1Reads (rawStringToBytes (printRawStmts stmts)) stmts :=
      ⟨stmts.flatMap rawStmtTokens, rawStmtsTree stmts, key.1, key.2.1, key.2.2⟩
    exact ⟨hread, fun _ h' => stage1Reads_unique h' hread⟩
  induction stmts with
  | nil =>
      refine ⟨⟨.nil, by simp [printRawStmts, joinSep, rawStringToBytes], .nil⟩,
        Derives.node ⟨"file_empty", "mm0_file", []⟩ (by rw [stage1_prod_eq]; rfl) _ _ .nil, rfl⟩
  | cons s rest ih =>
      obtain ⟨hvt, hderS, hdecS⟩ := rawStmt_derives (hv s List.mem_cons_self)
      obtain ⟨hlexR, hderR, hdecR⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      have hderF : Derives mm0Stage1Grammar "mm0_file"
          (rawStmtTokens s ++ rest.flatMap rawStmtTokens) (rawStmtsTree (s :: rest)) :=
        Derives.node ⟨"file_more", "mm0_file", [.nt "statement", .nt "mm0_file"]⟩
          (by rw [stage1_prod_eq]; rfl) _ _
          (by simpa only [List.append_nil] using
            DerivesItems.nt "statement" hderS (.nt "mm0_file" hderR .nil))
      have hdecF : decodeFileTree (rawStmtsTree (s :: rest)) = some (s :: rest) := by
        simp [rawStmtsTree, decodeFileTree, hdecS, hdecR]
      refine ⟨?_, hderF, hdecF⟩
      cases rest with
      | nil =>
          have hp : printRawStmts [s] = printRawStmt s := rfl
          rw [hp]
          have h1 := stage1ValidLex_joinTokens hvt (rest := []) (rtoks := []) (by simp) ⟨.nil, by simp, .nil⟩
          simpa only [printRawStmt, List.append_nil, List.flatMap_cons, List.flatMap_nil] using h1
      | cons s2 sr =>
          have hp : printRawStmts (s :: s2 :: sr) = printRawStmt s ++ "\n" ++ printRawStmts (s2 :: sr) := rfl
          rw [hp, rawStringToBytes_append, rawStringToBytes_append, List.append_assoc]
          have hnl : rawStringToBytes "\n" = [0x0A] := rfl
          rw [hnl, List.singleton_append]
          have hrestNl := stage1ValidLex_blank_cons (b := 0x0A) (by decide) hlexR
          exact stage1ValidLex_joinTokens hvt (fun c _ hc => by cases hc; decide) hrestNl

end Mettapedia.Languages.MM0.SpecPrinterRoundTrip

end
