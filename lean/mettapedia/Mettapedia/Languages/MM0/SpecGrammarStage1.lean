module

public import Mettapedia.GSLT.Readers.MM0.SpecCorrespondence
public import Mettapedia.Languages.MM0.RuleModuleSpecSoundness

/-!
# Stage 0/1 Declarative `.mm0` Grammar, Lexer Determinism, and Unambiguity (Phase D.1)

This module gives the declarative byte-level lexical relation and outer `.mm0` grammar
semantics from `mm0.md`, reusing `MM0Syntax.module` (`SpecCorrespondence.rows`, all 66
productions) and Stage 0 byte/UTF-8 validation (`RuleModuleSpecSoundness.ValidUtf8`) without
modifying any existing reader or soundness file:

1. **Stage 0/1 maximal-munch lexer (`LexesTo`, `stage1Lex?`)**:
   - Declarative inductive relation `LexesTo : List UInt8 → List String → Prop` covering
     `mm0.md` blanks (`0x20`, `0x0A`), `--` line comments (terminated by `\n` or EOF), the
     10 single-byte delimiters (`* . : ; ( ) > { } =`), identifiers (`[A-Za-z_][A-Za-z0-9_]*`,
     with standalone `_` lexed as `"_"`), numbers (`0 | [1-9][0-9]*` with no leading zero or
     trailing identifier character), and `$...$` math strings (preserving raw RFC 3629 UTF-8
     bytes via the byte-injective encoding `bytesToRawString`).
   - Proved functional (`lexesTo_unique`) and matched both ways by the executable lexer
     `stage1Lex?` (`stage1Lex?_sound`, `stage1Lex?_complete`, `stage1Lex?_iff`).
   - `ValidUtf8` slice preservation between ASCII sync bytes (`validUtf8_split_ascii`).

2. **Stage 1 outer grammar (`mm0Stage1Grammar`) over `SpecCorrespondence.rows`**:
   - Proves `specCorrespondence_rows_eq : SpecCorrespondence.rows = expectedRows` inside the
     Lean kernel (`by decide +kernel`), connecting directly to `MM0Syntax.module`'s 66
     productions.
   - Extends `math_tok` from printable ASCII to valid RFC 3629 UTF-8 math strings while
     agreeing identically with `SpecCorrespondence.inSort` on `id_tok`, `num_tok`, and all
     printable-ASCII math strings (`specCorrespondence_derives_to_stage1`).

3. **Stage 1 unambiguity (`stage1_derives_prefix_unique`, `stage1_file_derives_unique`)**:
   - Proves strong `(FIRST, FOLLOW)` prefix-uniqueness across all 25 phrase sorts and all 66
     productions of `MM0Syntax.module`.
   - Specializes to whole-file tree uniqueness (`stage1_file_derives_unique`,
     `specCorrespondence_file_derives_unique`) and byte-to-tree uniqueness
     (`stage1_bytes_tree_unique`): any `.mm0` byte stream has at most one Stage 1 derivation
     tree.

4. **Total Stage 1 AST decoding (`RawStmt`, `decodeFileTree`, `Stage1Reads`)**:
   - Structurally recursive (non-`partial`) decoding of checked Stage 1 trees into typed
     statements, with byte-to-statement uniqueness (`stage1Reads_unique`).

5. **Positive and negative controls** (`by decide` / `by decide +kernel`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecGrammarStage1

open Mettapedia.GSLT.Readers
open Mettapedia.GSLT.Readers.SLR (Sym Prod)
open Mettapedia.GSLT.Readers.TokenProfile (ByteSet codes)
open Mettapedia.GSLT.Readers.TokenProfileV2 (TokenClass)
open Mettapedia.GSLT.Readers.TreeCheck (Tree Grammar Derives DerivesItems check WellFormed)
open Mettapedia.GSLT.Readers.MM0
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness
  (isForbiddenWs specCheckNul specCheckUtf8 specCheckBytes ValidUtf8 specCheckBytes_sound)

/-! ## Section 1: Byte Classes & Byte-Injective Raw Strings -/

def isBlankByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x0A

def isSingleDelimByte (b : UInt8) : Bool :=
  b == 42 || b == 46 || b == 58 || b == 59 || b == 40 ||
  b == 41 || b == 62 || b == 123 || b == 125 || b == 61

def isIdentStartByte (b : UInt8) : Bool :=
  (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) || b == 0x5F

def isDigitByte (b : UInt8) : Bool :=
  0x30 ≤ b && b ≤ 0x39

def isPosDigitByte (b : UInt8) : Bool :=
  0x31 ≤ b && b ≤ 0x39

def isIdentRestByte (b : UInt8) : Bool :=
  isIdentStartByte b || isDigitByte b

/-- Byte-injective encoding of raw bytes into a Lean `String` (matches `Math.ofBytes`).
Every `b : UInt8` satisfies `b.toNat < 256 < 0xD800`, so `Char.ofNat b.toNat` is injective. -/
def bytesToRawString (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

def rawStringToBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

theorem char_ofNat_uint8_toNat (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have hlt : b.toNat < 256 := b.toNat_lt
  have hval : b.toNat.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, hval]

theorem rawStringToBytes_bytesToRawString (bs : List UInt8) :
    rawStringToBytes (bytesToRawString bs) = bs := by
  unfold rawStringToBytes bytesToRawString
  rw [String.toList_ofList, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.map_cons, Function.comp_apply, char_ofNat_uint8_toNat, UInt8.ofNat_toNat]
      exact congrArg (b :: ·) ih

theorem bytesToRawString_injective {a b : List UInt8}
    (h : bytesToRawString a = bytesToRawString b) : a = b := by
  have h' := congrArg rawStringToBytes h
  simpa only [rawStringToBytes_bytesToRawString] using h'

theorem codes_bytesToRawString (bs : List UInt8) :
    codes (bytesToRawString bs) = bs.map UInt8.toNat := by
  unfold codes bytesToRawString
  rw [String.toList_ofList, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.map_cons, Function.comp_apply, char_ofNat_uint8_toNat]
      exact congrArg (b.toNat :: ·) ih

private theorem uint8_not_lt_of_ge {a b : UInt8} (hle : b ≤ a) (hlt : a < b) : False := by
  have h1 : b.toNat ≤ a.toNat := UInt8.le_iff_toNat_le.mp hle
  have h2 : a.toNat < b.toNat := UInt8.lt_iff_toNat_lt.mp hlt
  omega

private theorem uint8_lt_80_contra {b lo : UInt8} (hsep : b < 0x80) (hlo : lo ≤ b)
    (hge : 0x80 ≤ lo) : False := by
  have h1 : b.toNat < (0x80 : UInt8).toNat := UInt8.lt_iff_toNat_lt.mp hsep
  have h2 : lo.toNat ≤ b.toNat := UInt8.le_iff_toNat_le.mp hlo
  have h3 : (0x80 : UInt8).toNat ≤ lo.toNat := UInt8.le_iff_toNat_le.mp hge
  omega

/-- Valid UTF-8 is closed under splitting at any ASCII sync byte (`b < 0x80`). -/
theorem validUtf8_split_ascii {pre suf : List UInt8} {sep : UInt8}
    (hsep : sep < 0x80) (h : ValidUtf8 (pre ++ sep :: suf)) :
    ValidUtf8 pre ∧ ValidUtf8 suf := by
  suffices key : ∀ n (pre : List UInt8), pre.length ≤ n →
      ValidUtf8 (pre ++ sep :: suf) → ValidUtf8 pre ∧ ValidUtf8 suf from
    key pre.length pre (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro pre hlen h
      cases pre with
      | nil =>
          simp only [List.nil_append] at h
          generalize hbs : sep :: suf = bs at h
          cases h with
          | nil => cases hbs
          | ascii _ hsuf => cases hbs; exact ⟨.nil, hsuf⟩
          | two h0l => cases hbs; exact absurd (uint8_lt_80_contra hsep h0l (by decide)) id
          | threeE0 => cases hbs; exact absurd hsep (by decide)
          | threeMid h0 =>
              cases hbs
              rcases h0 with ⟨hlo, _⟩ | ⟨hlo, _⟩
              · exact absurd (uint8_lt_80_contra hsep hlo (by decide)) id
              · exact absurd (uint8_lt_80_contra hsep hlo (by decide)) id
          | threeED => cases hbs; exact absurd hsep (by decide)
          | fourF0 => cases hbs; exact absurd hsep (by decide)
          | fourMid h0l => cases hbs; exact absurd (uint8_lt_80_contra hsep h0l (by decide)) id
          | fourF4 => cases hbs; exact absurd hsep (by decide)
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro pre hlen h
      cases pre with
      | nil =>
          simp only [List.nil_append] at h
          generalize hbs : sep :: suf = bs at h
          cases h with
          | nil => cases hbs
          | ascii _ hsuf => cases hbs; exact ⟨.nil, hsuf⟩
          | two h0l => cases hbs; exact absurd (uint8_lt_80_contra hsep h0l (by decide)) id
          | threeE0 => cases hbs; exact absurd hsep (by decide)
          | threeMid h0 =>
              cases hbs
              rcases h0 with ⟨hlo, _⟩ | ⟨hlo, _⟩
              · exact absurd (uint8_lt_80_contra hsep hlo (by decide)) id
              · exact absurd (uint8_lt_80_contra hsep hlo (by decide)) id
          | threeED => cases hbs; exact absurd hsep (by decide)
          | fourF0 => cases hbs; exact absurd hsep (by decide)
          | fourMid h0l => cases hbs; exact absurd (uint8_lt_80_contra hsep h0l (by decide)) id
          | fourF4 => cases hbs; exact absurd hsep (by decide)
      | cons b0 rest =>
          simp only [List.cons_append] at h
          generalize hbs : b0 :: (rest ++ sep :: suf) = bs at h
          cases h with
          | nil => cases hbs
          | ascii hb0 hrest =>
              cases hbs
              obtain ⟨hp, hs⟩ := ih rest (by simp at hlen; omega) hrest
              exact ⟨.ascii hb0 hp, hs⟩
          | two h0l h0u h1l h1u hrest =>
              cases rest with
              | nil =>
                  cases hbs
                  exact absurd (uint8_lt_80_contra hsep h1l (by decide)) id
              | cons b1 r1 =>
                  cases hbs
                  obtain ⟨hp, hs⟩ := ih r1 (by simp at hlen; omega) hrest
                  exact ⟨.two h0l h0u h1l h1u hp, hs⟩
          | threeE0 h1l h1u h2l h2u hrest =>
              cases rest with
              | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h1l (by decide)) id
              | cons b1 r1 =>
                  cases r1 with
                  | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h2l (by decide)) id
                  | cons b2 r2 =>
                      cases hbs
                      obtain ⟨hp, hs⟩ := ih r2 (by simp at hlen; omega) hrest
                      exact ⟨.threeE0 h1l h1u h2l h2u hp, hs⟩
          | threeMid h0 h1l h1u h2l h2u hrest =>
              cases rest with
              | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h1l (by decide)) id
              | cons b1 r1 =>
                  cases r1 with
                  | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h2l (by decide)) id
                  | cons b2 r2 =>
                      cases hbs
                      obtain ⟨hp, hs⟩ := ih r2 (by simp at hlen; omega) hrest
                      exact ⟨.threeMid h0 h1l h1u h2l h2u hp, hs⟩
          | threeED h1l h1u h2l h2u hrest =>
              cases rest with
              | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h1l (by decide)) id
              | cons b1 r1 =>
                  cases r1 with
                  | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h2l (by decide)) id
                  | cons b2 r2 =>
                      cases hbs
                      obtain ⟨hp, hs⟩ := ih r2 (by simp at hlen; omega) hrest
                      exact ⟨.threeED h1l h1u h2l h2u hp, hs⟩
          | fourF0 h1l h1u h2l h2u h3l h3u hrest =>
              cases rest with
              | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h1l (by decide)) id
              | cons b1 r1 =>
                  cases r1 with
                  | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h2l (by decide)) id
                  | cons b2 r2 =>
                      cases r2 with
                      | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h3l (by decide)) id
                      | cons b3 r3 =>
                          cases hbs
                          obtain ⟨hp, hs⟩ := ih r3 (by simp at hlen; omega) hrest
                          exact ⟨.fourF0 h1l h1u h2l h2u h3l h3u hp, hs⟩
          | fourMid h0l h0u h1l h1u h2l h2u h3l h3u hrest =>
              cases rest with
              | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h1l (by decide)) id
              | cons b1 r1 =>
                  cases r1 with
                  | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h2l (by decide)) id
                  | cons b2 r2 =>
                      cases r2 with
                      | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h3l (by decide)) id
                      | cons b3 r3 =>
                          cases hbs
                          obtain ⟨hp, hs⟩ := ih r3 (by simp at hlen; omega) hrest
                          exact ⟨.fourMid h0l h0u h1l h1u h2l h2u h3l h3u hp, hs⟩
          | fourF4 h1l h1u h2l h2u h3l h3u hrest =>
              cases rest with
              | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h1l (by decide)) id
              | cons b1 r1 =>
                  cases r1 with
                  | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h2l (by decide)) id
                  | cons b2 r2 =>
                      cases r2 with
                      | nil => cases hbs; exact absurd (uint8_lt_80_contra hsep h3l (by decide)) id
                      | cons b3 r3 =>
                          cases hbs
                          obtain ⟨hp, hs⟩ := ih r3 (by simp at hlen; omega) hrest
                          exact ⟨.fourF4 h1l h1u h2l h2u h3l h3u hp, hs⟩

theorem validUtf8_append {a b : List UInt8} (ha : ValidUtf8 a) (hb : ValidUtf8 b) :
    ValidUtf8 (a ++ b) := by
  induction ha with
  | nil => exact hb
  | ascii h0 _ ih => exact .ascii h0 ih
  | two h0l h0u h1l h1u _ ih => exact .two h0l h0u h1l h1u ih
  | threeE0 h1l h1u h2l h2u _ ih => exact .threeE0 h1l h1u h2l h2u ih
  | threeMid h0 h1l h1u h2l h2u _ ih => exact .threeMid h0 h1l h1u h2l h2u ih
  | threeED h1l h1u h2l h2u _ ih => exact .threeED h1l h1u h2l h2u ih
  | fourF0 h1l h1u h2l h2u h3l h3u _ ih => exact .fourF0 h1l h1u h2l h2u h3l h3u ih
  | fourMid h0l h0u h1l h1u h2l h2u h3l h3u _ ih => exact .fourMid h0l h0u h1l h1u h2l h2u h3l h3u ih
  | fourF4 h1l h1u h2l h2u h3l h3u _ ih => exact .fourF4 h1l h1u h2l h2u h3l h3u ih

private theorem uint8_not_le_of_gt {a b : UInt8} (h : b < a) : ¬ (a ≤ b) := by
  intro hle
  have h1 := UInt8.lt_iff_toNat_lt.mp h
  have h2 := UInt8.le_iff_toNat_le.mp hle
  omega

private theorem byteInRange_false_of_gt {b lo hi : UInt8} (h : hi < b) :
    RuleModuleSpecSoundness.byteInRange b lo hi = false := by
  simp only [RuleModuleSpecSoundness.byteInRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (uint8_not_le_of_gt h)

private theorem uint8_lt_trans_le {a b c : UInt8} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have ha := UInt8.lt_iff_toNat_lt.mp h1
  have hb := UInt8.le_iff_toNat_le.mp h2
  exact UInt8.lt_iff_toNat_lt.mpr (by omega)

theorem specCheckUtf8_complete {bs : List UInt8} (hutf : ValidUtf8 bs)
    (hws : ∀ b ∈ bs, isForbiddenWs b = false) : specCheckUtf8 bs = true := by
  induction hutf with
  | nil => rfl
  | @ascii b rest hb _ ih =>
      have hbws : isForbiddenWs b = false := hws b List.mem_cons_self
      have hrest := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
      unfold specCheckUtf8
      simp [hb, hbws, hrest]
  | @two b0 b1 rest h0l h0u h1l h1u _ ih =>
      have hrest := ih (fun x hx => hws x (by simp [hx]))
      have hnotlt : ¬ (b0 < 0x80) := fun h => uint8_lt_80_contra h h0l (by decide)
      have hbr0 : RuleModuleSpecSoundness.byteInRange b0 0xC2 0xDF = true := by
        simp [RuleModuleSpecSoundness.byteInRange, h0l, h0u]
      have hc1 : RuleModuleSpecSoundness.isUtf8Cont b1 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h1l, h1u]
      unfold specCheckUtf8
      simp [hnotlt, hbr0, hc1, hrest]
  | @threeE0 b1 b2 rest h1l h1u h2l h2u _ ih =>
      have hrest := ih (fun x hx => hws x (by simp [hx]))
      have hb1 : RuleModuleSpecSoundness.byteInRange b1 0xA0 0xBF = true := by
        simp [RuleModuleSpecSoundness.byteInRange, h1l, h1u]
      have hc2 : RuleModuleSpecSoundness.isUtf8Cont b2 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h2l, h2u]
      have he0_not_lt : ¬ ((0xE0 : UInt8) < 0x80) := by decide
      have he0_not_2 : RuleModuleSpecSoundness.byteInRange 0xE0 0xC2 0xDF = false := by decide
      unfold specCheckUtf8
      simp [he0_not_lt, he0_not_2, hb1, hc2, hrest]
  | @threeMid b0 b1 b2 rest h0 h1l h1u h2l h2u _ ih =>
      have hrest := ih (fun x hx => hws x (by simp [hx]))
      have hnotlt : ¬ (b0 < 0x80) := by
        intro hlt; rcases h0 with ⟨hlo, _⟩ | ⟨hlo, _⟩
        · exact uint8_lt_80_contra hlt hlo (by decide)
        · exact uint8_lt_80_contra hlt hlo (by decide)
      have hnot2 : RuleModuleSpecSoundness.byteInRange b0 0xC2 0xDF = false := by
        rcases h0 with ⟨hlo, _⟩ | ⟨hlo, _⟩
        · exact byteInRange_false_of_gt (uint8_lt_trans_le (by decide : (0xDF : UInt8) < 0xE1) hlo)
        · exact byteInRange_false_of_gt (uint8_lt_trans_le (by decide : (0xDF : UInt8) < 0xEE) hlo)
      have hnotE0 : (b0 == 0xE0) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; subst heq
        rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      have hmid : (RuleModuleSpecSoundness.byteInRange b0 0xE1 0xEC ||
                   RuleModuleSpecSoundness.byteInRange b0 0xEE 0xEF) = true := by
        rcases h0 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · simp [RuleModuleSpecSoundness.byteInRange, hlo, hhi]
        · simp [RuleModuleSpecSoundness.byteInRange, hlo, hhi]
      have hc1 : RuleModuleSpecSoundness.isUtf8Cont b1 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h1l, h1u]
      have hc2 : RuleModuleSpecSoundness.isUtf8Cont b2 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h2l, h2u]
      unfold specCheckUtf8
      simp [hnotlt, hnot2, hnotE0, hmid, hc1, hc2, hrest]
  | @threeED b1 b2 rest h1l h1u h2l h2u _ ih =>
      have hrest := ih (fun x hx => hws x (by simp [hx]))
      have hb1 : RuleModuleSpecSoundness.byteInRange b1 0x80 0x9F = true := by
        simp [RuleModuleSpecSoundness.byteInRange, h1l, h1u]
      have hc2 : RuleModuleSpecSoundness.isUtf8Cont b2 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h2l, h2u]
      have hed1 : ¬ ((0xED : UInt8) < 0x80) := by decide
      have hed2 : RuleModuleSpecSoundness.byteInRange 0xED 0xC2 0xDF = false := by decide
      have hed3 : ((0xED : UInt8) == 0xE0) = false := by decide
      have hed4 : (RuleModuleSpecSoundness.byteInRange 0xED 0xE1 0xEC ||
                   RuleModuleSpecSoundness.byteInRange 0xED 0xEE 0xEF) = false := by decide
      unfold specCheckUtf8
      simp [hed1, hed2, hed3, hed4, hb1, hc2, hrest]
  | @fourF0 b1 b2 b3 rest h1l h1u h2l h2u h3l h3u _ ih =>
      have hrest := ih (fun x hx => hws x (by simp [hx]))
      have hb1 : RuleModuleSpecSoundness.byteInRange b1 0x90 0xBF = true := by
        simp [RuleModuleSpecSoundness.byteInRange, h1l, h1u]
      have hc2 : RuleModuleSpecSoundness.isUtf8Cont b2 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h2l, h2u]
      have hc3 : RuleModuleSpecSoundness.isUtf8Cont b3 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h3l, h3u]
      have hf1 : ¬ ((0xF0 : UInt8) < 0x80) := by decide
      have hf2 : RuleModuleSpecSoundness.byteInRange 0xF0 0xC2 0xDF = false := by decide
      have hf3 : ((0xF0 : UInt8) == 0xE0) = false := by decide
      have hf4 : (RuleModuleSpecSoundness.byteInRange 0xF0 0xE1 0xEC ||
                  RuleModuleSpecSoundness.byteInRange 0xF0 0xEE 0xEF) = false := by decide
      have hf5 : ((0xF0 : UInt8) == 0xED) = false := by decide
      unfold specCheckUtf8
      simp [hf1, hf2, hf3, hf4, hf5, hb1, hc2, hc3, hrest]
  | @fourMid b0 b1 b2 b3 rest h0l h0u h1l h1u h2l h2u h3l h3u _ ih =>
      have hrest := ih (fun x hx => hws x (by simp [hx]))
      have hnotlt : ¬ (b0 < 0x80) := fun h => uint8_lt_80_contra h h0l (by decide)
      have hnot2 : RuleModuleSpecSoundness.byteInRange b0 0xC2 0xDF = false :=
        byteInRange_false_of_gt (uint8_lt_trans_le (by decide : (0xDF : UInt8) < 0xF1) h0l)
      have hnotE0 : (b0 == 0xE0) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact absurd h0l (by decide)
      have hnotMid : (RuleModuleSpecSoundness.byteInRange b0 0xE1 0xEC ||
                      RuleModuleSpecSoundness.byteInRange b0 0xEE 0xEF) = false := by
        rw [Bool.or_eq_false_iff]
        exact ⟨byteInRange_false_of_gt (uint8_lt_trans_le (by decide : (0xEC : UInt8) < 0xF1) h0l),
               byteInRange_false_of_gt (uint8_lt_trans_le (by decide : (0xEF : UInt8) < 0xF1) h0l)⟩
      have hnotED : (b0 == 0xED) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact absurd h0l (by decide)
      have hnotF0 : (b0 == 0xF0) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact absurd h0l (by decide)
      have hfmid : RuleModuleSpecSoundness.byteInRange b0 0xF1 0xF3 = true := by
        simp [RuleModuleSpecSoundness.byteInRange, h0l, h0u]
      have hc1 : RuleModuleSpecSoundness.isUtf8Cont b1 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h1l, h1u]
      have hc2 : RuleModuleSpecSoundness.isUtf8Cont b2 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h2l, h2u]
      have hc3 : RuleModuleSpecSoundness.isUtf8Cont b3 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h3l, h3u]
      unfold specCheckUtf8
      simp [hnotlt, hnot2, hnotE0, hnotMid, hnotED, hnotF0, hfmid, hc1, hc2, hc3, hrest]
  | @fourF4 b1 b2 b3 rest h1l h1u h2l h2u h3l h3u _ ih =>
      have hrest := ih (fun x hx => hws x (by simp [hx]))
      have hb1 : RuleModuleSpecSoundness.byteInRange b1 0x80 0x8F = true := by
        simp [RuleModuleSpecSoundness.byteInRange, h1l, h1u]
      have hc2 : RuleModuleSpecSoundness.isUtf8Cont b2 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h2l, h2u]
      have hc3 : RuleModuleSpecSoundness.isUtf8Cont b3 = true := by
        simp [RuleModuleSpecSoundness.isUtf8Cont, RuleModuleSpecSoundness.byteInRange, h3l, h3u]
      have hf1 : ¬ ((0xF4 : UInt8) < 0x80) := by decide
      have hf2 : RuleModuleSpecSoundness.byteInRange 0xF4 0xC2 0xDF = false := by decide
      have hf3 : ((0xF4 : UInt8) == 0xE0) = false := by decide
      have hf4 : (RuleModuleSpecSoundness.byteInRange 0xF4 0xE1 0xEC ||
                  RuleModuleSpecSoundness.byteInRange 0xF4 0xEE 0xEF) = false := by decide
      have hf5 : ((0xF4 : UInt8) == 0xED) = false := by decide
      have hf6 : ((0xF4 : UInt8) == 0xF0) = false := by decide
      have hf7 : RuleModuleSpecSoundness.byteInRange 0xF4 0xF1 0xF3 = false := by decide
      unfold specCheckUtf8
      simp [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hb1, hc2, hc3, hrest]

theorem specCheckBytes_iff (bs : List UInt8) :
    specCheckBytes bs = true ↔
      ValidUtf8 bs ∧ ∀ b ∈ bs, b ≠ 0 ∧ isForbiddenWs b = false := by
  constructor
  · exact specCheckBytes_sound bs
  · rintro ⟨hutf, hall⟩
    simp only [specCheckBytes, Bool.and_eq_true]
    exact ⟨(RuleModuleSpecSoundness.specCheckNul_iff bs).mpr (fun b hb => (hall b hb).1),
           specCheckUtf8_complete hutf (fun b hb => (hall b hb).2)⟩

/-! ## Section 2: Declarative Maximal-Munch Stage 0/1 Lexer (`LexesTo`) -/

/-- Declarative Stage 1 maximal-munch tokenization of a byte stream (`mm0.md` "Lexical
structure", with Stage 0 blanks and `--` comments extending to `\n` or EOF). -/
inductive LexesTo : List UInt8 → List String → Prop where
  | nil : LexesTo [] []
  | blank {b : UInt8} {rest : List UInt8} {toks : List String}
      (hb : isBlankByte b = true) (h : LexesTo rest toks) :
      LexesTo (b :: rest) toks
  | commentNl {body rest : List UInt8} {toks : List String}
      (hbody : ∀ c ∈ body, c ≠ 0x0A) (h : LexesTo rest toks) :
      LexesTo (0x2D :: 0x2D :: (body ++ 0x0A :: rest)) toks
  | commentEof {body : List UInt8}
      (hbody : ∀ c ∈ body, c ≠ 0x0A) :
      LexesTo (0x2D :: 0x2D :: body) []
  | delim {b : UInt8} {rest : List UInt8} {toks : List String}
      (hb : isSingleDelimByte b = true) (h : LexesTo rest toks) :
      LexesTo (b :: rest) (bytesToRawString [b] :: toks)
  | ident {b : UInt8} {more rest : List UInt8} {toks : List String}
      (hb : isIdentStartByte b = true)
      (hmore : ∀ c ∈ more, isIdentRestByte c = true)
      (hstop : ∀ c r, rest = c :: r → isIdentRestByte c = false)
      (h : LexesTo rest toks) :
      LexesTo (b :: (more ++ rest)) (bytesToRawString (b :: more) :: toks)
  | numZero {rest : List UInt8} {toks : List String}
      (hstop : ∀ c r, rest = c :: r → isIdentRestByte c = false)
      (h : LexesTo rest toks) :
      LexesTo (0x30 :: rest) ("0" :: toks)
  | numPos {b : UInt8} {more rest : List UInt8} {toks : List String}
      (hb : isPosDigitByte b = true)
      (hmore : ∀ c ∈ more, isDigitByte c = true)
      (hstop : ∀ c r, rest = c :: r → isIdentRestByte c = false)
      (h : LexesTo rest toks) :
      LexesTo (b :: (more ++ rest)) (bytesToRawString (b :: more) :: toks)
  | math {body rest : List UInt8} {toks : List String}
      (hbody : ∀ c ∈ body, c ≠ 0x24) (h : LexesTo rest toks) :
      LexesTo (0x24 :: (body ++ 0x24 :: rest)) (bytesToRawString (0x24 :: body ++ [0x24]) :: toks)

/-- Combined Stage 0 + Stage 1 declarative byte-level lexical validity. -/
def Stage1ValidLex (bs : List UInt8) (toks : List String) : Prop :=
  ValidUtf8 bs ∧ (∀ b ∈ bs, b ≠ 0 ∧ isForbiddenWs b = false) ∧ LexesTo bs toks

private theorem span_split_unique {α : Type} (P : α → Bool) :
    ∀ {a1 r1 a2 r2 : List α},
      a1 ++ r1 = a2 ++ r2 →
      (∀ x ∈ a1, P x = true) →
      (∀ x r, r1 = x :: r → P x = false) →
      (∀ x ∈ a2, P x = true) →
      (∀ x r, r2 = x :: r → P x = false) →
      a1 = a2 ∧ r1 = r2
  | [], r1, [], r2, heq, _, _, _, _ => ⟨rfl, heq⟩
  | [], r1, x :: a2, r2, heq, _, hs1, ha2, _ => by
      have hx : P x = true := ha2 x List.mem_cons_self
      have hfx : P x = false := hs1 x (a2 ++ r2) heq
      rw [hx] at hfx; exact Bool.noConfusion hfx
  | x :: a1, r1, [], r2, heq, ha1, _, _, hs2 => by
      have hx : P x = true := ha1 x List.mem_cons_self
      have hfx : P x = false := hs2 x (a1 ++ r1) heq.symm
      rw [hx] at hfx; exact Bool.noConfusion hfx
  | x :: a1, r1, y :: a2, r2, heq, ha1, hs1, ha2, hs2 => by
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨ha, hr⟩ := span_split_unique P htail
        (fun z hz => ha1 z (List.mem_cons_of_mem _ hz)) hs1
        (fun z hz => ha2 z (List.mem_cons_of_mem _ hz)) hs2
      exact ⟨congrArg (x :: ·) ha, hr⟩

private theorem delim_split_unique {α : Type} [DecidableEq α] (sep : α) :
    ∀ {a1 r1 a2 r2 : List α},
      a1 ++ sep :: r1 = a2 ++ sep :: r2 →
      (∀ x ∈ a1, x ≠ sep) →
      (∀ x ∈ a2, x ≠ sep) →
      a1 = a2 ∧ r1 = r2
  | [], r1, [], r2, heq, _, _ => by
      simp only [List.nil_append, List.cons.injEq, true_and] at heq; exact ⟨rfl, heq⟩
  | [], r1, x :: a2, r2, heq, _, ha2 => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.1.symm (ha2 x List.mem_cons_self)
  | x :: a1, r1, [], r2, heq, ha1, _ => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.1 (ha1 x List.mem_cons_self)
  | x :: a1, r1, y :: a2, r2, heq, ha1, ha2 => by
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨ha, hr⟩ := delim_split_unique sep htail
        (fun z hz => ha1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => ha2 z (List.mem_cons_of_mem _ hz))
      exact ⟨congrArg (x :: ·) ha, hr⟩

private theorem isDigitByte_implies_isIdentRest (b : UInt8) (h : isDigitByte b = true) :
    isIdentRestByte b = true := by
  simp [isIdentRestByte, h]

private theorem byte_class_disjoint (b : UInt8) :
    (isBlankByte b = true → isSingleDelimByte b = false ∧ isIdentStartByte b = false ∧
      isPosDigitByte b = false ∧ b ≠ 0x2D ∧ b ≠ 0x30 ∧ b ≠ 0x24) ∧
    (isSingleDelimByte b = true → isIdentStartByte b = false ∧ isPosDigitByte b = false ∧
      b ≠ 0x2D ∧ b ≠ 0x30 ∧ b ≠ 0x24) ∧
    (isIdentStartByte b = true → isPosDigitByte b = false ∧ b ≠ 0x2D ∧ b ≠ 0x30 ∧ b ≠ 0x24) ∧
    (isPosDigitByte b = true → b ≠ 0x2D ∧ b ≠ 0x30 ∧ b ≠ 0x24) := by
  revert b
  decide

/-- **Stage 0/1 Lexer Uniqueness:** every byte stream has at most one `LexesTo` token list. -/
theorem lexesTo_unique {bs : List UInt8} {t1 t2 : List String}
    (h1 : LexesTo bs t1) (h2 : LexesTo bs t2) : t1 = t2 := by
  suffices key : ∀ n (bs : List UInt8) t1 t2, bs.length ≤ n →
      LexesTo bs t1 → LexesTo bs t2 → t1 = t2 from
    key bs.length bs t1 t2 (Nat.le_refl _) h1 h2
  intro n
  induction n with
  | zero =>
      intro bs t1 t2 hlen h1 h2
      cases bs with
      | nil => cases h1; cases h2; rfl
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs t1 t2 hlen h1 h2
      cases h1 with
      | nil => cases h2; rfl
      | @blank b rest toks1 hb hr1 =>
          have hd := (byte_class_disjoint b).1 hb
          generalize hbs : b :: rest = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank _ hr2 =>
              cases hbs
              exact ih rest _ _ (by simp at hlen; omega) hr1 hr2
          | commentNl => cases hbs; exact absurd rfl hd.2.2.2.1
          | commentEof => cases hbs; exact absurd rfl hd.2.2.2.1
          | delim hb2 => cases hbs; rw [hd.1] at hb2; exact Bool.noConfusion hb2
          | ident hb2 => cases hbs; rw [hd.2.1] at hb2; exact Bool.noConfusion hb2
          | numZero => cases hbs; exact absurd rfl hd.2.2.2.2.1
          | numPos hb2 => cases hbs; rw [hd.2.2.1] at hb2; exact Bool.noConfusion hb2
          | math => cases hbs; exact absurd rfl hd.2.2.2.2.2
      | @commentNl body1 rest1 toks1 hbody1 hr1 =>
          generalize hbs : 0x2D :: 0x2D :: (body1 ++ 0x0A :: rest1) = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank hb2 => cases hbs; exact absurd rfl ((byte_class_disjoint 0x2D).1 hb2).2.2.2.1
          | @commentNl body2 rest2 toks2 hbody2 hr2 =>
              simp only [List.cons.injEq, true_and] at hbs
              obtain ⟨rfl, rfl⟩ := delim_split_unique 0x0A hbs hbody1 hbody2
              exact ih rest1 _ _ (by simp at hlen; omega) hr1 hr2
          | @commentEof body2 hbody2 =>
              simp only [List.cons.injEq, true_and] at hbs
              have hmem : (0x0A : UInt8) ∈ body2 := by
                rw [← hbs]; exact List.mem_append_right _ List.mem_cons_self
              exact absurd rfl (hbody2 0x0A hmem)
          | delim hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x2D).2.1 hb2).2.2.1
          | ident hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x2D).2.2.1 hb2).2.1
          | numZero => exact absurd (List.cons.inj hbs).1 (by decide)
          | numPos hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x2D).2.2.2 hb2).1
          | math => exact absurd (List.cons.inj hbs).1 (by decide)
      | @commentEof body1 hbody1 =>
          generalize hbs : 0x2D :: 0x2D :: body1 = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x2D).1 hb2).2.2.2.1
          | @commentNl body2 rest2 _ hbody2 _ =>
              simp only [List.cons.injEq, true_and] at hbs
              have hmem : (0x0A : UInt8) ∈ body1 := by
                rw [hbs]; exact List.mem_append_right _ List.mem_cons_self
              exact absurd rfl (hbody1 0x0A hmem)
          | commentEof => rfl
          | delim hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x2D).2.1 hb2).2.2.1
          | ident hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x2D).2.2.1 hb2).2.1
          | numZero => exact absurd (List.cons.inj hbs).1 (by decide)
          | numPos hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x2D).2.2.2 hb2).1
          | math => exact absurd (List.cons.inj hbs).1 (by decide)
      | @delim b rest toks1 hb hr1 =>
          have hd := (byte_class_disjoint b).2.1 hb
          generalize hbs : b :: rest = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [((byte_class_disjoint b).1 hb2).1] at hb; exact Bool.noConfusion hb
          | commentNl => exact absurd (List.cons.inj hbs).1 hd.2.2.1
          | commentEof => exact absurd (List.cons.inj hbs).1 hd.2.2.1
          | delim _ hr2 =>
              cases hbs
              exact congrArg (bytesToRawString [b] :: ·) (ih rest _ _ (by simp at hlen; omega) hr1 hr2)
          | ident hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [hd.1] at hb2; exact Bool.noConfusion hb2
          | numZero => exact absurd (List.cons.inj hbs).1 hd.2.2.2.1
          | numPos hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [hd.2.1] at hb2; exact Bool.noConfusion hb2
          | math => exact absurd (List.cons.inj hbs).1 hd.2.2.2.2
      | @ident b more1 rest1 toks1 hb hmore1 hstop1 hr1 =>
          have hd := (byte_class_disjoint b).2.2.1 hb
          generalize hbs : b :: (more1 ++ rest1) = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [((byte_class_disjoint b).1 hb2).2.1] at hb; exact Bool.noConfusion hb
          | commentNl => exact absurd (List.cons.inj hbs).1 hd.2.1
          | commentEof => exact absurd (List.cons.inj hbs).1 hd.2.1
          | delim hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [((byte_class_disjoint b).2.1 hb2).1] at hb; exact Bool.noConfusion hb
          | @ident _ more2 rest2 toks2 _ hmore2 hstop2 hr2 =>
              simp only [List.cons.injEq] at hbs
              obtain ⟨rfl, htail⟩ := hbs
              obtain ⟨rfl, rfl⟩ := span_split_unique isIdentRestByte htail hmore1 hstop1 hmore2 hstop2
              exact congrArg (bytesToRawString (b :: more1) :: ·)
                (ih rest1 _ _ (by simp at hlen; omega) hr1 hr2)
          | numZero => exact absurd (List.cons.inj hbs).1 hd.2.2.1
          | numPos hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [hd.1] at hb2; exact Bool.noConfusion hb2
          | math => exact absurd (List.cons.inj hbs).1 hd.2.2.2
      | @numZero rest1 toks1 hstop1 hr1 =>
          generalize hbs : 0x30 :: rest1 = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x30).1 hb2).2.2.2.2.1
          | commentNl => exact absurd (List.cons.inj hbs).1 (by decide)
          | commentEof => exact absurd (List.cons.inj hbs).1 (by decide)
          | delim hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x30).2.1 hb2).2.2.2.1
          | ident hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x30).2.2.1 hb2).2.2.1
          | numZero _ hr2 =>
              cases hbs
              exact congrArg ("0" :: ·) (ih rest1 _ _ (by simp at hlen; omega) hr1 hr2)
          | numPos hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x30).2.2.2 hb2).2.1
          | math => exact absurd (List.cons.inj hbs).1 (by decide)
      | @numPos b more1 rest1 toks1 hb hmore1 hstop1 hr1 =>
          have hd := (byte_class_disjoint b).2.2.2 hb
          generalize hbs : b :: (more1 ++ rest1) = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [((byte_class_disjoint b).1 hb2).2.2.1] at hb; exact Bool.noConfusion hb
          | commentNl => exact absurd (List.cons.inj hbs).1 hd.1
          | commentEof => exact absurd (List.cons.inj hbs).1 hd.1
          | delim hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [((byte_class_disjoint b).2.1 hb2).2.1] at hb; exact Bool.noConfusion hb
          | ident hb2 => have hh := (List.cons.inj hbs).1; subst hh; rw [((byte_class_disjoint b).2.2.1 hb2).1] at hb; exact Bool.noConfusion hb
          | numZero => exact absurd (List.cons.inj hbs).1 hd.2.1
          | @numPos _ more2 rest2 toks2 _ hmore2 hstop2 hr2 =>
              simp only [List.cons.injEq] at hbs
              obtain ⟨rfl, htail⟩ := hbs
              have hmore1' : ∀ c ∈ more1, isIdentRestByte c = true :=
                fun c hc => isDigitByte_implies_isIdentRest c (hmore1 c hc)
              have hmore2' : ∀ c ∈ more2, isIdentRestByte c = true :=
                fun c hc => isDigitByte_implies_isIdentRest c (hmore2 c hc)
              obtain ⟨rfl, rfl⟩ := span_split_unique isIdentRestByte htail hmore1' hstop1 hmore2' hstop2
              exact congrArg (bytesToRawString (b :: more1) :: ·)
                (ih rest1 _ _ (by simp at hlen; omega) hr1 hr2)
          | math => exact absurd (List.cons.inj hbs).1 hd.2.2
      | @math body1 rest1 toks1 hbody1 hr1 =>
          generalize hbs : 0x24 :: (body1 ++ 0x24 :: rest1) = bs' at h2
          cases h2 with
          | nil => cases hbs
          | blank hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x24).1 hb2).2.2.2.2.2
          | commentNl => exact absurd (List.cons.inj hbs).1 (by decide)
          | commentEof => exact absurd (List.cons.inj hbs).1 (by decide)
          | delim hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x24).2.1 hb2).2.2.2.2
          | ident hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x24).2.2.1 hb2).2.2.2
          | numZero => exact absurd (List.cons.inj hbs).1 (by decide)
          | numPos hb2 => have hh := (List.cons.inj hbs).1; subst hh; exact absurd rfl ((byte_class_disjoint 0x24).2.2.2 hb2).2.2
          | @math body2 rest2 toks2 hbody2 hr2 =>
              simp only [List.cons.injEq, true_and] at hbs
              obtain ⟨rfl, rfl⟩ := delim_split_unique 0x24 hbs hbody1 hbody2
              exact congrArg (bytesToRawString (0x24 :: body1 ++ [0x24]) :: ·)
                (ih rest1 _ _ (by simp at hlen; omega) hr1 hr2)

/-! ### Executable Stage 1 Lexer (`stage1Lex?`) and Soundness/Completeness -/

def spanBytes (P : UInt8 → Bool) : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: rest =>
      if P b then
        let (pre, suf) := spanBytes P rest
        (b :: pre, suf)
      else ([], b :: rest)

theorem spanBytes_spec (P : UInt8 → Bool) (bs : List UInt8) :
    (spanBytes P bs).1 ++ (spanBytes P bs).2 = bs ∧
    (∀ x ∈ (spanBytes P bs).1, P x = true) ∧
    (∀ x r, (spanBytes P bs).2 = x :: r → P x = false) ∧
    (spanBytes P bs).2.length ≤ bs.length := by
  induction bs with
  | nil => simp [spanBytes]
  | cons b rest ih =>
      unfold spanBytes
      split
      · next hb =>
          rcases ih with ⟨happ, hpre, hstop, hlen⟩
          refine ⟨by simp [happ], ?_, hstop, by simp; omega⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact hpre x hx
      · next hb =>
          have hbf : P b = false := by cases h : P b <;> simp_all
          refine ⟨rfl, by simp, ?_, Nat.le_refl _⟩
          intro x r heq
          cases heq; exact hbf

theorem spanBytes_eq_of_spec (P : UInt8 → Bool) {pre suf : List UInt8}
    (hpre : ∀ x ∈ pre, P x = true) (hstop : ∀ x r, suf = x :: r → P x = false) :
    spanBytes P (pre ++ suf) = (pre, suf) := by
  have hsp := spanBytes_spec P (pre ++ suf)
  rcases heq : spanBytes P (pre ++ suf) with ⟨p, s⟩
  rw [heq] at hsp
  obtain ⟨happ, hp, hs, _⟩ := hsp
  obtain ⟨rfl, rfl⟩ := span_split_unique P happ hp hs hpre hstop
  rfl

def takeUntilByte (sep : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
      if b == sep then some ([], rest)
      else (takeUntilByte sep rest).map fun (pre, suf) => (b :: pre, suf)

theorem takeUntilByte_some {sep : UInt8} {bs pre suf : List UInt8}
    (h : takeUntilByte sep bs = some (pre, suf)) :
    pre ++ sep :: suf = bs ∧ (∀ x ∈ pre, x ≠ sep) ∧ suf.length < bs.length := by
  induction bs generalizing pre suf with
  | nil => simp [takeUntilByte] at h
  | cons b rest ih =>
      unfold takeUntilByte at h
      split at h
      · next hbeq =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb : b = sep := beq_iff_eq.mp hbeq
          subst hb
          exact ⟨rfl, by simp, by simp⟩
      · next hne =>
          cases hrec : takeUntilByte sep rest with
          | none => simp [hrec] at h
          | some pr =>
              rcases pr with ⟨p, s⟩
              simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨happ, hall, hlt⟩ := ih hrec
              refine ⟨by simp [happ], ?_, by simp; omega⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact beq_eq_false_iff_ne.mp (by cases h' : (x == sep) <;> simp_all)
              · exact hall x hx

theorem takeUntilByte_none {sep : UInt8} {bs : List UInt8}
    (h : takeUntilByte sep bs = none) : ∀ x ∈ bs, x ≠ sep := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
      unfold takeUntilByte at h
      split at h
      · cases h
      · next hne =>
          cases hrec : takeUntilByte sep rest with
          | none =>
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact beq_eq_false_iff_ne.mp (by cases h' : (x == sep) <;> simp_all)
              · exact ih hrec x hx
          | some pr => simp [hrec] at h

theorem takeUntilByte_eq_some_of_spec {sep : UInt8} {pre suf : List UInt8}
    (hpre : ∀ x ∈ pre, x ≠ sep) :
    takeUntilByte sep (pre ++ sep :: suf) = some (pre, suf) := by
  induction pre with
  | nil => simp [takeUntilByte]
  | cons b rest ih =>
      have hne : (b == sep) = false := beq_false_of_ne (hpre b List.mem_cons_self)
      simp only [List.cons_append, takeUntilByte, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun x hx => hpre x (List.mem_cons_of_mem _ hx))]
      rfl

theorem takeUntilByte_eq_none_of_spec {sep : UInt8} {bs : List UInt8}
    (h : ∀ x ∈ bs, x ≠ sep) :
    takeUntilByte sep bs = none := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      have hne : (b == sep) = false := beq_false_of_ne (h b List.mem_cons_self)
      simp only [takeUntilByte, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl

/-- Executable Stage 1 lexer (fuel-bounded by byte count). -/
def stage1LexLoop : Nat → List UInt8 → Option (List String)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, b :: rest =>
      if isBlankByte b then
        stage1LexLoop fuel rest
      else if b == 0x2D then
        match rest with
        | 0x2D :: r2 =>
            match takeUntilByte 0x0A r2 with
            | some (_, r3) => stage1LexLoop fuel r3
            | none => some []
        | _ => none
      else if isSingleDelimByte b then
        (stage1LexLoop fuel rest).map (bytesToRawString [b] :: ·)
      else if isIdentStartByte b then
        let (more, r2) := spanBytes isIdentRestByte rest
        (stage1LexLoop fuel r2).map (bytesToRawString (b :: more) :: ·)
      else if b == 0x30 then
        match rest with
        | c :: _ => if isIdentRestByte c then none else (stage1LexLoop fuel rest).map ("0" :: ·)
        | [] => some ["0"]
      else if isPosDigitByte b then
        let (more, r2) := spanBytes isDigitByte rest
        match r2 with
        | c :: _ => if isIdentRestByte c then none
                    else (stage1LexLoop fuel r2).map (bytesToRawString (b :: more) :: ·)
        | [] => some [bytesToRawString (b :: more)]
      else if b == 0x24 then
        match takeUntilByte 0x24 rest with
        | some (body, r2) =>
            (stage1LexLoop fuel r2).map (bytesToRawString (0x24 :: body ++ [0x24]) :: ·)
        | none => none
      else
        none

def stage1Lex? (bs : List UInt8) : Option (List String) :=
  stage1LexLoop bs.length bs

theorem stage1LexLoop_sound :
    ∀ fuel bs toks, stage1LexLoop fuel bs = some toks → LexesTo bs toks
  | 0, [], toks, h => by simp [stage1LexLoop] at h; subst h; exact .nil
  | 0, _ :: _, _, h => by simp [stage1LexLoop] at h
  | _ + 1, [], toks, h => by simp [stage1LexLoop] at h; subst h; exact .nil
  | fuel + 1, b :: rest, toks, h => by
      unfold stage1LexLoop at h
      split at h
      · next hb => exact .blank hb (stage1LexLoop_sound fuel rest toks h)
      · split at h
        · next hdash =>
            have hb : b = 0x2D := beq_iff_eq.mp hdash
            subst hb
            split at h
            · rename_i r2
              cases htu : takeUntilByte 0x0A r2 with
              | none =>
                  simp only [htu, Option.some.injEq] at h
                  subst h
                  exact .commentEof (takeUntilByte_none htu)
              | some pr =>
                  rcases pr with ⟨body, r3⟩
                  simp only [htu] at h
                  obtain ⟨happ, hbody, _⟩ := takeUntilByte_some htu
                  rw [← happ]
                  exact .commentNl hbody (stage1LexLoop_sound fuel r3 toks h)
            · cases h
        · split at h
          · next hd =>
              cases hrec : stage1LexLoop fuel rest with
              | none => simp [hrec] at h
              | some ts =>
                  simp only [hrec, Option.map_some, Option.some.injEq] at h
                  subst h
                  exact .delim hd (stage1LexLoop_sound fuel rest ts hrec)
          · split at h
            · next hid =>
                have hsp := spanBytes_spec isIdentRestByte rest
                generalize hspEq : spanBytes isIdentRestByte rest = pr at h hsp
                rcases pr with ⟨more, r2⟩
                obtain ⟨happ, hmore, hstop, _⟩ := hsp
                cases hrec : stage1LexLoop fuel r2 with
                | none => simp [hrec] at h
                | some ts =>
                    simp only [hrec, Option.map_some, Option.some.injEq] at h
                    subst h
                    rw [← happ]
                    exact .ident hid hmore hstop (stage1LexLoop_sound fuel r2 ts hrec)
            · split at h
              · next hz =>
                  have hb : b = 0x30 := beq_iff_eq.mp hz
                  subst hb
                  cases rest with
                  | nil =>
                      simp only [Option.some.injEq] at h
                      subst h
                      exact .numZero (fun _ _ heq => by cases heq) .nil
                  | cons c r2 =>
                      simp only at h
                      split at h
                      · cases h
                      · next hnc =>
                          have hcf : isIdentRestByte c = false := by
                            cases hc : isIdentRestByte c <;> simp_all
                          cases hrec : stage1LexLoop fuel (c :: r2) with
                          | none => simp [hrec] at h
                          | some ts =>
                              simp only [hrec, Option.map_some, Option.some.injEq] at h
                              subst h
                              exact .numZero (fun c' r' heq => by cases heq; exact hcf)
                                (stage1LexLoop_sound fuel (c :: r2) ts hrec)
              · split at h
                · next hp =>
                    have hsp := spanBytes_spec isDigitByte rest
                    generalize hspEq : spanBytes isDigitByte rest = pr at h hsp
                    rcases pr with ⟨more, r2⟩
                    obtain ⟨happ, hmore, _, _⟩ := hsp
                    cases r2 with
                    | nil =>
                        simp only [Option.some.injEq] at h
                        subst h
                        rw [← happ]
                        exact .numPos hp hmore (fun _ _ heq => by cases heq) .nil
                    | cons c r3 =>
                        simp only at h
                        split at h
                        · cases h
                        · next hnc =>
                            have hcf : isIdentRestByte c = false := by
                              cases hc : isIdentRestByte c <;> simp_all
                            cases hrec : stage1LexLoop fuel (c :: r3) with
                            | none => simp [hrec] at h
                            | some ts =>
                                simp only [hrec, Option.map_some, Option.some.injEq] at h
                                subst h
                                rw [← happ]
                                exact .numPos hp hmore
                                  (fun c' r' heq => by cases heq; exact hcf)
                                  (stage1LexLoop_sound fuel (c :: r3) ts hrec)
                · split at h
                  · next hdol =>
                      have hb : b = 0x24 := beq_iff_eq.mp hdol
                      subst hb
                      cases htu : takeUntilByte 0x24 rest with
                      | none => simp [htu] at h
                      | some pr =>
                          rcases pr with ⟨body, r2⟩
                          simp only [htu] at h
                          obtain ⟨happ, hbody, _⟩ := takeUntilByte_some htu
                          cases hrec : stage1LexLoop fuel r2 with
                          | none => simp [hrec] at h
                          | some ts =>
                              simp only [hrec, Option.map_some, Option.some.injEq] at h
                              subst h
                              rw [← happ]
                              exact .math hbody (stage1LexLoop_sound fuel r2 ts hrec)
                  · cases h

theorem stage1LexLoop_complete {bs : List UInt8} {toks : List String}
    (h : LexesTo bs toks) : ∀ fuel, bs.length ≤ fuel → stage1LexLoop fuel bs = some toks := by
  induction h with
  | nil =>
      intro fuel _
      cases fuel <;> rfl
  | @blank b rest toks hb _ ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          simp only [stage1LexLoop, hb, ↓reduceIte]
          exact ih fuel (by simp at hlen; omega)
  | @commentNl body rest toks hbody _ ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hb : isBlankByte 0x2D = false := by decide
          simp only [stage1LexLoop, hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          rw [takeUntilByte_eq_some_of_spec hbody]
          exact ih fuel (by simp at hlen; omega)
  | @commentEof body hbody =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hb : isBlankByte 0x2D = false := by decide
          simp only [stage1LexLoop, hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          rw [takeUntilByte_eq_none_of_spec hbody]
  | @delim b rest toks hb _ ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hd := (byte_class_disjoint b).2.1 hb
          have hbl : isBlankByte b = false := by
            cases h' : isBlankByte b with
            | false => rfl
            | true => rw [((byte_class_disjoint b).1 h').1] at hb; exact Bool.noConfusion hb
          have h2d : (b == 0x2D) = false := beq_false_of_ne hd.2.2.1
          simp only [stage1LexLoop, hbl, h2d, hb, Bool.false_eq_true, ↓reduceIte]
          rw [ih fuel (by simp at hlen; omega)]
          rfl
  | @ident b more rest toks hb hmore hstop _ ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hd := (byte_class_disjoint b).2.2.1 hb
          have hbl : isBlankByte b = false := by
            cases h' : isBlankByte b with
            | false => rfl
            | true => rw [((byte_class_disjoint b).1 h').2.1] at hb; exact Bool.noConfusion hb
          have h2d : (b == 0x2D) = false := beq_false_of_ne hd.2.1
          have hdl : isSingleDelimByte b = false := by
            cases h' : isSingleDelimByte b with
            | false => rfl
            | true => rw [((byte_class_disjoint b).2.1 h').1] at hb; exact Bool.noConfusion hb
          simp only [stage1LexLoop, hbl, h2d, hdl, hb, Bool.false_eq_true, ↓reduceIte]
          rw [spanBytes_eq_of_spec isIdentRestByte hmore hstop]
          simp only [ih fuel (by simp at hlen; omega), Option.map_some]
  | @numZero rest toks hstop hrest ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have h1 : isBlankByte 0x30 = false := by decide
          have h2 : ((0x30 : UInt8) == 0x2D) = false := by decide
          have h3 : isSingleDelimByte 0x30 = false := by decide
          have h4 : isIdentStartByte 0x30 = false := by decide
          simp only [stage1LexLoop, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          cases rest with
          | nil =>
              cases hrest
              rfl
          | cons c r2 =>
              have hc : isIdentRestByte c = false := hstop c r2 rfl
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              rw [ih fuel (by simp at hlen; omega)]
              rfl
  | @numPos b more rest toks hb hmore hstop hrest ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hd := (byte_class_disjoint b).2.2.2 hb
          have hbl : isBlankByte b = false := by
            cases h' : isBlankByte b with
            | false => rfl
            | true => rw [((byte_class_disjoint b).1 h').2.2.1] at hb; exact Bool.noConfusion hb
          have h2d : (b == 0x2D) = false := beq_false_of_ne hd.1
          have hdl : isSingleDelimByte b = false := by
            cases h' : isSingleDelimByte b with
            | false => rfl
            | true => rw [((byte_class_disjoint b).2.1 h').2.1] at hb; exact Bool.noConfusion hb
          have hid : isIdentStartByte b = false := by
            cases h' : isIdentStartByte b with
            | false => rfl
            | true => rw [((byte_class_disjoint b).2.2.1 h').1] at hb; exact Bool.noConfusion hb
          have h30 : (b == 0x30) = false := beq_false_of_ne hd.2.1
          have hstopDig : ∀ c r, rest = c :: r → isDigitByte c = false := by
            intro c r hr
            cases hd' : isDigitByte c with
            | false => rfl
            | true =>
                have hir := isDigitByte_implies_isIdentRest c hd'
                rw [hstop c r hr] at hir; exact Bool.noConfusion hir
          simp only [stage1LexLoop, hbl, h2d, hdl, hid, h30, hb, Bool.false_eq_true, ↓reduceIte]
          rw [spanBytes_eq_of_spec isDigitByte hmore hstopDig]
          cases rest with
          | nil =>
              cases hrest
              rfl
          | cons c r2 =>
              have hc : isIdentRestByte c = false := hstop c r2 rfl
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              rw [ih fuel (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)]
              rfl
  | @math body rest toks hbody _ ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have h1 : isBlankByte 0x24 = false := by decide
          have h2 : ((0x24 : UInt8) == 0x2D) = false := by decide
          have h3 : isSingleDelimByte 0x24 = false := by decide
          have h4 : isIdentStartByte 0x24 = false := by decide
          have h5 : ((0x24 : UInt8) == 0x30) = false := by decide
          have h6 : isPosDigitByte 0x24 = false := by decide
          simp only [stage1LexLoop, h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true]
          rw [takeUntilByte_eq_some_of_spec hbody]
          simp only [ih fuel (by simp only [List.length_cons, List.length_append] at hlen; omega),
            Option.map_some]

theorem stage1Lex?_sound {bs : List UInt8} {toks : List String}
    (h : stage1Lex? bs = some toks) : LexesTo bs toks :=
  stage1LexLoop_sound bs.length bs toks h

theorem stage1Lex?_complete {bs : List UInt8} {toks : List String}
    (h : LexesTo bs toks) : stage1Lex? bs = some toks :=
  stage1LexLoop_complete h bs.length (Nat.le_refl _)

theorem stage1Lex?_iff (bs : List UInt8) (toks : List String) :
    stage1Lex? bs = some toks ↔ LexesTo bs toks :=
  ⟨stage1Lex?_sound, stage1Lex?_complete⟩

/-! ## Section 3: Stage 1 Outer Grammar (`mm0Stage1Grammar`) over `MM0Syntax.module` -/

/-- Exact transparent listing of all 66 productions of `MM0Syntax.module`
(`SpecCorrespondence.rows`). Verified equal inside Lean's kernel below. -/
def expectedRows : List Prod :=
  -- TypeRows (8)
  [ { label := "ids_empty", lhs := "ids", rhs := [] },
    { label := "ids_more", lhs := "ids", rhs := [.tok "id_tok", .nt "ids"] },
    { label := "bids_empty", lhs := "bids", rhs := [] },
    { label := "bids_more", lhs := "bids", rhs := [.tok "id_tok", .nt "bids"] },
    { label := "bids_blank", lhs := "bids", rhs := [.lit "_", .nt "bids"] },
    { label := "typ_deps", lhs := "typ", rhs := [.tok "id_tok", .nt "ids"] },
    { label := "arrow_last", lhs := "arrow", rhs := [.nt "typ"] },
    { label := "arrow_more", lhs := "arrow", rhs := [.nt "typ", .lit ">", .nt "arrow"] },
  -- Binders (22)
    { label := "tbinder_bound", lhs := "tbinder", rhs := [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"] },
    { label := "tbinder_regular", lhs := "tbinder", rhs := [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"] },
    { label := "tbinders_empty", lhs := "tbinders", rhs := [] },
    { label := "tbinders_more", lhs := "tbinders", rhs := [.nt "tbinder", .nt "tbinders"] },
    { label := "fbinder_bound", lhs := "fbinder", rhs := [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"] },
    { label := "fbinder_regular", lhs := "fbinder", rhs := [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"] },
    { label := "fbinder_hyp", lhs := "fbinder", rhs := [.lit "(", .nt "bids", .lit ":", .tok "math_tok", .lit ")"] },
    { label := "fbinders_empty", lhs := "fbinders", rhs := [] },
    { label := "fbinders_more", lhs := "fbinders", rhs := [.nt "fbinder", .nt "fbinders"] },
    { label := "farrow_last", lhs := "farrow", rhs := [.tok "math_tok"] },
    { label := "farrow_type", lhs := "farrow", rhs := [.nt "typ", .lit ">", .nt "farrow"] },
    { label := "farrow_hyp", lhs := "farrow", rhs := [.tok "math_tok", .lit ">", .nt "farrow"] },
    { label := "dummy_dot", lhs := "dummy_id", rhs := [.lit ".", .tok "id_tok"] },
    { label := "dummy_plain", lhs := "dummy_id", rhs := [.tok "id_tok"] },
    { label := "dummy_blank", lhs := "dummy_id", rhs := [.lit "_"] },
    { label := "dummy_ids_empty", lhs := "dummy_ids", rhs := [] },
    { label := "dummy_ids_more", lhs := "dummy_ids", rhs := [.nt "dummy_id", .nt "dummy_ids"] },
    { label := "dbinder_bound", lhs := "dbinder", rhs := [.lit "{", .nt "dummy_ids", .lit ":", .nt "typ", .lit "}"] },
    { label := "dbinder_regular", lhs := "dbinder", rhs := [.lit "(", .nt "dummy_ids", .lit ":", .nt "typ", .lit ")"] },
    { label := "dbinders_empty", lhs := "dbinders", rhs := [] },
    { label := "dbinders_more", lhs := "dbinders", rhs := [.nt "dbinder", .nt "dbinders"] },
  -- Notations (15)
    { label := "prec_number", lhs := "prec", rhs := [.tok "num_tok"] },
    { label := "prec_zero", lhs := "prec", rhs := [.lit "0"] },
    { label := "prec_max", lhs := "prec", rhs := [.lit "max"] },
    { label := "prec_const_one", lhs := "prec_const", rhs := [.lit "(", .tok "math_tok", .lit ":", .nt "prec", .lit ")"] },
    { label := "nlit_const", lhs := "nlit", rhs := [.nt "prec_const"] },
    { label := "nlit_var", lhs := "nlit", rhs := [.tok "id_tok"] },
    { label := "nlits_empty", lhs := "nlits", rhs := [] },
    { label := "nlits_more", lhs := "nlits", rhs := [.nt "nlit", .nt "nlits"] },
    { label := "statement_delimiter_both", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .lit ";"] },
    { label := "statement_delimiter_lr", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"] },
    { label := "statement_prefix", lhs := "statement", rhs := [.lit "prefix", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
    { label := "statement_infixl", lhs := "statement", rhs := [.lit "infixl", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
    { label := "statement_infixr", lhs := "statement", rhs := [.lit "infixr", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
    { label := "statement_coercion", lhs := "statement", rhs := [.lit "coercion", .tok "id_tok", .lit ":", .tok "id_tok", .lit ">", .tok "id_tok", .lit ";"] },
    { label := "statement_notation", lhs := "statement", rhs := [.lit "notation", .tok "id_tok", .nt "tbinders", .lit ":", .nt "typ", .lit "=", .nt "prec_const", .nt "nlits", .lit ";"] },
  -- Statements (20)
    { label := "pure_no", lhs := "mod_pure", rhs := [] },
    { label := "pure_yes", lhs := "mod_pure", rhs := [.lit "pure"] },
    { label := "strict_no", lhs := "mod_strict", rhs := [] },
    { label := "strict_yes", lhs := "mod_strict", rhs := [.lit "strict"] },
    { label := "provable_no", lhs := "mod_provable", rhs := [] },
    { label := "provable_yes", lhs := "mod_provable", rhs := [.lit "provable"] },
    { label := "free_no", lhs := "mod_free", rhs := [] },
    { label := "free_yes", lhs := "mod_free", rhs := [.lit "free"] },
    { label := "statement_sort", lhs := "statement", rhs := [.nt "mod_pure", .nt "mod_strict", .nt "mod_provable", .nt "mod_free", .lit "sort", .tok "id_tok", .lit ";"] },
    { label := "statement_term", lhs := "statement", rhs := [.lit "term", .tok "id_tok", .nt "tbinders", .lit ":", .nt "arrow", .lit ";"] },
    { label := "statement_axiom", lhs := "statement", rhs := [.lit "axiom", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"] },
    { label := "statement_theorem", lhs := "statement", rhs := [.lit "theorem", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"] },
    { label := "statement_def_abstract", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"] },
    { label := "statement_def_value", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"] },
    { label := "io_item_id", lhs := "io_item", rhs := [.tok "id_tok"] },
    { label := "io_item_math", lhs := "io_item", rhs := [.tok "math_tok"] },
    { label := "io_items_empty", lhs := "io_items", rhs := [] },
    { label := "io_items_more", lhs := "io_items", rhs := [.nt "io_item", .nt "io_items"] },
    { label := "statement_input", lhs := "statement", rhs := [.lit "input", .tok "id_tok", .lit ":", .nt "io_items", .lit ";"] },
    { label := "statement_output", lhs := "statement", rhs := [.lit "output", .tok "id_tok", .lit ":", .nt "io_items", .lit ";"] },
  -- Files (2)
    { label := "file_empty", lhs := "mm0_file", rhs := [] },
    { label := "file_more", lhs := "mm0_file", rhs := [.nt "statement", .nt "mm0_file"] } ]

theorem specCorrespondence_rows_eq : SpecCorrespondence.rows = expectedRows := by
  decide +kernel

theorem specCorrespondence_tokenSorts_eq :
    SpecCorrespondence.tokenSorts = ["id_tok", "num_tok", "math_tok"] := by
  decide +kernel

def isAsciiIdentStart (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95

def isAsciiDigit (c : Char) : Bool :=
  let n := c.toNat
  48 ≤ n && n ≤ 57

def isAsciiPosDigit (c : Char) : Bool :=
  let n := c.toNat
  49 ≤ n && n ≤ 57

def isAsciiIdentRest (c : Char) : Bool :=
  isAsciiIdentStart c || isAsciiDigit c

def isIdTok (x : String) : Bool :=
  match x.toList with
  | [] => false
  | c :: cs => isAsciiIdentStart c && cs.all isAsciiIdentRest && x != "_"

def isNumTok (x : String) : Bool :=
  match x.toList with
  | [] => false
  | c :: cs => isAsciiPosDigit c && cs.all isAsciiDigit

/-- A Stage 1 math-string token `$ ... $` whose raw bytes satisfy Stage 0 validation
(valid RFC 3629 UTF-8, no NUL, no forbidden whitespace) and contain no interior `$`. -/
def isMathTokUtf8 (x : String) : Bool :=
  match x.toList with
  | [] => false
  | c :: cs =>
      c == '$' && cs.getLast? == some '$' &&
      cs.dropLast.all (fun ch => ch != '$' && ch.toNat < 256) &&
      specCheckBytes ((c :: cs).map fun ch => UInt8.ofNat ch.toNat)

/-- Token-sort membership for Stage 1 with full RFC 3629 UTF-8 support in math strings. -/
def inSortUtf8 (c x : String) : Bool :=
  if c == "id_tok" then isIdTok x
  else if c == "num_tok" then isNumTok x
  else if c == "math_tok" then isMathTokUtf8 x
  else false

/-- Stage 1 `.mm0` grammar: the exact 66 productions of `MM0Syntax.module` (`SpecCorrespondence.rows`)
with UTF-8-capable `math_tok`. -/
def mm0Stage1Grammar : Grammar :=
  { prods := SpecCorrespondence.rows,
    tokenSorts := SpecCorrespondence.tokenSorts,
    inSort := inSortUtf8 }

theorem mm0Stage1Grammar_wellFormed : WellFormed mm0Stage1Grammar :=
  SpecCorrespondence.wellFormed

theorem mm0Stage1Grammar_check_iff (t : Tree) (s : String) (toks : List String) :
    check mm0Stage1Grammar s toks t = true ↔ Derives mm0Stage1Grammar s toks t :=
  TreeCheck.check_iff mm0Stage1Grammar mm0Stage1Grammar_wellFormed t s toks

/-! ### Bridge to `SpecCorrespondence.setting.grammar` -/

private def expectedIdClass : TokenClass :=
  ⟨"id_tok",
   .union (.union (.range 65 90) (.range 97 122)) (.points [95]),
   .union (.union (.union (.range 65 90) (.range 97 122)) (.range 48 57)) (.points [95]),
   ["_"], none⟩

private def expectedNumClass : TokenClass :=
  ⟨"num_tok", .range 49 57, .range 48 57, [], none⟩

private def expectedMathClass : TokenClass :=
  ⟨"math_tok", .points [36],
   .minus (.union (.range 33 126) (.points [32, 10])) (.points [36]), [], some 36⟩

private theorem spec_profile_classes_eq :
    Spec.profile.classes = [expectedIdClass, expectedNumClass, expectedMathClass] := by
  decide +kernel

private theorem idFirst_eq (c : Char) :
    expectedIdClass.first.contains c.toNat = isAsciiIdentStart c := by
  by_cases h : c.toNat < 256
  · have hall : ∀ n ∈ List.range 256,
        expectedIdClass.first.contains n =
        ((65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95) := by decide +kernel
    exact hall c.toNat (List.mem_range.mpr h)
  · have hmem : ∀ n ∈ expectedIdClass.first.members, n < 256 := by decide +kernel
    have hfalse : expectedIdClass.first.contains c.toNat = false := by
      unfold ByteSet.contains
      cases hc : expectedIdClass.first.members.contains c.toNat with
      | false => rfl
      | true => exact absurd (hmem c.toNat (List.mem_of_elem_eq_true hc)) h
    rw [hfalse]
    simp only [isAsciiIdentStart, Bool.false_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, by omega⟩

private theorem idRest_eq (c : Char) :
    expectedIdClass.rest.contains c.toNat = isAsciiIdentRest c := by
  by_cases h : c.toNat < 256
  · have hall : ∀ n ∈ List.range 256,
        expectedIdClass.rest.contains n =
        (((65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95) || (48 ≤ n && n ≤ 57)) := by
      decide +kernel
    exact hall c.toNat (List.mem_range.mpr h)
  · have hmem : ∀ n ∈ expectedIdClass.rest.members, n < 256 := by decide +kernel
    have hfalse : expectedIdClass.rest.contains c.toNat = false := by
      unfold ByteSet.contains
      cases hc : expectedIdClass.rest.members.contains c.toNat with
      | false => rfl
      | true => exact absurd (hmem c.toNat (List.mem_of_elem_eq_true hc)) h
    rw [hfalse]
    simp only [isAsciiIdentRest, isAsciiIdentStart, isAsciiDigit, Bool.false_eq,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    exact ⟨⟨⟨Or.inr (by omega), Or.inr (by omega)⟩, by omega⟩, Or.inr (by omega)⟩

private theorem numFirst_eq (c : Char) :
    expectedNumClass.first.contains c.toNat = isAsciiPosDigit c := by
  by_cases h : c.toNat < 256
  · have hall : ∀ n ∈ List.range 256,
        expectedNumClass.first.contains n = (49 ≤ n && n ≤ 57) := by decide +kernel
    exact hall c.toNat (List.mem_range.mpr h)
  · have hmem : ∀ n ∈ expectedNumClass.first.members, n < 256 := by decide +kernel
    have hfalse : expectedNumClass.first.contains c.toNat = false := by
      unfold ByteSet.contains
      cases hc : expectedNumClass.first.members.contains c.toNat with
      | false => rfl
      | true => exact absurd (hmem c.toNat (List.mem_of_elem_eq_true hc)) h
    rw [hfalse]
    simp only [isAsciiPosDigit, Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inr (by omega)

private theorem numRest_eq (c : Char) :
    expectedNumClass.rest.contains c.toNat = isAsciiDigit c := by
  by_cases h : c.toNat < 256
  · have hall : ∀ n ∈ List.range 256,
        expectedNumClass.rest.contains n = (48 ≤ n && n ≤ 57) := by decide +kernel
    exact hall c.toNat (List.mem_range.mpr h)
  · have hmem : ∀ n ∈ expectedNumClass.rest.members, n < 256 := by decide +kernel
    have hfalse : expectedNumClass.rest.contains c.toNat = false := by
      unfold ByteSet.contains
      cases hc : expectedNumClass.rest.members.contains c.toNat with
      | false => rfl
      | true => exact absurd (hmem c.toNat (List.mem_of_elem_eq_true hc)) h
    rw [hfalse]
    simp only [isAsciiDigit, Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inr (by omega)

private theorem mathRest_implies_ascii (n : Nat) (h : expectedMathClass.rest.contains n = true) :
    n ≠ 36 ∧ n < 128 ∧ n ≠ 0 ∧ isForbiddenWs (UInt8.ofNat n) = false := by
  have hmem : ∀ k ∈ expectedMathClass.rest.members,
      k ≠ 36 ∧ k < 128 ∧ k ≠ 0 ∧ isForbiddenWs (UInt8.ofNat k) = false := by decide +kernel
  exact hmem n (List.mem_of_elem_eq_true h)

private theorem spec_classOf (c : String) :
    Spec.profile.classOf? c =
      if c == "id_tok" then some expectedIdClass
      else if c == "num_tok" then some expectedNumClass
      else if c == "math_tok" then some expectedMathClass
      else none := by
  unfold TokenProfileV2.Profile.classOf?
  rw [spec_profile_classes_eq]
  by_cases h1 : c = "id_tok"
  · subst h1; decide
  · by_cases h2 : c = "num_tok"
    · subst h2; decide
    · by_cases h3 : c = "math_tok"
      · subst h3; decide
      · have h1' : ("id_tok" == c) = false := beq_false_of_ne (Ne.symm h1)
        have h2' : ("num_tok" == c) = false := beq_false_of_ne (Ne.symm h2)
        have h3' : ("math_tok" == c) = false := beq_false_of_ne (Ne.symm h3)
        simp [expectedIdClass, expectedNumClass, expectedMathClass, h1, h2, h3, h1', h2', h3']

private theorem char_eq_of_toNat_eq {a b : Char} (h : a.toNat = b.toNat) : a = b :=
  Char.ext (UInt32.toNat_inj.mp h)

private theorem codes_eq_underscore (x : String) :
    (codes x == codes "_") = (x == "_") := by
  cases h : (x == "_") with
  | true =>
      have hx : x = "_" := beq_iff_eq.mp h
      subst hx; simp
  | false =>
      have hx : x ≠ "_" := beq_eq_false_iff_ne.mp h
      apply beq_false_of_ne
      intro hc
      apply hx
      have hlist : x.toList = "_".toList := by
        unfold codes at hc
        exact List.map_injective_iff.mpr (fun _ _ hab => char_eq_of_toNat_eq hab) hc
      exact String.ext hlist

theorem specCorrespondence_inSort_implies_utf8 (c x : String)
    (h : SpecCorrespondence.inSort c x = true) : inSortUtf8 c x = true := by
  unfold SpecCorrespondence.inSort TokenProfileV2.Profile.tokenHasSort at h
  rw [spec_classOf] at h
  unfold inSortUtf8
  by_cases hc1 : c = "id_tok"
  · subst hc1
    simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
    unfold TokenClass.has at h
    cases hxl : x.toList with
    | nil => simp [codes, hxl] at h
    | cons ch cs =>
        simp only [codes, hxl, List.map_cons, expectedIdClass, List.map_nil,
          List.contains_cons, List.contains_nil, Bool.or_false, List.all_map,
          Bool.and_eq_true, Bool.not_eq_true'] at h
        have h1 : isAsciiIdentStart ch = true := by rw [← idFirst_eq]; exact h.1.1
        have h2 : cs.all isAsciiIdentRest = true := by
          rw [List.all_eq_true]
          intro ch' hch'
          rw [← idRest_eq]
          exact List.all_eq_true.mp h.2 ch' hch'
        have h3 : (x != "_") = true := by
          have hu : (codes x == codes "_") = false := by
            have hne := h.1.2
            have hcodes : codes x = ch.toNat :: cs.map Char.toNat := by simp [codes, hxl]
            rw [← hcodes] at hne
            cases hcmp : (codes x == codes "_") with
            | false => rfl
            | true =>
                have heq : codes x = codes "_" := beq_iff_eq.mp hcmp
                rw [heq] at hne
                simp [codes] at hne
          rw [codes_eq_underscore] at hu
          simp [bne, hu]
        simp [isIdTok, hxl, h1, h2, h3]
  · by_cases hc2 : c = "num_tok"
    · subst hc2
      simp only [show ("num_tok" == "id_tok") = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      unfold TokenClass.has at h
      cases hxl : x.toList with
      | nil => simp [codes, hxl] at h
      | cons ch cs =>
          simp only [codes, hxl, List.map_cons, expectedNumClass, List.map_nil,
            List.contains_nil, Bool.not_false, Bool.and_true, List.all_map,
            Bool.and_eq_true] at h
          have h1 : isAsciiPosDigit ch = true := by rw [← numFirst_eq]; exact h.1
          have h2 : cs.all isAsciiDigit = true := by
            rw [List.all_eq_true]
            intro ch' hch'
            rw [← numRest_eq]
            exact List.all_eq_true.mp h.2 ch' hch'
          simp [isNumTok, hxl, h1, h2]
    · by_cases hc3 : c = "math_tok"
      · subst hc3
        simp only [show ("math_tok" == "id_tok") = false by decide,
          show ("math_tok" == "num_tok") = false by decide, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte] at h ⊢
        unfold TokenClass.has at h
        cases hxl : x.toList with
        | nil => simp [codes, hxl] at h
        | cons ch cs =>
            simp only [codes, hxl, List.map_cons, expectedMathClass, List.map_nil,
              List.contains_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true] at h
            have hch : ch = '$' := by
              have hpt : expectedMathClass.first.contains ch.toNat = true := h.1
              have : ch.toNat = 36 := by
                simp [expectedMathClass, ByteSet.contains, ByteSet.members] at hpt
                exact hpt
              exact char_eq_of_toNat_eq this
            have hlast_nat : (cs.map Char.toNat).getLast? = some 36 := beq_iff_eq.mp h.2.1
            have hlast : cs.getLast? = some '$' := by
              cases hcl : cs.getLast? with
              | none =>
                  have : cs = [] := List.getLast?_eq_none_iff.mp hcl
                  subst this; simp at hlast_nat
              | some lastc =>
                  have hmap : (cs.map Char.toNat).getLast? = some lastc.toNat := by
                    rw [List.getLast?_map, hcl]; rfl
                  rw [hmap] at hlast_nat
                  simp only [Option.some.injEq] at hlast_nat
                  have : lastc = '$' := char_eq_of_toNat_eq hlast_nat
                  simp [this]
            have hdrop : cs.dropLast.all (fun ch' => ch' != '$' && ch'.toNat < 256) = true := by
              rw [List.all_eq_true]
              intro ch' hch'
              have hin : ch'.toNat ∈ (cs.map Char.toNat).dropLast := by
                rw [← List.map_dropLast]
                exact List.mem_map_of_mem hch'
              have hrest := List.all_eq_true.mp h.2.2 ch'.toNat hin
              obtain ⟨hne36, hlt128, _, _⟩ := mathRest_implies_ascii ch'.toNat hrest
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
              refine ⟨fun heq => hne36 (by subst heq; rfl), by omega⟩
            have hall_ascii : ∀ ch' ∈ ch :: cs,
                ch'.toNat < 128 ∧ ch'.toNat ≠ 0 ∧ isForbiddenWs (UInt8.ofNat ch'.toNat) = false := by
              intro ch' hch'
              rcases List.mem_cons.mp hch' with rfl | hch'
              · subst hch; decide
              · cases hcs : cs with
                | nil => simp [hcs] at hch'
                | cons _ _ =>
                    have hsplit : cs = cs.dropLast ++ ['$'] := by
                      have hne : cs ≠ [] := by simp [hcs]
                      have hl : cs.getLast hne = '$' := by
                        have := List.getLast?_eq_some_getLast hne
                        rw [hlast] at this; exact Option.some.inj this.symm
                      rw [← hl]
                      exact (List.dropLast_append_getLast hne).symm
                    rw [hsplit] at hch'
                    rcases List.mem_append.mp hch' with hmid | htail
                    · have hin : ch'.toNat ∈ (cs.map Char.toNat).dropLast := by
                        rw [← List.map_dropLast]
                        exact List.mem_map_of_mem hmid
                      have hrest := List.all_eq_true.mp h.2.2 ch'.toNat hin
                      obtain ⟨_, hlt128, hne0, hws⟩ := mathRest_implies_ascii ch'.toNat hrest
                      exact ⟨hlt128, hne0, hws⟩
                    · simp only [List.mem_singleton] at htail
                      subst htail; decide
            have hbytes : specCheckBytes ((ch :: cs).map fun ch' => UInt8.ofNat ch'.toNat) = true := by
              rw [specCheckBytes_iff]
              suffices ∀ l : List Char,
                  (∀ ch' ∈ l, ch'.toNat < 128 ∧ ch'.toNat ≠ 0 ∧
                    isForbiddenWs (UInt8.ofNat ch'.toNat) = false) →
                  ValidUtf8 (l.map fun ch' => UInt8.ofNat ch'.toNat) ∧
                  ∀ b ∈ l.map (fun ch' => UInt8.ofNat ch'.toNat), b ≠ 0 ∧ isForbiddenWs b = false from
                this (ch :: cs) hall_ascii
              intro l hl
              induction l with
              | nil => exact ⟨.nil, by simp⟩
              | cons a as ihl =>
                  obtain ⟨hlt, hne0, hws⟩ := hl a List.mem_cons_self
                  obtain ⟨hu, hw⟩ := ihl (fun y hy => hl y (List.mem_cons_of_mem _ hy))
                  have hmod : (UInt8.ofNat a.toNat).toNat = a.toNat % 256 := rfl
                  have hlt8 : UInt8.ofNat a.toNat < 0x80 :=
                    UInt8.lt_iff_toNat_lt.mpr (by rw [hmod]; change a.toNat % 256 < 128; omega)
                  have hne8 : UInt8.ofNat a.toNat ≠ 0 := by
                    intro heq
                    have h0 : (UInt8.ofNat a.toNat).toNat = 0 := by rw [heq]; rfl
                    rw [hmod] at h0; omega
                  refine ⟨.ascii hlt8 hu, ?_⟩
                  intro b hb
                  rcases List.mem_cons.mp hb with rfl | hb
                  · exact ⟨hne8, hws⟩
                  · exact hw b hb
            rw [hch] at hbytes
            simpa [isMathTokUtf8, hxl, hch, hlast, hdrop] using hbytes
      · simp only [beq_false_of_ne hc1, beq_false_of_ne hc2, beq_false_of_ne hc3,
          Bool.false_eq_true, ↓reduceIte] at h

mutual
/-- Monotonicity of `TreeCheck.Derives` when widening `inSort`. -/
theorem derives_mono {prods : List Prod} {ts : List String} {in1 in2 : String → String → Bool}
    (hsub : ∀ c x, in1 c x = true → in2 c x = true) :
    ∀ {s toks t}, Derives ⟨prods, ts, in1⟩ s toks t → Derives ⟨prods, ts, in2⟩ s toks t
  | _, _, _, .node p hp toks kids items =>
      @Derives.node ⟨prods, ts, in2⟩ p hp toks kids (derivesItems_mono hsub items)
  | _, _, _, .leaf c x hc hx =>
      .leaf c x hc (hsub c x hx)

theorem derivesItems_mono {prods : List Prod} {ts : List String} {in1 in2 : String → String → Bool}
    (hsub : ∀ c x, in1 c x = true → in2 c x = true) :
    ∀ {rhs toks kids}, DerivesItems ⟨prods, ts, in1⟩ rhs toks kids →
      DerivesItems ⟨prods, ts, in2⟩ rhs toks kids
  | _, _, _, .nil => .nil
  | _, _, _, .lit s h => .lit s (derivesItems_mono hsub h)
  | _, _, _, .tok c x hc hx h => .tok c x hc (hsub c x hx) (derivesItems_mono hsub h)
  | _, _, _, .nt n h1 h2 => .nt n (derives_mono hsub h1) (derivesItems_mono hsub h2)
end

/-- Every derivation of `SpecCorrespondence.setting.grammar` is a derivation of `mm0Stage1Grammar`. -/
theorem specCorrespondence_derives_to_stage1 {s : String} {toks : List String} {t : Tree}
    (h : Derives SpecCorrespondence.setting.grammar s toks t) :
    Derives mm0Stage1Grammar s toks t :=
  derives_mono specCorrespondence_inSort_implies_utf8 h

/-! ## Section 4: Stage 1 Unambiguity Across All 66 Productions of `MM0Syntax.module` -/

private theorem idTok_not_mathTok (x : String) (h : isIdTok x = true) : isMathTokUtf8 x = false := by
  unfold isIdTok at h
  cases hxl : x.toList with
  | nil => simp [hxl] at h
  | cons c cs =>
      simp only [hxl, Bool.and_eq_true] at h
      have hc : c ≠ '$' := by
        intro heq; subst heq
        exact absurd h.1.1 (by decide)
      simp [isMathTokUtf8, hxl, beq_false_of_ne hc]

private theorem idTok_false_of_punct :
    isIdTok ":" = false ∧ isIdTok ";" = false ∧ isIdTok "(" = false ∧ isIdTok ")" = false ∧
    isIdTok "{" = false ∧ isIdTok "}" = false ∧ isIdTok ">" = false ∧ isIdTok "=" = false ∧
    isIdTok "." = false ∧ isIdTok "_" = false ∧ isIdTok "0" = false := by
  decide

private theorem numTok_false_of_zero_max :
    isNumTok "0" = false ∧ isNumTok "max" = false := by
  decide

private theorem mathTok_false_of_punct :
    isMathTokUtf8 ";" = false ∧ isMathTokUtf8 ":" = false ∧ isMathTokUtf8 ">" = false ∧
    isMathTokUtf8 ")" = false := by
  decide

private theorem prodOf_mem_expected {p : Prod}
    (hp : mm0Stage1Grammar.prodOf? p.label = some p) : p ∈ expectedRows := by
  unfold Grammar.prodOf? at hp
  change (match SpecCorrespondence.rows.filter (·.label == p.label) with
          | [q] => some q | _ => none) = some p at hp
  rw [specCorrespondence_rows_eq] at hp
  cases hf : expectedRows.filter (·.label == p.label) with
  | nil => rw [hf] at hp; cases hp
  | cons q rest =>
      cases rest with
      | nil =>
          rw [hf] at hp
          simp only [Option.some.injEq] at hp
          subst hp
          have hmem : q ∈ expectedRows.filter (·.label == q.label) := by
            rw [hf]; exact List.mem_singleton_self _
          exact (List.mem_filter.mp hmem).1
      | cons _ _ => rw [hf] at hp; cases hp

/-- Productions of `MM0Syntax.module` whose left-hand side is `lhs`. -/
def prodsOfLhs (lhs : String) : List Prod :=
  expectedRows.filter (fun p => p.lhs == lhs)

private theorem mem_prodsOfLhs {p : Prod} {s : String}
    (hp : mm0Stage1Grammar.prodOf? p.label = some p) (hl : p.lhs = s) :
    p ∈ prodsOfLhs s := by
  simp only [prodsOfLhs, List.mem_filter, beq_iff_eq]
  exact ⟨prodOf_mem_expected hp, hl⟩

private theorem tokenSorts_mem_iff (s : String) :
    mm0Stage1Grammar.tokenSorts.contains s = true ↔
      s = "id_tok" ∨ s = "num_tok" ∨ s = "math_tok" := by
  change SpecCorrespondence.tokenSorts.contains s = true ↔ _
  rw [specCorrespondence_tokenSorts_eq]
  simp

private theorem not_tokenSort_of_phrase {p : Prod} (hp : p ∈ expectedRows) :
    mm0Stage1Grammar.tokenSorts.contains p.lhs = false := by
  have hall : ∀ q ∈ expectedRows,
      (["id_tok", "num_tok", "math_tok"] : List String).contains q.lhs = false := by
    decide +kernel
  change SpecCorrespondence.tokenSorts.contains p.lhs = false
  rw [specCorrespondence_tokenSorts_eq]
  exact hall p hp

private theorem derives_node_cases {s : String} {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar s toks t)
    (hnt : (["id_tok", "num_tok", "math_tok"] : List String).contains s = false) :
    ∃ p kids, p ∈ prodsOfLhs s ∧ t = .node p.label kids ∧
      DerivesItems mm0Stage1Grammar p.rhs toks kids := by
  cases h with
  | leaf _ _ hc =>
      change SpecCorrespondence.tokenSorts.contains s = true at hc
      rw [specCorrespondence_tokenSorts_eq] at hc
      rw [hc] at hnt; exact Bool.noConfusion hnt
  | node p hp _ kids items =>
      exact ⟨p, kids, mem_prodsOfLhs hp rfl, rfl, items⟩

/-- Inversion lemmas for `DerivesItems` on concrete production right-hand sides. -/
private theorem di_nil {toks : List String} {kids : List Tree}
    (h : DerivesItems mm0Stage1Grammar [] toks kids) : toks = [] ∧ kids = [] := by
  cases h; exact ⟨rfl, rfl⟩

private theorem di_lit {s : String} {rest : List Sym} {toks : List String} {kids : List Tree}
    (h : DerivesItems mm0Stage1Grammar (.lit s :: rest) toks kids) :
    ∃ toks', toks = s :: toks' ∧ DerivesItems mm0Stage1Grammar rest toks' kids := by
  cases h with | lit _ hr => exact ⟨_, rfl, hr⟩

private theorem di_tok {c : String} {rest : List Sym} {toks : List String} {kids : List Tree}
    (h : DerivesItems mm0Stage1Grammar (.tok c :: rest) toks kids) :
    ∃ x toks' kids', toks = x :: toks' ∧ kids = .leaf c x :: kids' ∧
      inSortUtf8 c x = true ∧ DerivesItems mm0Stage1Grammar rest toks' kids' := by
  cases h with | tok _ x _ hx hr => exact ⟨x, _, _, rfl, rfl, hx, hr⟩

private theorem di_nt {n : String} {rest : List Sym} {toks : List String} {kids : List Tree}
    (h : DerivesItems mm0Stage1Grammar (.nt n :: rest) toks kids) :
    ∃ sub toks' t kids', toks = sub ++ toks' ∧ kids = t :: kids' ∧
      Derives mm0Stage1Grammar n sub t ∧ DerivesItems mm0Stage1Grammar rest toks' kids' := by
  cases h with | nt _ hs hr => exact ⟨_, _, _, _, rfl, rfl, hs, hr⟩

/-- `FOLLOW` guard for every phrase sort of `MM0Syntax.module`, certifying deterministic
prefix-uniqueness for every production of the grammar. -/
def FollowOk (s : String) (next : Option String) : Prop :=
  match s with
  | "mm0_file"     => next = none
  | "ids"          => ∀ x, next = some x → isIdTok x = false
  | "typ"          => ∀ x, next = some x → isIdTok x = false
  | "bids"         => next = some ":"
  | "dummy_ids"    => next = some ":"
  | "tbinders"     => next = some ":"
  | "fbinders"     => next = some ":"
  | "dbinders"     => next = some ":"
  | "arrow"        => next = some ";" ∨ next = some "="
  | "farrow"       => next = some ";"
  | "nlits"        => next = some ";"
  | "io_items"     => next = some ";"
  | "mod_pure"     => next = some "strict" ∨ next = some "provable" ∨ next = some "free" ∨ next = some "sort"
  | "mod_strict"   => next = some "provable" ∨ next = some "free" ∨ next = some "sort"
  | "mod_provable" => next = some "free" ∨ next = some "sort"
  | "mod_free"     => next = some "sort"
  | _              => True

private theorem mod_pure_cases {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "mod_pure" toks t) :
    (toks = [] ∧ t = .node "pure_no" []) ∨ (toks = ["pure"] ∧ t = .node "pure_yes" []) := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "mod_pure" =
    [{ label := "pure_no", lhs := "mod_pure", rhs := [] },
     { label := "pure_yes", lhs := "mod_pure", rhs := [.lit "pure"] }] by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := di_nil items; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨_, rfl, hi⟩ := di_lit items; obtain ⟨rfl, rfl⟩ := di_nil hi; exact Or.inr ⟨rfl, rfl⟩

private theorem mod_strict_cases {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "mod_strict" toks t) :
    (toks = [] ∧ t = .node "strict_no" []) ∨ (toks = ["strict"] ∧ t = .node "strict_yes" []) := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "mod_strict" =
    [{ label := "strict_no", lhs := "mod_strict", rhs := [] },
     { label := "strict_yes", lhs := "mod_strict", rhs := [.lit "strict"] }] by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := di_nil items; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨_, rfl, hi⟩ := di_lit items; obtain ⟨rfl, rfl⟩ := di_nil hi; exact Or.inr ⟨rfl, rfl⟩

private theorem mod_provable_cases {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "mod_provable" toks t) :
    (toks = [] ∧ t = .node "provable_no" []) ∨ (toks = ["provable"] ∧ t = .node "provable_yes" []) := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "mod_provable" =
    [{ label := "provable_no", lhs := "mod_provable", rhs := [] },
     { label := "provable_yes", lhs := "mod_provable", rhs := [.lit "provable"] }] by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := di_nil items; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨_, rfl, hi⟩ := di_lit items; obtain ⟨rfl, rfl⟩ := di_nil hi; exact Or.inr ⟨rfl, rfl⟩

private theorem mod_free_cases {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "mod_free" toks t) :
    (toks = [] ∧ t = .node "free_no" []) ∨ (toks = ["free"] ∧ t = .node "free_yes" []) := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "mod_free" =
    [{ label := "free_no", lhs := "mod_free", rhs := [] },
     { label := "free_yes", lhs := "mod_free", rhs := [.lit "free"] }] by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := di_nil items; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨_, rfl, hi⟩ := di_lit items; obtain ⟨rfl, rfl⟩ := di_nil hi; exact Or.inr ⟨rfl, rfl⟩

private theorem first_tok_typ {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "typ" toks t) :
    ∃ x rest, toks = x :: rest ∧ isIdTok x = true := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "typ" =
    [{ label := "typ_deps", lhs := "typ", rhs := [.tok "id_tok", .nt "ids"] }] by decide] at hp
  simp only [List.mem_singleton] at hp; subst hp
  obtain ⟨x, rest, _, rfl, _, hx, _⟩ := di_tok items
  exact ⟨x, rest, rfl, by simpa [inSortUtf8] using hx⟩

private theorem first_tok_tbinder {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "tbinder" toks t) :
    ∃ x rest, toks = x :: rest ∧ (x = "{" ∨ x = "(") := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "tbinder" =
    [{ label := "tbinder_bound", lhs := "tbinder", rhs := [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"] },
     { label := "tbinder_regular", lhs := "tbinder", rhs := [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"] }]
    by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    (obtain ⟨rest, rfl, _⟩ := di_lit items; exact ⟨_, rest, rfl, by simp⟩)

private theorem first_tok_fbinder {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "fbinder" toks t) :
    ∃ x rest, toks = x :: rest ∧ (x = "{" ∨ x = "(") := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "fbinder" =
    [{ label := "fbinder_bound", lhs := "fbinder", rhs := [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"] },
     { label := "fbinder_regular", lhs := "fbinder", rhs := [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"] },
     { label := "fbinder_hyp", lhs := "fbinder", rhs := [.lit "(", .nt "bids", .lit ":", .tok "math_tok", .lit ")"] }]
    by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    (obtain ⟨rest, rfl, _⟩ := di_lit items; exact ⟨_, rest, rfl, by simp⟩)

private theorem first_tok_dbinder {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "dbinder" toks t) :
    ∃ x rest, toks = x :: rest ∧ (x = "{" ∨ x = "(") := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "dbinder" =
    [{ label := "dbinder_bound", lhs := "dbinder", rhs := [.lit "{", .nt "dummy_ids", .lit ":", .nt "typ", .lit "}"] },
     { label := "dbinder_regular", lhs := "dbinder", rhs := [.lit "(", .nt "dummy_ids", .lit ":", .nt "typ", .lit ")"] }]
    by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    (obtain ⟨rest, rfl, _⟩ := di_lit items; exact ⟨_, rest, rfl, by simp⟩)

private theorem first_tok_dummy_id {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "dummy_id" toks t) :
    ∃ x rest, toks = x :: rest ∧ (x = "." ∨ x = "_" ∨ isIdTok x = true) := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "dummy_id" =
    [{ label := "dummy_dot", lhs := "dummy_id", rhs := [.lit ".", .tok "id_tok"] },
     { label := "dummy_plain", lhs := "dummy_id", rhs := [.tok "id_tok"] },
     { label := "dummy_blank", lhs := "dummy_id", rhs := [.lit "_"] }] by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨rest, rfl, _⟩ := di_lit items; exact ⟨".", rest, rfl, Or.inl rfl⟩
  · obtain ⟨x, rest, _, rfl, _, hx, _⟩ := di_tok items
    exact ⟨x, rest, rfl, Or.inr (Or.inr (by simpa [inSortUtf8] using hx))⟩
  · obtain ⟨rest, rfl, _⟩ := di_lit items; exact ⟨"_", rest, rfl, Or.inr (Or.inl rfl)⟩

private theorem first_tok_prec_const {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "prec_const" toks t) :
    ∃ rest, toks = "(" :: rest := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "prec_const" =
    [{ label := "prec_const_one", lhs := "prec_const", rhs := [.lit "(", .tok "math_tok", .lit ":", .nt "prec", .lit ")"] }]
    by decide] at hp
  simp only [List.mem_singleton] at hp; subst hp
  obtain ⟨rest, rfl, _⟩ := di_lit items; exact ⟨rest, rfl⟩

private theorem first_tok_nlit {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "nlit" toks t) :
    ∃ x rest, toks = x :: rest ∧ (x = "(" ∨ isIdTok x = true) := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "nlit" =
    [{ label := "nlit_const", lhs := "nlit", rhs := [.nt "prec_const"] },
     { label := "nlit_var", lhs := "nlit", rhs := [.tok "id_tok"] }] by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨sub, rest, _, _, rfl, _, hpc, _⟩ := di_nt items
    obtain ⟨tail, rfl⟩ := first_tok_prec_const hpc
    exact ⟨"(", tail ++ rest, rfl, Or.inl rfl⟩
  · obtain ⟨x, rest, _, rfl, _, hx, _⟩ := di_tok items
    exact ⟨x, rest, rfl, Or.inr (by simpa [inSortUtf8] using hx)⟩

private theorem first_tok_io_item {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "io_item" toks t) :
    ∃ x rest, toks = x :: rest ∧ (isIdTok x = true ∨ isMathTokUtf8 x = true) := by
  obtain ⟨p, kids, hp, rfl, items⟩ := derives_node_cases h (by decide)
  rw [show prodsOfLhs "io_item" =
    [{ label := "io_item_id", lhs := "io_item", rhs := [.tok "id_tok"] },
     { label := "io_item_math", lhs := "io_item", rhs := [.tok "math_tok"] }] by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨x, rest, _, rfl, _, hx, _⟩ := di_tok items
    exact ⟨x, rest, rfl, Or.inl (by simpa [inSortUtf8] using hx)⟩
  · obtain ⟨x, rest, _, rfl, _, hx, _⟩ := di_tok items
    exact ⟨x, rest, rfl, Or.inr (by simpa [inSortUtf8] using hx)⟩

private theorem first_tok_sort_mods {p1 p2 p3 p4 rest : List String} {t1 t2 t3 t4 : Tree}
    (h1 : Derives mm0Stage1Grammar "mod_pure" p1 t1)
    (h2 : Derives mm0Stage1Grammar "mod_strict" p2 t2)
    (h3 : Derives mm0Stage1Grammar "mod_provable" p3 t3)
    (h4 : Derives mm0Stage1Grammar "mod_free" p4 t4) :
    ∃ x tail, p1 ++ (p2 ++ (p3 ++ (p4 ++ "sort" :: rest))) = x :: tail ∧
      (x = "pure" ∨ x = "strict" ∨ x = "provable" ∨ x = "free" ∨ x = "sort") := by
  rcases mod_pure_cases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases mod_strict_cases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases mod_provable_cases h3 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases mod_free_cases h4 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ⟨"sort", rest, rfl, by simp⟩
        · exact ⟨"free", "sort" :: rest, rfl, by simp⟩
      · exact ⟨"provable", p4 ++ "sort" :: rest, rfl, by simp⟩
    · exact ⟨"strict", p3 ++ (p4 ++ "sort" :: rest), rfl, by simp⟩
  · exact ⟨"pure", p2 ++ (p3 ++ (p4 ++ "sort" :: rest)), rfl, by simp⟩

/-- Keyword-group tag for the 15 `statement` productions: all distinct keywords map to distinct
tags, collapsing the 15×15 statement pair matrix to 15 diagonal + 4 off-diagonal cases. -/
private def stmtHeadGroup : String → Nat
  | "statement_delimiter_both" | "statement_delimiter_lr" => 0
  | "statement_prefix" => 1
  | "statement_infixl" => 2
  | "statement_infixr" => 3
  | "statement_coercion" => 4
  | "statement_notation" => 5
  | "statement_sort" => 6
  | "statement_term" => 7
  | "statement_axiom" => 8
  | "statement_theorem" => 9
  | "statement_def_abstract" | "statement_def_value" => 10
  | "statement_input" => 11
  | "statement_output" => 12
  | _ => 99

private def tokHeadGroup : String → Nat
  | "delimiter" => 0
  | "prefix" => 1
  | "infixl" => 2
  | "infixr" => 3
  | "coercion" => 4
  | "notation" => 5
  | "pure" | "strict" | "provable" | "free" | "sort" => 6
  | "term" => 7
  | "axiom" => 8
  | "theorem" => 9
  | "def" => 10
  | "input" => 11
  | "output" => 12
  | _ => 98

private theorem statement_first_tok {p : Prod} {toks : List String} {kids : List Tree}
    (hp : p ∈ prodsOfLhs "statement")
    (items : DerivesItems mm0Stage1Grammar p.rhs toks kids) :
    ∃ x tail, toks = x :: tail ∧ tokHeadGroup x = stmtHeadGroup p.label := by
  rw [show prodsOfLhs "statement" =
    [ { label := "statement_delimiter_both", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .lit ";"] },
      { label := "statement_delimiter_lr", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"] },
      { label := "statement_prefix", lhs := "statement", rhs := [.lit "prefix", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
      { label := "statement_infixl", lhs := "statement", rhs := [.lit "infixl", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
      { label := "statement_infixr", lhs := "statement", rhs := [.lit "infixr", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
      { label := "statement_coercion", lhs := "statement", rhs := [.lit "coercion", .tok "id_tok", .lit ":", .tok "id_tok", .lit ">", .tok "id_tok", .lit ";"] },
      { label := "statement_notation", lhs := "statement", rhs := [.lit "notation", .tok "id_tok", .nt "tbinders", .lit ":", .nt "typ", .lit "=", .nt "prec_const", .nt "nlits", .lit ";"] },
      { label := "statement_sort", lhs := "statement", rhs := [.nt "mod_pure", .nt "mod_strict", .nt "mod_provable", .nt "mod_free", .lit "sort", .tok "id_tok", .lit ";"] },
      { label := "statement_term", lhs := "statement", rhs := [.lit "term", .tok "id_tok", .nt "tbinders", .lit ":", .nt "arrow", .lit ";"] },
      { label := "statement_axiom", lhs := "statement", rhs := [.lit "axiom", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"] },
      { label := "statement_theorem", lhs := "statement", rhs := [.lit "theorem", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"] },
      { label := "statement_def_abstract", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"] },
      { label := "statement_def_value", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"] },
      { label := "statement_input", lhs := "statement", rhs := [.lit "input", .tok "id_tok", .lit ":", .nt "io_items", .lit ";"] },
      { label := "statement_output", lhs := "statement", rhs := [.lit "output", .tok "id_tok", .lit ":", .nt "io_items", .lit ";"] } ]
    by decide] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (obtain ⟨tail, rfl, _⟩ := di_lit items; exact ⟨_, tail, rfl, rfl⟩)
    | (obtain ⟨s1, _, _, _, rfl, _, h1, i1⟩ := di_nt items
       obtain ⟨s2, _, _, _, rfl, _, h2, i2⟩ := di_nt i1
       obtain ⟨s3, _, _, _, rfl, _, h3, i3⟩ := di_nt i2
       obtain ⟨s4, _, _, _, rfl, _, h4, i4⟩ := di_nt i3
       obtain ⟨r5, rfl, _⟩ := di_lit i4
       obtain ⟨x, tail, hft, hx⟩ := first_tok_sort_mods h1 h2 h3 h4
       refine ⟨x, tail, hft, ?_⟩
       rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)

private theorem statement_nonempty {toks : List String} {t : Tree}
    (h : Derives mm0Stage1Grammar "statement" toks t) : toks ≠ [] := by
  obtain ⟨p, kids, hp, _, items⟩ := derives_node_cases h (by decide)
  obtain ⟨_, _, rfl, _⟩ := statement_first_tok hp items
  exact List.cons_ne_nil _ _

private theorem statement_same_group_cases {p1 p2 : Prod}
    (hp1 : p1 ∈ prodsOfLhs "statement") (hp2 : p2 ∈ prodsOfLhs "statement")
    (hgrp : stmtHeadGroup p1.label = stmtHeadGroup p2.label) :
    p1 = p2 ∨
    (p1.label = "statement_delimiter_both" ∧ p2.label = "statement_delimiter_lr") ∨
    (p1.label = "statement_delimiter_lr" ∧ p2.label = "statement_delimiter_both") ∨
    (p1.label = "statement_def_abstract" ∧ p2.label = "statement_def_value") ∨
    (p1.label = "statement_def_value" ∧ p2.label = "statement_def_abstract") := by
  have hall : ∀ q1 ∈ prodsOfLhs "statement", ∀ q2 ∈ prodsOfLhs "statement",
      stmtHeadGroup q1.label = stmtHeadGroup q2.label →
      q1 = q2 ∨
      (q1.label = "statement_delimiter_both" ∧ q2.label = "statement_delimiter_lr") ∨
      (q1.label = "statement_delimiter_lr" ∧ q2.label = "statement_delimiter_both") ∨
      (q1.label = "statement_def_abstract" ∧ q2.label = "statement_def_value") ∨
      (q1.label = "statement_def_value" ∧ q2.label = "statement_def_abstract") := by
    decide +kernel
  exact hall p1 hp1 p2 hp2 hgrp

/-- Tree size measure for well-founded induction on derivations. -/
def treeSize : Tree → Nat
  | .leaf _ _ => 1
  | .node _ kids => 1 + kids.foldl (fun acc k => acc + treeSize k) 0

private theorem treeSize_foldl_add (kids : List Tree) (acc : Nat) :
    kids.foldl (fun a k => a + treeSize k) acc =
      acc + kids.foldl (fun a k => a + treeSize k) 0 := by
  induction kids generalizing acc with
  | nil => simp
  | cons k ks ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + treeSize k), ih (treeSize k)]
      omega

private theorem treeSize_node_cons (l : String) (k : Tree) (ks : List Tree) :
    treeSize (.node l (k :: ks)) = treeSize k + treeSize (.node l ks) := by
  simp only [treeSize, List.foldl_cons, Nat.zero_add]
  rw [treeSize_foldl_add ks (treeSize k)]
  omega

private theorem treeSize_node_1 (l : String) (k1 : Tree) :
    treeSize (.node l [k1]) = 1 + treeSize k1 := by
  rw [treeSize_node_cons]; simp [treeSize]; omega

private theorem treeSize_node_2 (l : String) (k1 k2 : Tree) :
    treeSize (.node l [k1, k2]) = 1 + treeSize k1 + treeSize k2 := by
  rw [treeSize_node_cons, treeSize_node_1]; omega

private theorem treeSize_node_3 (l : String) (k1 k2 k3 : Tree) :
    treeSize (.node l [k1, k2, k3]) = 1 + treeSize k1 + treeSize k2 + treeSize k3 := by
  rw [treeSize_node_cons, treeSize_node_2]; omega

private theorem treeSize_node_4 (l : String) (k1 k2 k3 k4 : Tree) :
    treeSize (.node l [k1, k2, k3, k4]) = 1 + treeSize k1 + treeSize k2 + treeSize k3 + treeSize k4 := by
  rw [treeSize_node_cons, treeSize_node_3]; omega

private theorem treeSize_node_5 (l : String) (k1 k2 k3 k4 k5 : Tree) :
    treeSize (.node l [k1, k2, k3, k4, k5]) =
      1 + treeSize k1 + treeSize k2 + treeSize k3 + treeSize k4 + treeSize k5 := by
  rw [treeSize_node_cons, treeSize_node_4]; omega

private theorem treeSize_pos (t : Tree) : 0 < treeSize t := by
  cases t <;> simp [treeSize]

private def expectedLhsList : List String :=
  [ "ids", "bids", "typ", "arrow",
    "tbinder", "tbinders", "fbinder", "fbinders", "farrow",
    "dummy_id", "dummy_ids", "dbinder", "dbinders",
    "prec", "prec_const", "nlit", "nlits",
    "mod_pure", "mod_strict", "mod_provable", "mod_free",
    "io_item", "io_items", "statement", "mm0_file" ]

private theorem lhs_mem_expectedLhsList {p : Prod} (hp : p ∈ expectedRows) :
    p.lhs ∈ expectedLhsList := by
  have hall : ∀ q ∈ expectedRows, q.lhs ∈ expectedLhsList := by decide +kernel
  exact hall p hp

/-- **Stage 1 Unambiguity (Prefix-Unique across all 25 phrase sorts & 66 productions):**
Given any two derivations from the same nonterminal `s` whose token lists share a prefix
equation `toks1 ++ r1 = toks2 ++ r2` with valid `FOLLOW` lookaheads, both the consumed token
spans and the derivation trees are identical. -/
theorem stage1_derives_prefix_unique :
    ∀ (s : String) (toks1 toks2 r1 r2 : List String) (t1 t2 : Tree),
      Derives mm0Stage1Grammar s toks1 t1 →
      Derives mm0Stage1Grammar s toks2 t2 →
      toks1 ++ r1 = toks2 ++ r2 →
      FollowOk s r1.head? →
      FollowOk s r2.head? →
      toks1 = toks2 ∧ t1 = t2 := by
  suffices key : ∀ (N : Nat) (s : String) (toks1 toks2 r1 r2 : List String) (t1 t2 : Tree),
      treeSize t1 + treeSize t2 ≤ N →
      Derives mm0Stage1Grammar s toks1 t1 →
      Derives mm0Stage1Grammar s toks2 t2 →
      toks1 ++ r1 = toks2 ++ r2 →
      FollowOk s r1.head? →
      FollowOk s r2.head? →
      toks1 = toks2 ∧ t1 = t2 from
    fun s toks1 toks2 r1 r2 t1 t2 h1 h2 heq hf1 hf2 =>
      key (treeSize t1 + treeSize t2) s toks1 toks2 r1 r2 t1 t2 (Nat.le_refl _) h1 h2 heq hf1 hf2
  intro N
  induction N with
  | zero =>
      intro s toks1 toks2 r1 r2 t1 t2 hsz
      have := treeSize_pos t1; omega
  | succ N ih =>
      intro s toks1 toks2 r1 r2 t1 t2 hsz h1 h2 heq hf1 hf2
      cases h1 with
      | leaf c x hc _ =>
          cases h2 with
          | leaf _ y _ _ =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
              obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
          | node p hp =>
              have hnot := not_tokenSort_of_phrase (prodOf_mem_expected hp)
              rw [hc] at hnot; exact Bool.noConfusion hnot
      | node p1 hp1 _ kids1 items1 =>
          generalize hsame : p1.lhs = s' at h2
          cases h2 with
          | leaf c _ hc =>
              subst hsame
              have hnot := not_tokenSort_of_phrase (prodOf_mem_expected hp1)
              rw [hc] at hnot; exact Bool.noConfusion hnot
          | node p2 hp2 _ kids2 items2 =>
              have hlhs : p1.lhs ∈ expectedLhsList := lhs_mem_expectedLhsList (prodOf_mem_expected hp1)
              have hm1 := mem_prodsOfLhs hp1 rfl
              have hm2 := mem_prodsOfLhs hp2 hsame.symm
              -- Dispatch on the 25 nonterminals of MM0Syntax.module
              simp only [expectedLhsList, List.mem_cons, List.not_mem_nil, or_false] at hlhs
              rcases hlhs with hL | hL | hL | hL | hL | hL | hL | hL | hL | hL |
                hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL
              -- 1. ids
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "ids" =
                  [{ label := "ids_empty", lhs := "ids", rhs := [] },
                   { label := "ids_more", lhs := "ids", rhs := [.tok "id_tok", .nt "ids"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨x, _, _, rfl, _, hx, _⟩ := di_tok items2
                  simp only [List.nil_append, List.cons_append] at heq
                  have hfx := hf1 x (by rw [heq]; rfl)
                  simp [inSortUtf8] at hx; rw [hx] at hfx; exact Bool.noConfusion hfx
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  simp only [List.nil_append, List.cons_append] at heq
                  have hfx := hf2 x1 (by rw [← heq]; rfl)
                  simp [inSortUtf8] at hx1; rw [hx1] at hfx; exact Bool.noConfusion hfx
                · obtain ⟨x1, _, _, rfl, rfl, _, i1⟩ := di_tok items1
                  obtain ⟨sub1, _, t1', _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨x2, _, _, rfl, rfl, _, i2⟩ := di_tok items2
                  obtain ⟨sub2, _, t2', _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.cons_append, List.cons.injEq] at heq
                  obtain ⟨rfl, htail⟩ := heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "ids" sub1 sub2 r1 r2 t1' t2'
                    (by simp [treeSize] at hsz; omega) hs1 hs2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 2. bids
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "bids" =
                  [{ label := "bids_empty", lhs := "bids", rhs := [] },
                   { label := "bids_more", lhs := "bids", rhs := [.tok "id_tok", .nt "bids"] },
                   { label := "bids_blank", lhs := "bids", rhs := [.lit "_", .nt "bids"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨x, _, _, rfl, _, hx, _⟩ := di_tok items2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf1, heq]; rfl)
                  subst this; simp [inSortUtf8, idTok_false_of_punct.1] at hx
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨_, rfl, _⟩ := di_lit items2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : "_" = ":" := Option.some.inj (by rw [← hf1, heq]; rfl); simp at this
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1; obtain ⟨rfl, rfl⟩ := di_nil items2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x1 = ":" := Option.some.inj (by rw [← hf2, ← heq]; rfl)
                  subst this; simp [inSortUtf8, idTok_false_of_punct.1] at hx1
                · obtain ⟨x1, _, _, rfl, rfl, _, i1⟩ := di_tok items1
                  obtain ⟨sub1, _, t1', _, rfl, rfl, hs1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨x2, _, _, rfl, rfl, _, i2⟩ := di_tok items2
                  obtain ⟨sub2, _, t2', _, rfl, rfl, hs2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.cons_append, List.cons.injEq] at heq
                  obtain ⟨rfl, htail⟩ := heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "bids" sub1 sub2 r1 r2 t1' t2'
                    (by simp [treeSize] at hsz; omega) hs1 hs2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1; obtain ⟨_, rfl, _⟩ := di_lit items2
                  simp only [List.cons_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; simp [inSortUtf8, idTok_false_of_punct.2.2.2.2.2.2.2.2.2.1] at hx1
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil items2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : "_" = ":" := Option.some.inj (by rw [← hf2, ← heq]; rfl); simp at this
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨x2, _, _, rfl, _, hx2, _⟩ := di_tok items2
                  simp only [List.cons_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; simp [inSortUtf8, idTok_false_of_punct.2.2.2.2.2.2.2.2.2.1] at hx2
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨sub1, _, t1', _, rfl, rfl, hs1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨sub2, _, t2', _, rfl, rfl, hs2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.cons_append, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_1, treeSize_node_1] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "bids" sub1 sub2 r1 r2 t1' t2' (by omega) hs1 hs2 heq hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 3. typ
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "typ" =
                  [{ label := "typ_deps", lhs := "typ", rhs := [.tok "id_tok", .nt "ids"] }] by decide] at hm1 hm2
                simp only [List.mem_singleton] at hm1 hm2; subst hm1; subst hm2
                obtain ⟨x1, _, _, rfl, rfl, _, i1⟩ := di_tok items1
                obtain ⟨sub1, _, t1', _, rfl, rfl, hs1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                obtain ⟨x2, _, _, rfl, rfl, _, i2⟩ := di_tok items2
                obtain ⟨sub2, _, t2', _, rfl, rfl, hs2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                simp only [List.append_nil, List.cons_append, List.cons.injEq] at heq
                obtain ⟨rfl, htail⟩ := heq
                rw [treeSize_node_2, treeSize_node_2] at hsz
                obtain ⟨rfl, rfl⟩ := ih "ids" sub1 sub2 r1 r2 t1' t2'
                  (by simp [treeSize] at hsz; omega) hs1 hs2 htail hf1 hf2
                exact ⟨rfl, rfl⟩
              -- 4. arrow
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "arrow" =
                  [{ label := "arrow_last", lhs := "arrow", rhs := [.nt "typ"] },
                   { label := "arrow_more", lhs := "arrow", rhs := [.nt "typ", .lit ">", .nt "arrow"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                have hft1 : FollowOk "typ" r1.head? := by
                  intro x hx; rcases hf1 with h | h <;> rw [h] at hx <;> cases hx
                  · exact idTok_false_of_punct.2.1
                  · exact idTok_false_of_punct.2.2.2.2.2.2.2.1
                have hft2 : FollowOk "typ" r2.head? := by
                  intro x hx; rcases hf2 with h | h <;> rw [h] at hx <;> cases hx
                  · exact idTok_false_of_punct.2.1
                  · exact idTok_false_of_punct.2.2.2.2.2.2.2.1
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.append_nil] at heq; rw [treeSize_node_1, treeSize_node_1] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "typ" a1 a2 r1 r2 ta1 ta2 (by omega) ha1 ha2 heq hft1 hft2
                  exact ⟨rfl, rfl⟩
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨_, rfl, i2'⟩ := di_lit i2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, _, i2''⟩ := di_nt i2'; obtain ⟨rfl, rfl⟩ := di_nil i2''
                  simp only [List.append_nil, List.append_assoc, List.cons_append] at heq
                  rw [treeSize_node_1, treeSize_node_2] at hsz
                  obtain ⟨rfl, _⟩ := ih "typ" a1 a2 r1 (">" :: (b2 ++ r2)) ta1 ta2
                    (by have := treeSize_pos tb2; omega) ha1 ha2 heq hft1
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.1)
                  have hr : r1 = ">" :: (b2 ++ r2) := List.append_cancel_left heq
                  rcases hf1 with h | h <;> rw [hr] at h <;> simp at h
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨_, rfl, i1'⟩ := di_lit i1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, _, i1''⟩ := di_nt i1'; obtain ⟨rfl, rfl⟩ := di_nil i1''
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.append_nil, List.append_assoc, List.cons_append] at heq
                  rw [treeSize_node_2, treeSize_node_1] at hsz
                  obtain ⟨rfl, _⟩ := ih "typ" a1 a2 (">" :: (b1 ++ r1)) r2 ta1 ta2
                    (by have := treeSize_pos tb1; omega) ha1 ha2 heq
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.1) hft2
                  have hr : ">" :: (b1 ++ r1) = r2 := List.append_cancel_left heq
                  rcases hf2 with h | h <;> rw [← hr] at h <;> simp at h
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨_, rfl, i1'⟩ := di_lit i1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1''⟩ := di_nt i1'; obtain ⟨rfl, rfl⟩ := di_nil i1''
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨_, rfl, i2'⟩ := di_lit i2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2''⟩ := di_nt i2'; obtain ⟨rfl, rfl⟩ := di_nil i2''
                  simp only [List.append_nil, List.append_assoc, List.cons_append] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "typ" a1 a2 (">" :: (b1 ++ r1)) (">" :: (b2 ++ r2)) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.1)
                  have htail : b1 ++ r1 = b2 ++ r2 := by exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "arrow" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 5. tbinder
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "tbinder" =
                  [{ label := "tbinder_bound", lhs := "tbinder", rhs := [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"] },
                   { label := "tbinder_regular", lhs := "tbinder", rhs := [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1'''⟩ := di_nt i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2'''⟩ := di_nt i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "ids" s1 s2 (":" :: (ty1 ++ "}" :: r1)) (":" :: (ty2 ++ "}" :: r2))
                    ts1 ts2 (by have := treeSize_pos tty1; have := treeSize_pos tty2; omega)
                    hs1 hs2 heq (fun x hx => by cases hx; exact idTok_false_of_punct.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.1)
                  have heq2 : ty1 ++ "}" :: r1 = ty2 ++ "}" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "typ" ty1 ty2 ("}" :: r1) ("}" :: r2) tty1 tty2
                    (by have := treeSize_pos ts1; omega) hty1 hty2 heq2
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.1)
                  exact ⟨rfl, rfl⟩
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1'''⟩ := di_nt i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2'''⟩ := di_nt i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "bids" s1 s2 (":" :: (ty1 ++ ")" :: r1)) (":" :: (ty2 ++ ")" :: r2))
                    ts1 ts2 (by have := treeSize_pos tty1; have := treeSize_pos tty2; omega)
                    hs1 hs2 heq rfl rfl
                  have heq2 : ty1 ++ ")" :: r1 = ty2 ++ ")" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "typ" ty1 ty2 (")" :: r1) (")" :: r2) tty1 tty2
                    (by have := treeSize_pos ts1; omega) hty1 hty2 heq2
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.1)
                  exact ⟨rfl, rfl⟩
              -- 6. tbinders
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "tbinders" =
                  [{ label := "tbinders_empty", lhs := "tbinders", rhs := [] },
                   { label := "tbinders_more", lhs := "tbinders", rhs := [.nt "tbinder", .nt "tbinders"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨b2, _, _, _, rfl, _, hb2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hbr⟩ := first_tok_tbinder hb2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf1, heq]; rfl)
                  rcases hbr with rfl | rfl <;> simp at this
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  obtain ⟨x, _, rfl, hbr⟩ := first_tok_tbinder ha1
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf2, ← heq]; rfl)
                  rcases hbr with rfl | rfl <;> simp at this
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.append_assoc] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "tbinder" a1 a2 (b1 ++ r1) (b2 ++ r2) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq trivial trivial
                  have htail := List.append_cancel_left heq
                  obtain ⟨rfl, rfl⟩ := ih "tbinders" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 7. fbinder
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "fbinder" =
                  [{ label := "fbinder_bound", lhs := "fbinder", rhs := [.lit "{", .nt "ids", .lit ":", .nt "typ", .lit "}"] },
                   { label := "fbinder_regular", lhs := "fbinder", rhs := [.lit "(", .nt "bids", .lit ":", .nt "typ", .lit ")"] },
                   { label := "fbinder_hyp", lhs := "fbinder", rhs := [.lit "(", .nt "bids", .lit ":", .tok "math_tok", .lit ")"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1'''⟩ := di_nt i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2'''⟩ := di_nt i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "ids" s1 s2 (":" :: (ty1 ++ "}" :: r1)) (":" :: (ty2 ++ "}" :: r2))
                    ts1 ts2 (by have := treeSize_pos tty1; have := treeSize_pos tty2; omega)
                    hs1 hs2 heq (fun x hx => by cases hx; exact idTok_false_of_punct.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.1)
                  have heq2 : ty1 ++ "}" :: r1 = ty2 ++ "}" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "typ" ty1 ty2 ("}" :: r1) ("}" :: r2) tty1 tty2
                    (by have := treeSize_pos ts1; omega) hty1 hty2 heq2
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.1)
                  exact ⟨rfl, rfl⟩
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1'''⟩ := di_nt i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2'''⟩ := di_nt i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "bids" s1 s2 (":" :: (ty1 ++ ")" :: r1)) (":" :: (ty2 ++ ")" :: r2))
                    ts1 ts2 (by have := treeSize_pos tty1; have := treeSize_pos tty2; omega) hs1 hs2 heq rfl rfl
                  have heq2 : ty1 ++ ")" :: r1 = ty2 ++ ")" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "typ" ty1 ty2 (")" :: r1) (")" :: r2) tty1 tty2
                    (by have := treeSize_pos ts1; omega) hty1 hty2 heq2
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.1)
                  exact ⟨rfl, rfl⟩
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1'''⟩ := di_nt i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨m2, _, _, rfl, rfl, hm2m, i2'''⟩ := di_tok i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, _⟩ := ih "bids" s1 s2 (":" :: (ty1 ++ ")" :: r1)) (":" :: m2 :: ")" :: r2)
                    ts1 ts2 (by have := treeSize_pos tty1; simp [treeSize] at hsz ⊢; omega) hs1 hs2 heq rfl rfl
                  have heq2 : ty1 ++ ")" :: r1 = m2 :: ")" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨x, _, rfl, hx⟩ := first_tok_typ hty1
                  simp only [List.cons_append, List.cons.injEq] at heq2; obtain ⟨rfl, _⟩ := heq2
                  simp [inSortUtf8] at hm2m
                  rw [idTok_not_mathTok x hx] at hm2m; exact Bool.noConfusion hm2m
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨m1, _, _, rfl, rfl, hm1m, i1'''⟩ := di_tok i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2'''⟩ := di_nt i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, _⟩ := ih "bids" s1 s2 (":" :: m1 :: ")" :: r1) (":" :: (ty2 ++ ")" :: r2))
                    ts1 ts2 (by have := treeSize_pos tty2; simp [treeSize] at hsz ⊢; omega) hs1 hs2 heq rfl rfl
                  have heq2 : m1 :: ")" :: r1 = ty2 ++ ")" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨x, _, rfl, hx⟩ := first_tok_typ hty2
                  simp only [List.cons_append, List.cons.injEq] at heq2; obtain ⟨rfl, _⟩ := heq2
                  simp [inSortUtf8] at hm1m
                  rw [idTok_not_mathTok m1 hx] at hm1m; exact Bool.noConfusion hm1m
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨m1, _, _, rfl, rfl, _, i1'''⟩ := di_tok i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨m2, _, _, rfl, rfl, _, i2'''⟩ := di_tok i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "bids" s1 s2 (":" :: m1 :: ")" :: r1) (":" :: m2 :: ")" :: r2)
                    ts1 ts2 (by simp [treeSize] at hsz; omega) hs1 hs2 heq rfl rfl
                  have heq2 : m1 :: ")" :: r1 = m2 :: ")" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, _⟩ := List.cons.inj heq2; exact ⟨rfl, rfl⟩
              -- 8. fbinders
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "fbinders" =
                  [{ label := "fbinders_empty", lhs := "fbinders", rhs := [] },
                   { label := "fbinders_more", lhs := "fbinders", rhs := [.nt "fbinder", .nt "fbinders"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨b2, _, _, _, rfl, _, hb2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hbr⟩ := first_tok_fbinder hb2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf1, heq]; rfl)
                  rcases hbr with rfl | rfl <;> simp at this
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  obtain ⟨x, _, rfl, hbr⟩ := first_tok_fbinder ha1
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf2, ← heq]; rfl)
                  rcases hbr with rfl | rfl <;> simp at this
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.append_assoc] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "fbinder" a1 a2 (b1 ++ r1) (b2 ++ r2) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq trivial trivial
                  have htail := List.append_cancel_left heq
                  obtain ⟨rfl, rfl⟩ := ih "fbinders" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 9. farrow
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "farrow" =
                  [{ label := "farrow_last", lhs := "farrow", rhs := [.tok "math_tok"] },
                   { label := "farrow_type", lhs := "farrow", rhs := [.nt "typ", .lit ">", .nt "farrow"] },
                   { label := "farrow_hyp", lhs := "farrow", rhs := [.tok "math_tok", .lit ">", .nt "farrow"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
                · obtain ⟨m1, _, _, rfl, rfl, _, i1⟩ := di_tok items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨m2, _, _, rfl, rfl, _, i2⟩ := di_tok items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                · obtain ⟨m1, _, _, rfl, _, hm1m, i1⟩ := di_tok items1; obtain ⟨rfl, _⟩ := di_nil i1
                  obtain ⟨a2, _, _, _, rfl, _, ha2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hx⟩ := first_tok_typ ha2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8] at hm1m
                  rw [idTok_not_mathTok m1 hx] at hm1m; exact Bool.noConfusion hm1m
                · obtain ⟨m1, _, _, rfl, _, _, i1⟩ := di_tok items1; obtain ⟨rfl, _⟩ := di_nil i1
                  obtain ⟨m2, _, _, rfl, _, _, i2⟩ := di_tok items2; obtain ⟨_, rfl, _⟩ := di_lit i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  have : ">" = ";" := Option.some.inj (by rw [← hf1, heq.2]; rfl); simp at this
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨m2, _, _, rfl, _, hm2m, i2⟩ := di_tok items2; obtain ⟨rfl, _⟩ := di_nil i2
                  obtain ⟨x, _, rfl, hx⟩ := first_tok_typ ha1
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8] at hm2m
                  rw [idTok_not_mathTok x hx] at hm2m; exact Bool.noConfusion hm2m
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨_, rfl, i1'⟩ := di_lit i1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1''⟩ := di_nt i1'; obtain ⟨rfl, rfl⟩ := di_nil i1''
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨_, rfl, i2'⟩ := di_lit i2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2''⟩ := di_nt i2'; obtain ⟨rfl, rfl⟩ := di_nil i2''
                  simp only [List.append_nil, List.append_assoc, List.cons_append] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "typ" a1 a2 (">" :: (b1 ++ r1)) (">" :: (b2 ++ r2)) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.1)
                  have htail : b1 ++ r1 = b2 ++ r2 := by exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "farrow" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨m2, _, _, rfl, _, hm2m, _⟩ := di_tok items2
                  obtain ⟨x, _, rfl, hx⟩ := first_tok_typ ha1
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8] at hm2m
                  rw [idTok_not_mathTok x hx] at hm2m; exact Bool.noConfusion hm2m
                · obtain ⟨m1, _, _, rfl, _, _, i1⟩ := di_tok items1; obtain ⟨_, rfl, _⟩ := di_lit i1
                  obtain ⟨m2, _, _, rfl, _, _, i2⟩ := di_tok items2; obtain ⟨rfl, _⟩ := di_nil i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  have : ">" = ";" := Option.some.inj (by rw [← hf2, ← heq.2]; rfl); simp at this
                · obtain ⟨m1, _, _, rfl, _, hm1m, _⟩ := di_tok items1
                  obtain ⟨a2, _, _, _, rfl, _, ha2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hx⟩ := first_tok_typ ha2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8] at hm1m
                  rw [idTok_not_mathTok m1 hx] at hm1m; exact Bool.noConfusion hm1m
                · obtain ⟨m1, _, _, rfl, rfl, _, i1⟩ := di_tok items1
                  obtain ⟨_, rfl, i1'⟩ := di_lit i1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1''⟩ := di_nt i1'; obtain ⟨rfl, rfl⟩ := di_nil i1''
                  obtain ⟨m2, _, _, rfl, rfl, _, i2⟩ := di_tok items2
                  obtain ⟨_, rfl, i2'⟩ := di_lit i2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2''⟩ := di_nt i2'; obtain ⟨rfl, rfl⟩ := di_nil i2''
                  simp only [List.append_nil, List.cons_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _, htail⟩ := heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "farrow" b1 b2 r1 r2 tb1 tb2
                    (by simp [treeSize] at hsz; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 10. dummy_id
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "dummy_id" =
                  [{ label := "dummy_dot", lhs := "dummy_id", rhs := [.lit ".", .tok "id_tok"] },
                   { label := "dummy_plain", lhs := "dummy_id", rhs := [.tok "id_tok"] },
                   { label := "dummy_blank", lhs := "dummy_id", rhs := [.lit "_"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1'⟩ := di_tok i1
                  obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2'⟩ := di_tok i2
                  obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
                  obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨x2, _, _, rfl, _, hx2, _⟩ := di_tok items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, idTok_false_of_punct.2.2.2.2.2.2.2.2.1] at hx2
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1; obtain ⟨_, rfl, _⟩ := di_lit items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, idTok_false_of_punct.2.2.2.2.2.2.2.2.1] at hx1
                · obtain ⟨x1, _, _, rfl, rfl, _, i1⟩ := di_tok items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨x2, _, _, rfl, rfl, _, i2⟩ := di_tok items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1; obtain ⟨_, rfl, _⟩ := di_lit items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, idTok_false_of_punct.2.2.2.2.2.2.2.2.2.1] at hx1
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨x2, _, _, rfl, _, hx2, _⟩ := di_tok items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, idTok_false_of_punct.2.2.2.2.2.2.2.2.2.1] at hx2
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨rfl, rfl⟩ := di_nil i2; exact ⟨rfl, rfl⟩
              -- 11. dummy_ids
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "dummy_ids" =
                  [{ label := "dummy_ids_empty", lhs := "dummy_ids", rhs := [] },
                   { label := "dummy_ids_more", lhs := "dummy_ids", rhs := [.nt "dummy_id", .nt "dummy_ids"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨d2, _, _, _, rfl, _, hd2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hdx⟩ := first_tok_dummy_id hd2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf1, heq]; rfl)
                  subst this; rcases hdx with h | h | h
                  · simp at h
                  · simp at h
                  · rw [idTok_false_of_punct.1] at h; exact Bool.noConfusion h
                · obtain ⟨d1, _, _, _, rfl, _, hd1, _⟩ := di_nt items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  obtain ⟨x, _, rfl, hdx⟩ := first_tok_dummy_id hd1
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf2, ← heq]; rfl)
                  subst this; rcases hdx with h | h | h
                  · simp at h
                  · simp at h
                  · rw [idTok_false_of_punct.1] at h; exact Bool.noConfusion h
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.append_assoc] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "dummy_id" a1 a2 (b1 ++ r1) (b2 ++ r2) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq trivial trivial
                  have htail := List.append_cancel_left heq
                  obtain ⟨rfl, rfl⟩ := ih "dummy_ids" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 12. dbinder
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "dbinder" =
                  [{ label := "dbinder_bound", lhs := "dbinder", rhs := [.lit "{", .nt "dummy_ids", .lit ":", .nt "typ", .lit "}"] },
                   { label := "dbinder_regular", lhs := "dbinder", rhs := [.lit "(", .nt "dummy_ids", .lit ":", .nt "typ", .lit ")"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1'''⟩ := di_nt i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2'''⟩ := di_nt i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "dummy_ids" s1 s2 (":" :: (ty1 ++ "}" :: r1)) (":" :: (ty2 ++ "}" :: r2))
                    ts1 ts2 (by have := treeSize_pos tty1; have := treeSize_pos tty2; omega) hs1 hs2 heq rfl rfl
                  have heq2 : ty1 ++ "}" :: r1 = ty2 ++ "}" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "typ" ty1 ty2 ("}" :: r1) ("}" :: r2) tty1 tty2
                    (by have := treeSize_pos ts1; omega) hty1 hty2 heq2
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.1)
                  exact ⟨rfl, rfl⟩
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, i1⟩ := di_lit items1
                  obtain ⟨s1, _, ts1, _, rfl, rfl, hs1, i1'⟩ := di_nt i1
                  obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                  obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1'''⟩ := di_nt i1''
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2
                  obtain ⟨s2, _, ts2, _, rfl, rfl, hs2, i2'⟩ := di_nt i2
                  obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                  obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2'''⟩ := di_nt i2''
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "dummy_ids" s1 s2 (":" :: (ty1 ++ ")" :: r1)) (":" :: (ty2 ++ ")" :: r2))
                    ts1 ts2 (by have := treeSize_pos tty1; have := treeSize_pos tty2; omega) hs1 hs2 heq rfl rfl
                  have heq2 : ty1 ++ ")" :: r1 = ty2 ++ ")" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left heq)).2
                  obtain ⟨rfl, rfl⟩ := ih "typ" ty1 ty2 (")" :: r1) (")" :: r2) tty1 tty2
                    (by have := treeSize_pos ts1; omega) hty1 hty2 heq2
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.1)
                    (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.1)
                  exact ⟨rfl, rfl⟩
              -- 13. dbinders
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "dbinders" =
                  [{ label := "dbinders_empty", lhs := "dbinders", rhs := [] },
                   { label := "dbinders_more", lhs := "dbinders", rhs := [.nt "dbinder", .nt "dbinders"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨b2, _, _, _, rfl, _, hb2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hbr⟩ := first_tok_dbinder hb2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf1, heq]; rfl)
                  rcases hbr with rfl | rfl <;> simp at this
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  obtain ⟨x, _, rfl, hbr⟩ := first_tok_dbinder ha1
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ":" := Option.some.inj (by rw [← hf2, ← heq]; rfl)
                  rcases hbr with rfl | rfl <;> simp at this
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.append_assoc] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "dbinder" a1 a2 (b1 ++ r1) (b2 ++ r2) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq trivial trivial
                  have htail := List.append_cancel_left heq
                  obtain ⟨rfl, rfl⟩ := ih "dbinders" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 14. prec
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "prec" =
                  [{ label := "prec_number", lhs := "prec", rhs := [.tok "num_tok"] },
                   { label := "prec_zero", lhs := "prec", rhs := [.lit "0"] },
                   { label := "prec_max", lhs := "prec", rhs := [.lit "max"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl
                · obtain ⟨x1, _, _, rfl, rfl, _, i1⟩ := di_tok items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨x2, _, _, rfl, rfl, _, i2⟩ := di_tok items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1; obtain ⟨_, rfl, _⟩ := di_lit items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, numTok_false_of_zero_max.1] at hx1
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1; obtain ⟨_, rfl, _⟩ := di_lit items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, numTok_false_of_zero_max.2] at hx1
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨x2, _, _, rfl, _, hx2, _⟩ := di_tok items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, numTok_false_of_zero_max.1] at hx2
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨rfl, rfl⟩ := di_nil i2; exact ⟨rfl, rfl⟩
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨x2, _, _, rfl, _, hx2, _⟩ := di_tok items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, numTok_false_of_zero_max.2] at hx2
                · obtain ⟨_, rfl, _⟩ := di_lit items1; obtain ⟨_, rfl, _⟩ := di_lit items2; simp at heq
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨rfl, rfl⟩ := di_nil i2; exact ⟨rfl, rfl⟩
              -- 15. prec_const
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "prec_const" =
                  [{ label := "prec_const_one", lhs := "prec_const", rhs := [.lit "(", .tok "math_tok", .lit ":", .nt "prec", .lit ")"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_singleton] at hm1 hm2; subst hm1; subst hm2
                obtain ⟨_, rfl, i1⟩ := di_lit items1
                obtain ⟨m1, _, _, rfl, rfl, _, i1'⟩ := di_tok i1
                obtain ⟨_, rfl, i1''⟩ := di_lit i1'
                obtain ⟨p1', _, tp1, _, rfl, rfl, hp1', i1'''⟩ := di_nt i1''
                obtain ⟨_, rfl, i1e⟩ := di_lit i1'''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                obtain ⟨_, rfl, i2⟩ := di_lit items2
                obtain ⟨m2, _, _, rfl, rfl, _, i2'⟩ := di_tok i2
                obtain ⟨_, rfl, i2''⟩ := di_lit i2'
                obtain ⟨p2', _, tp2, _, rfl, rfl, hp2', i2'''⟩ := di_nt i2''
                obtain ⟨_, rfl, i2e⟩ := di_lit i2'''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                obtain ⟨rfl, htail⟩ := heq
                rw [treeSize_node_2, treeSize_node_2] at hsz
                obtain ⟨rfl, rfl⟩ := ih "prec" p1' p2' (")" :: r1) (")" :: r2) tp1 tp2
                  (by simp [treeSize] at hsz; omega) hp1' hp2' htail trivial trivial
                exact ⟨rfl, rfl⟩
              -- 16. nlit
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "nlit" =
                  [{ label := "nlit_const", lhs := "nlit", rhs := [.nt "prec_const"] },
                   { label := "nlit_var", lhs := "nlit", rhs := [.tok "id_tok"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.append_nil] at heq; rw [treeSize_node_1, treeSize_node_1] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "prec_const" a1 a2 r1 r2 ta1 ta2 (by omega) ha1 ha2 heq trivial trivial
                  exact ⟨rfl, rfl⟩
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨x2, _, _, rfl, _, hx2, _⟩ := di_tok items2
                  obtain ⟨_, rfl⟩ := first_tok_prec_const ha1
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, idTok_false_of_punct.2.2.1] at hx2
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1
                  obtain ⟨a2, _, _, _, rfl, _, ha2, _⟩ := di_nt items2
                  obtain ⟨_, rfl⟩ := first_tok_prec_const ha2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8, idTok_false_of_punct.2.2.1] at hx1
                · obtain ⟨x1, _, _, rfl, rfl, _, i1⟩ := di_tok items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨x2, _, _, rfl, rfl, _, i2⟩ := di_tok items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
              -- 17. nlits
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "nlits" =
                  [{ label := "nlits_empty", lhs := "nlits", rhs := [] },
                   { label := "nlits_more", lhs := "nlits", rhs := [.nt "nlit", .nt "nlits"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨a2, _, _, _, rfl, _, ha2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hnx⟩ := first_tok_nlit ha2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ";" := Option.some.inj (by rw [← hf1, heq]; rfl)
                  subst this; rcases hnx with h | h
                  · simp at h
                  · rw [idTok_false_of_punct.2.1] at h; exact Bool.noConfusion h
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  obtain ⟨x, _, rfl, hnx⟩ := first_tok_nlit ha1
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ";" := Option.some.inj (by rw [← hf2, ← heq]; rfl)
                  subst this; rcases hnx with h | h
                  · simp at h
                  · rw [idTok_false_of_punct.2.1] at h; exact Bool.noConfusion h
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.append_assoc] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "nlit" a1 a2 (b1 ++ r1) (b2 ++ r2) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq trivial trivial
                  have htail := List.append_cancel_left heq
                  obtain ⟨rfl, rfl⟩ := ih "nlits" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 18. mod_pure
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "mod_pure" =
                  [{ label := "pure_no", lhs := "mod_pure", rhs := [] },
                   { label := "pure_yes", lhs := "mod_pure", rhs := [.lit "pure"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨_, rfl, hi⟩ := di_lit items2; obtain ⟨rfl, _⟩ := di_nil hi
                  simp only [List.nil_append, List.cons_append] at heq
                  rcases hf1 with h | h | h | h <;> rw [heq] at h <;> simp at h
                · obtain ⟨_, rfl, hi⟩ := di_lit items1; obtain ⟨rfl, _⟩ := di_nil hi; obtain ⟨rfl, rfl⟩ := di_nil items2
                  simp only [List.nil_append, List.cons_append] at heq
                  rcases hf2 with h | h | h | h <;> rw [← heq] at h <;> simp at h
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨rfl, rfl⟩ := di_nil i2; exact ⟨rfl, rfl⟩
              -- 19. mod_strict
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "mod_strict" =
                  [{ label := "strict_no", lhs := "mod_strict", rhs := [] },
                   { label := "strict_yes", lhs := "mod_strict", rhs := [.lit "strict"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨_, rfl, hi⟩ := di_lit items2; obtain ⟨rfl, _⟩ := di_nil hi
                  simp only [List.nil_append, List.cons_append] at heq
                  rcases hf1 with h | h | h <;> rw [heq] at h <;> simp at h
                · obtain ⟨_, rfl, hi⟩ := di_lit items1; obtain ⟨rfl, _⟩ := di_nil hi; obtain ⟨rfl, rfl⟩ := di_nil items2
                  simp only [List.nil_append, List.cons_append] at heq
                  rcases hf2 with h | h | h <;> rw [← heq] at h <;> simp at h
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨rfl, rfl⟩ := di_nil i2; exact ⟨rfl, rfl⟩
              -- 20. mod_provable
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "mod_provable" =
                  [{ label := "provable_no", lhs := "mod_provable", rhs := [] },
                   { label := "provable_yes", lhs := "mod_provable", rhs := [.lit "provable"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨_, rfl, hi⟩ := di_lit items2; obtain ⟨rfl, _⟩ := di_nil hi
                  simp only [List.nil_append, List.cons_append] at heq
                  rcases hf1 with h | h <;> rw [heq] at h <;> simp at h
                · obtain ⟨_, rfl, hi⟩ := di_lit items1; obtain ⟨rfl, _⟩ := di_nil hi; obtain ⟨rfl, rfl⟩ := di_nil items2
                  simp only [List.nil_append, List.cons_append] at heq
                  rcases hf2 with h | h <;> rw [← heq] at h <;> simp at h
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨rfl, rfl⟩ := di_nil i2; exact ⟨rfl, rfl⟩
              -- 21. mod_free
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "mod_free" =
                  [{ label := "free_no", lhs := "mod_free", rhs := [] },
                   { label := "free_yes", lhs := "mod_free", rhs := [.lit "free"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨_, rfl, hi⟩ := di_lit items2; obtain ⟨rfl, _⟩ := di_nil hi
                  simp only [List.nil_append, List.cons_append] at heq
                  rw [heq] at hf1; simp [FollowOk] at hf1
                · obtain ⟨_, rfl, hi⟩ := di_lit items1; obtain ⟨rfl, _⟩ := di_nil hi; obtain ⟨rfl, rfl⟩ := di_nil items2
                  simp only [List.nil_append, List.cons_append] at heq
                  rw [← heq] at hf2; simp [FollowOk] at hf2
                · obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨rfl, rfl⟩ := di_nil i2; exact ⟨rfl, rfl⟩
              -- 22. io_item
              · rw [hL] at hm1 hm2
                rw [show prodsOfLhs "io_item" =
                  [{ label := "io_item_id", lhs := "io_item", rhs := [.tok "id_tok"] },
                   { label := "io_item_math", lhs := "io_item", rhs := [.tok "math_tok"] }] by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨x1, _, _, rfl, rfl, _, i1⟩ := di_tok items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨x2, _, _, rfl, rfl, _, i2⟩ := di_tok items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                · obtain ⟨x1, _, _, rfl, _, hx1, _⟩ := di_tok items1
                  obtain ⟨m2, _, _, rfl, _, hm2m, _⟩ := di_tok items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8] at hx1 hm2m
                  rw [idTok_not_mathTok x1 hx1] at hm2m; exact Bool.noConfusion hm2m
                · obtain ⟨m1, _, _, rfl, _, hm1m, _⟩ := di_tok items1
                  obtain ⟨x2, _, _, rfl, _, hx2, _⟩ := di_tok items2
                  simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
                  simp [inSortUtf8] at hx2 hm1m
                  rw [idTok_not_mathTok m1 hx2] at hm1m; exact Bool.noConfusion hm1m
                · obtain ⟨m1, _, _, rfl, rfl, _, i1⟩ := di_tok items1; obtain ⟨rfl, rfl⟩ := di_nil i1
                  obtain ⟨m2, _, _, rfl, rfl, _, i2⟩ := di_tok items2; obtain ⟨rfl, rfl⟩ := di_nil i2
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
              -- 23. io_items
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "io_items" =
                  [{ label := "io_items_empty", lhs := "io_items", rhs := [] },
                   { label := "io_items_more", lhs := "io_items", rhs := [.nt "io_item", .nt "io_items"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨a2, _, _, _, rfl, _, ha2, _⟩ := di_nt items2
                  obtain ⟨x, _, rfl, hix⟩ := first_tok_io_item ha2
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ";" := Option.some.inj (by rw [← hf1, heq]; rfl)
                  subst this; rcases hix with h | h
                  · rw [idTok_false_of_punct.2.1] at h; exact Bool.noConfusion h
                  · rw [mathTok_false_of_punct.1] at h; exact Bool.noConfusion h
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  obtain ⟨x, _, rfl, hix⟩ := first_tok_io_item ha1
                  simp only [List.nil_append, List.cons_append] at heq
                  have : x = ";" := Option.some.inj (by rw [← hf2, ← heq]; rfl)
                  subst this; rcases hix with h | h
                  · rw [idTok_false_of_punct.2.1] at h; exact Bool.noConfusion h
                  · rw [mathTok_false_of_punct.1] at h; exact Bool.noConfusion h
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.append_assoc] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "io_item" a1 a2 (b1 ++ r1) (b2 ++ r2) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq trivial trivial
                  have htail := List.append_cancel_left heq
                  obtain ⟨rfl, rfl⟩ := ih "io_items" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩
              -- 24. statement (15 productions, collapsed via statement_first_tok!)
              · rw [hL] at hm1 hm2
                obtain ⟨x1, tail1, hft1, hg1⟩ := statement_first_tok hm1 items1
                obtain ⟨x2, tail2, hft2, hg2⟩ := statement_first_tok hm2 items2
                have hx12 : x1 = x2 := by
                  have h' := heq; rw [hft1, hft2] at h'
                  simp only [List.cons_append, List.cons.injEq] at h'; exact h'.1
                have hgrp : stmtHeadGroup p1.label = stmtHeadGroup p2.label := by
                  rw [← hg1, ← hg2, hx12]
                have hpair := statement_same_group_cases hm1 hm2 hgrp
                have hstmts : prodsOfLhs "statement" =
                  [ { label := "statement_delimiter_both", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .lit ";"] },
                    { label := "statement_delimiter_lr", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"] },
                    { label := "statement_prefix", lhs := "statement", rhs := [.lit "prefix", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
                    { label := "statement_infixl", lhs := "statement", rhs := [.lit "infixl", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
                    { label := "statement_infixr", lhs := "statement", rhs := [.lit "infixr", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"] },
                    { label := "statement_coercion", lhs := "statement", rhs := [.lit "coercion", .tok "id_tok", .lit ":", .tok "id_tok", .lit ">", .tok "id_tok", .lit ";"] },
                    { label := "statement_notation", lhs := "statement", rhs := [.lit "notation", .tok "id_tok", .nt "tbinders", .lit ":", .nt "typ", .lit "=", .nt "prec_const", .nt "nlits", .lit ";"] },
                    { label := "statement_sort", lhs := "statement", rhs := [.nt "mod_pure", .nt "mod_strict", .nt "mod_provable", .nt "mod_free", .lit "sort", .tok "id_tok", .lit ";"] },
                    { label := "statement_term", lhs := "statement", rhs := [.lit "term", .tok "id_tok", .nt "tbinders", .lit ":", .nt "arrow", .lit ";"] },
                    { label := "statement_axiom", lhs := "statement", rhs := [.lit "axiom", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"] },
                    { label := "statement_theorem", lhs := "statement", rhs := [.lit "theorem", .tok "id_tok", .nt "fbinders", .lit ":", .nt "farrow", .lit ";"] },
                    { label := "statement_def_abstract", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"] },
                    { label := "statement_def_value", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"] },
                    { label := "statement_input", lhs := "statement", rhs := [.lit "input", .tok "id_tok", .lit ":", .nt "io_items", .lit ";"] },
                    { label := "statement_output", lhs := "statement", rhs := [.lit "output", .tok "id_tok", .lit ":", .nt "io_items", .lit ";"] } ] := by
                  decide
                rcases hpair with rfl | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
                · -- Diagonal: p1 = p2 (15 linear cases)
                  rw [hstmts] at hm1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
                  rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · -- statement_delimiter_both
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨m1, _, _, rfl, rfl, _, i1'⟩ := di_tok i1
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1'; obtain ⟨rfl, rfl⟩ := di_nil i1e
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨m2, _, _, rfl, rfl, _, i2'⟩ := di_tok i2
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2'; obtain ⟨rfl, rfl⟩ := di_nil i2e
                    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                  · -- statement_delimiter_lr
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨l1, _, _, rfl, rfl, _, i1'⟩ := di_tok i1
                    obtain ⟨rt1, _, _, rfl, rfl, _, i1''⟩ := di_tok i1'
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1''; obtain ⟨rfl, rfl⟩ := di_nil i1e
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨l2, _, _, rfl, rfl, _, i2'⟩ := di_tok i2
                    obtain ⟨rt2, _, _, rfl, rfl, _, i2''⟩ := di_tok i2'
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2''; obtain ⟨rfl, rfl⟩ := di_nil i2e
                    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                  · -- statement_prefix
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨_, rfl, i1b⟩ := di_lit i1a; obtain ⟨m1, _, _, rfl, rfl, _, i1c⟩ := di_tok i1b
                    obtain ⟨_, rfl, i1d⟩ := di_lit i1c; obtain ⟨p1', _, tp1, _, rfl, rfl, hp1', i1e⟩ := di_nt i1d
                    obtain ⟨_, rfl, i1f⟩ := di_lit i1e; obtain ⟨rfl, rfl⟩ := di_nil i1f
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨_, rfl, i2b⟩ := di_lit i2a; obtain ⟨m2, _, _, rfl, rfl, _, i2c⟩ := di_tok i2b
                    obtain ⟨_, rfl, i2d⟩ := di_lit i2c; obtain ⟨p2', _, tp2, _, rfl, rfl, hp2', i2e⟩ := di_nt i2d
                    obtain ⟨_, rfl, i2f⟩ := di_lit i2e; obtain ⟨rfl, rfl⟩ := di_nil i2f
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, rfl, htail⟩ := heq
                    rw [treeSize_node_3, treeSize_node_3] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "prec" p1' p2' (";" :: r1) (";" :: r2) tp1 tp2
                      (by simp [treeSize] at hsz; omega) hp1' hp2' htail trivial trivial
                    exact ⟨rfl, rfl⟩
                  · -- statement_infixl
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨_, rfl, i1b⟩ := di_lit i1a; obtain ⟨m1, _, _, rfl, rfl, _, i1c⟩ := di_tok i1b
                    obtain ⟨_, rfl, i1d⟩ := di_lit i1c; obtain ⟨p1', _, tp1, _, rfl, rfl, hp1', i1e⟩ := di_nt i1d
                    obtain ⟨_, rfl, i1f⟩ := di_lit i1e; obtain ⟨rfl, rfl⟩ := di_nil i1f
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨_, rfl, i2b⟩ := di_lit i2a; obtain ⟨m2, _, _, rfl, rfl, _, i2c⟩ := di_tok i2b
                    obtain ⟨_, rfl, i2d⟩ := di_lit i2c; obtain ⟨p2', _, tp2, _, rfl, rfl, hp2', i2e⟩ := di_nt i2d
                    obtain ⟨_, rfl, i2f⟩ := di_lit i2e; obtain ⟨rfl, rfl⟩ := di_nil i2f
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, rfl, htail⟩ := heq
                    rw [treeSize_node_3, treeSize_node_3] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "prec" p1' p2' (";" :: r1) (";" :: r2) tp1 tp2
                      (by simp [treeSize] at hsz; omega) hp1' hp2' htail trivial trivial
                    exact ⟨rfl, rfl⟩
                  · -- statement_infixr
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨_, rfl, i1b⟩ := di_lit i1a; obtain ⟨m1, _, _, rfl, rfl, _, i1c⟩ := di_tok i1b
                    obtain ⟨_, rfl, i1d⟩ := di_lit i1c; obtain ⟨p1', _, tp1, _, rfl, rfl, hp1', i1e⟩ := di_nt i1d
                    obtain ⟨_, rfl, i1f⟩ := di_lit i1e; obtain ⟨rfl, rfl⟩ := di_nil i1f
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨_, rfl, i2b⟩ := di_lit i2a; obtain ⟨m2, _, _, rfl, rfl, _, i2c⟩ := di_tok i2b
                    obtain ⟨_, rfl, i2d⟩ := di_lit i2c; obtain ⟨p2', _, tp2, _, rfl, rfl, hp2', i2e⟩ := di_nt i2d
                    obtain ⟨_, rfl, i2f⟩ := di_lit i2e; obtain ⟨rfl, rfl⟩ := di_nil i2f
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, rfl, htail⟩ := heq
                    rw [treeSize_node_3, treeSize_node_3] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "prec" p1' p2' (";" :: r1) (";" :: r2) tp1 tp2
                      (by simp [treeSize] at hsz; omega) hp1' hp2' htail trivial trivial
                    exact ⟨rfl, rfl⟩
                  · -- statement_coercion
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨_, rfl, i1b⟩ := di_lit i1a; obtain ⟨a1, _, _, rfl, rfl, _, i1c⟩ := di_tok i1b
                    obtain ⟨_, rfl, i1d⟩ := di_lit i1c; obtain ⟨b1, _, _, rfl, rfl, _, i1e⟩ := di_tok i1d
                    obtain ⟨_, rfl, i1f⟩ := di_lit i1e; obtain ⟨rfl, rfl⟩ := di_nil i1f
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨_, rfl, i2b⟩ := di_lit i2a; obtain ⟨a2, _, _, rfl, rfl, _, i2c⟩ := di_tok i2b
                    obtain ⟨_, rfl, i2d⟩ := di_lit i2c; obtain ⟨b2, _, _, rfl, rfl, _, i2e⟩ := di_tok i2d
                    obtain ⟨_, rfl, i2f⟩ := di_lit i2e; obtain ⟨rfl, rfl⟩ := di_nil i2f
                    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, rfl, rfl, _⟩ := heq; exact ⟨rfl, rfl⟩
                  · -- statement_notation
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                    obtain ⟨_, rfl, i1c⟩ := di_lit i1b
                    obtain ⟨ty1, _, tty1, _, rfl, rfl, hty1, i1d⟩ := di_nt i1c
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1d
                    obtain ⟨pc1, _, tpc1, _, rfl, rfl, hpc1, i1f⟩ := di_nt i1e
                    obtain ⟨nl1, _, tnl1, _, rfl, rfl, hnl1, i1g⟩ := di_nt i1f
                    obtain ⟨_, rfl, i1h⟩ := di_lit i1g; obtain ⟨rfl, rfl⟩ := di_nil i1h
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                    obtain ⟨_, rfl, i2c⟩ := di_lit i2b
                    obtain ⟨ty2, _, tty2, _, rfl, rfl, hty2, i2d⟩ := di_nt i2c
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2d
                    obtain ⟨pc2, _, tpc2, _, rfl, rfl, hpc2, i2f⟩ := di_nt i2e
                    obtain ⟨nl2, _, tnl2, _, rfl, rfl, hnl2, i2g⟩ := di_nt i2f
                    obtain ⟨_, rfl, i2h⟩ := di_lit i2g; obtain ⟨rfl, rfl⟩ := di_nil i2h
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_5, treeSize_node_5] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "tbinders" bs1 bs2
                      (":" :: (ty1 ++ "=" :: (pc1 ++ (nl1 ++ ";" :: r1))))
                      (":" :: (ty2 ++ "=" :: (pc2 ++ (nl2 ++ ";" :: r2)))) tbs1 tbs2
                      (by have := treeSize_pos tty1; have := treeSize_pos tpc1; have := treeSize_pos tnl1
                          have := treeSize_pos tty2; have := treeSize_pos tpc2; have := treeSize_pos tnl2
                          simp [treeSize] at hsz ⊢; omega) hbs1 hbs2 htail rfl rfl
                    have htail2 : ty1 ++ "=" :: (pc1 ++ (nl1 ++ ";" :: r1)) =
                                  ty2 ++ "=" :: (pc2 ++ (nl2 ++ ";" :: r2)) := by
                      exact (List.cons.inj (List.append_cancel_left htail)).2
                    obtain ⟨rfl, rfl⟩ := ih "typ" ty1 ty2
                      ("=" :: (pc1 ++ (nl1 ++ ";" :: r1))) ("=" :: (pc2 ++ (nl2 ++ ";" :: r2))) tty1 tty2
                      (by have := treeSize_pos tbs1; have := treeSize_pos tpc1; have := treeSize_pos tnl1
                          have := treeSize_pos tpc2; have := treeSize_pos tnl2
                          simp [treeSize] at hsz ⊢; omega) hty1 hty2 htail2
                      (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.2.1)
                      (fun x hx => by cases hx; exact idTok_false_of_punct.2.2.2.2.2.2.2.1)
                    have htail3 : pc1 ++ (nl1 ++ ";" :: r1) = pc2 ++ (nl2 ++ ";" :: r2) := by
                      exact (List.cons.inj (List.append_cancel_left htail2)).2
                    obtain ⟨rfl, rfl⟩ := ih "prec_const" pc1 pc2 (nl1 ++ ";" :: r1) (nl2 ++ ";" :: r2) tpc1 tpc2
                      (by have := treeSize_pos tbs1; have := treeSize_pos tty1; have := treeSize_pos tnl1
                          have := treeSize_pos tnl2; simp [treeSize] at hsz ⊢; omega) hpc1 hpc2 htail3 trivial trivial
                    have htail4 : nl1 ++ ";" :: r1 = nl2 ++ ";" :: r2 := List.append_cancel_left htail3
                    obtain ⟨rfl, rfl⟩ := ih "nlits" nl1 nl2 (";" :: r1) (";" :: r2) tnl1 tnl2
                      (by have := treeSize_pos tbs1; have := treeSize_pos tty1; have := treeSize_pos tpc1
                          simp [treeSize] at hsz ⊢; omega) hnl1 hnl2 htail4 rfl rfl
                    exact ⟨rfl, rfl⟩
                  · -- statement_sort
                    obtain ⟨m1, _, tm1, _, rfl, rfl, hm1', i1a⟩ := di_nt items1
                    obtain ⟨m2, _, tm2, _, rfl, rfl, hm2', i1b⟩ := di_nt i1a
                    obtain ⟨m3, _, tm3, _, rfl, rfl, hm3', i1c⟩ := di_nt i1b
                    obtain ⟨m4, _, tm4, _, rfl, rfl, hm4', i1d⟩ := di_nt i1c
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨x1, _, _, rfl, rfl, _, i1f⟩ := di_tok i1e
                    obtain ⟨_, rfl, i1g⟩ := di_lit i1f; obtain ⟨rfl, rfl⟩ := di_nil i1g
                    obtain ⟨n1, _, tn1, _, rfl, rfl, hn1', i2a⟩ := di_nt items2
                    obtain ⟨n2, _, tn2, _, rfl, rfl, hn2', i2b⟩ := di_nt i2a
                    obtain ⟨n3, _, tn3, _, rfl, rfl, hn3', i2c⟩ := di_nt i2b
                    obtain ⟨n4, _, tn4, _, rfl, rfl, hn4', i2d⟩ := di_nt i2c
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨x2, _, _, rfl, rfl, _, i2f⟩ := di_tok i2e
                    obtain ⟨_, rfl, i2g⟩ := di_lit i2f; obtain ⟨rfl, rfl⟩ := di_nil i2g
                    have h1_c := mod_pure_cases hm1'; have h2_c := mod_strict_cases hm2'
                    have h3_c := mod_provable_cases hm3'; have h4_c := mod_free_cases hm4'
                    have k1_c := mod_pure_cases hn1'; have k2_c := mod_strict_cases hn2'
                    have k3_c := mod_provable_cases hn3'; have k4_c := mod_free_cases hn4'
                    rcases h1_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases h3_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases k1_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k2_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases k3_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k4_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    (simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq;
                     first | (rcases heq with ⟨_, rfl, _⟩; exact ⟨rfl, rfl⟩)
                           | (rcases heq with ⟨_, _, rfl, _⟩; exact ⟨rfl, rfl⟩)
                           | (rcases heq with ⟨_, _, _, rfl, _⟩; exact ⟨rfl, rfl⟩)
                           | (rcases heq with ⟨_, _, _, _, rfl, _⟩; exact ⟨rfl, rfl⟩)
                           | (rcases heq with ⟨_, _, _, _, _, rfl, _⟩; exact ⟨rfl, rfl⟩)
                           | simp at heq)
                  · -- statement_term
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                    obtain ⟨_, rfl, i1c⟩ := di_lit i1b; obtain ⟨ar1, _, tar1, _, rfl, rfl, har1, i1d⟩ := di_nt i1c
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨rfl, rfl⟩ := di_nil i1e
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                    obtain ⟨_, rfl, i2c⟩ := di_lit i2b; obtain ⟨ar2, _, tar2, _, rfl, rfl, har2, i2d⟩ := di_nt i2c
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨rfl, rfl⟩ := di_nil i2e
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_3, treeSize_node_3] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "tbinders" bs1 bs2 (":" :: (ar1 ++ ";" :: r1)) (":" :: (ar2 ++ ";" :: r2))
                      tbs1 tbs2 (by have := treeSize_pos tar1; have := treeSize_pos tar2; simp [treeSize] at hsz ⊢; omega)
                      hbs1 hbs2 htail rfl rfl
                    have htail2 : ar1 ++ ";" :: r1 = ar2 ++ ";" :: r2 := by
                      exact (List.cons.inj (List.append_cancel_left htail)).2
                    obtain ⟨rfl, rfl⟩ := ih "arrow" ar1 ar2 (";" :: r1) (";" :: r2) tar1 tar2
                      (by have := treeSize_pos tbs1; simp [treeSize] at hsz ⊢; omega)
                      har1 har2 htail2 (Or.inl rfl) (Or.inl rfl)
                    exact ⟨rfl, rfl⟩
                  · -- statement_axiom
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                    obtain ⟨_, rfl, i1c⟩ := di_lit i1b; obtain ⟨ar1, _, tar1, _, rfl, rfl, har1, i1d⟩ := di_nt i1c
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨rfl, rfl⟩ := di_nil i1e
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                    obtain ⟨_, rfl, i2c⟩ := di_lit i2b; obtain ⟨ar2, _, tar2, _, rfl, rfl, har2, i2d⟩ := di_nt i2c
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨rfl, rfl⟩ := di_nil i2e
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_3, treeSize_node_3] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "fbinders" bs1 bs2 (":" :: (ar1 ++ ";" :: r1)) (":" :: (ar2 ++ ";" :: r2))
                      tbs1 tbs2 (by have := treeSize_pos tar1; have := treeSize_pos tar2; simp [treeSize] at hsz ⊢; omega)
                      hbs1 hbs2 htail rfl rfl
                    have htail2 : ar1 ++ ";" :: r1 = ar2 ++ ";" :: r2 := by
                      exact (List.cons.inj (List.append_cancel_left htail)).2
                    obtain ⟨rfl, rfl⟩ := ih "farrow" ar1 ar2 (";" :: r1) (";" :: r2) tar1 tar2
                      (by have := treeSize_pos tbs1; simp [treeSize] at hsz ⊢; omega) har1 har2 htail2 rfl rfl
                    exact ⟨rfl, rfl⟩
                  · -- statement_theorem
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                    obtain ⟨_, rfl, i1c⟩ := di_lit i1b; obtain ⟨ar1, _, tar1, _, rfl, rfl, har1, i1d⟩ := di_nt i1c
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨rfl, rfl⟩ := di_nil i1e
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                    obtain ⟨_, rfl, i2c⟩ := di_lit i2b; obtain ⟨ar2, _, tar2, _, rfl, rfl, har2, i2d⟩ := di_nt i2c
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨rfl, rfl⟩ := di_nil i2e
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_3, treeSize_node_3] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "fbinders" bs1 bs2 (":" :: (ar1 ++ ";" :: r1)) (":" :: (ar2 ++ ";" :: r2))
                      tbs1 tbs2 (by have := treeSize_pos tar1; have := treeSize_pos tar2; simp [treeSize] at hsz ⊢; omega)
                      hbs1 hbs2 htail rfl rfl
                    have htail2 : ar1 ++ ";" :: r1 = ar2 ++ ";" :: r2 := by
                      exact (List.cons.inj (List.append_cancel_left htail)).2
                    obtain ⟨rfl, rfl⟩ := ih "farrow" ar1 ar2 (";" :: r1) (";" :: r2) tar1 tar2
                      (by have := treeSize_pos tbs1; simp [treeSize] at hsz ⊢; omega) har1 har2 htail2 rfl rfl
                    exact ⟨rfl, rfl⟩
                  · -- statement_def_abstract
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                    obtain ⟨_, rfl, i1c⟩ := di_lit i1b; obtain ⟨ar1, _, tar1, _, rfl, rfl, har1, i1d⟩ := di_nt i1c
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨rfl, rfl⟩ := di_nil i1e
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                    obtain ⟨_, rfl, i2c⟩ := di_lit i2b; obtain ⟨ar2, _, tar2, _, rfl, rfl, har2, i2d⟩ := di_nt i2c
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨rfl, rfl⟩ := di_nil i2e
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_3, treeSize_node_3] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "dbinders" bs1 bs2 (":" :: (ar1 ++ ";" :: r1)) (":" :: (ar2 ++ ";" :: r2))
                      tbs1 tbs2 (by have := treeSize_pos tar1; have := treeSize_pos tar2; simp [treeSize] at hsz ⊢; omega)
                      hbs1 hbs2 htail rfl rfl
                    have htail2 : ar1 ++ ";" :: r1 = ar2 ++ ";" :: r2 := by
                      exact (List.cons.inj (List.append_cancel_left htail)).2
                    obtain ⟨rfl, rfl⟩ := ih "arrow" ar1 ar2 (";" :: r1) (";" :: r2) tar1 tar2
                      (by have := treeSize_pos tbs1; simp [treeSize] at hsz ⊢; omega)
                      har1 har2 htail2 (Or.inl rfl) (Or.inl rfl)
                    exact ⟨rfl, rfl⟩
                  · -- statement_def_value
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                    obtain ⟨_, rfl, i1c⟩ := di_lit i1b; obtain ⟨ar1, _, tar1, _, rfl, rfl, har1, i1d⟩ := di_nt i1c
                    obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨m1, _, _, rfl, rfl, _, i1f⟩ := di_tok i1e
                    obtain ⟨_, rfl, i1g⟩ := di_lit i1f; obtain ⟨rfl, rfl⟩ := di_nil i1g
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                    obtain ⟨_, rfl, i2c⟩ := di_lit i2b; obtain ⟨ar2, _, tar2, _, rfl, rfl, har2, i2d⟩ := di_nt i2c
                    obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨m2, _, _, rfl, rfl, _, i2f⟩ := di_tok i2e
                    obtain ⟨_, rfl, i2g⟩ := di_lit i2f; obtain ⟨rfl, rfl⟩ := di_nil i2g
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_4, treeSize_node_4] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "dbinders" bs1 bs2
                      (":" :: (ar1 ++ "=" :: m1 :: ";" :: r1)) (":" :: (ar2 ++ "=" :: m2 :: ";" :: r2))
                      tbs1 tbs2 (by have := treeSize_pos tar1; have := treeSize_pos tar2; simp [treeSize] at hsz ⊢; omega)
                      hbs1 hbs2 htail rfl rfl
                    have htail2 : ar1 ++ "=" :: m1 :: ";" :: r1 = ar2 ++ "=" :: m2 :: ";" :: r2 := by
                      exact (List.cons.inj (List.append_cancel_left htail)).2
                    obtain ⟨rfl, rfl⟩ := ih "arrow" ar1 ar2 ("=" :: m1 :: ";" :: r1) ("=" :: m2 :: ";" :: r2) tar1 tar2
                      (by have := treeSize_pos tbs1; simp [treeSize] at hsz ⊢; omega)
                      har1 har2 htail2 (Or.inr rfl) (Or.inr rfl)
                    have htail3 := List.append_cancel_left htail2
                    obtain ⟨_, htail4⟩ := List.cons.inj htail3; obtain ⟨rfl, _⟩ := List.cons.inj htail4; exact ⟨rfl, rfl⟩
                  · -- statement_input
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨_, rfl, i1b⟩ := di_lit i1a; obtain ⟨is1, _, tis1, _, rfl, rfl, his1, i1c⟩ := di_nt i1b
                    obtain ⟨_, rfl, i1d⟩ := di_lit i1c; obtain ⟨rfl, rfl⟩ := di_nil i1d
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨_, rfl, i2b⟩ := di_lit i2a; obtain ⟨is2, _, tis2, _, rfl, rfl, his2, i2c⟩ := di_nt i2b
                    obtain ⟨_, rfl, i2d⟩ := di_lit i2c; obtain ⟨rfl, rfl⟩ := di_nil i2d
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_2, treeSize_node_2] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "io_items" is1 is2 (";" :: r1) (";" :: r2) tis1 tis2
                      (by simp [treeSize] at hsz; omega) his1 his2 htail rfl rfl
                    exact ⟨rfl, rfl⟩
                  · -- statement_output
                    obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨x1, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                    obtain ⟨_, rfl, i1b⟩ := di_lit i1a; obtain ⟨is1, _, tis1, _, rfl, rfl, his1, i1c⟩ := di_nt i1b
                    obtain ⟨_, rfl, i1d⟩ := di_lit i1c; obtain ⟨rfl, rfl⟩ := di_nil i1d
                    obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨x2, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                    obtain ⟨_, rfl, i2b⟩ := di_lit i2a; obtain ⟨is2, _, tis2, _, rfl, rfl, his2, i2c⟩ := di_nt i2b
                    obtain ⟨_, rfl, i2d⟩ := di_lit i2c; obtain ⟨rfl, rfl⟩ := di_nil i2d
                    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                    obtain ⟨rfl, htail⟩ := heq
                    rw [treeSize_node_2, treeSize_node_2] at hsz
                    obtain ⟨rfl, rfl⟩ := ih "io_items" is1 is2 (";" :: r1) (";" :: r2) tis1 tis2
                      (by simp [treeSize] at hsz; omega) his1 his2 htail rfl rfl
                    exact ⟨rfl, rfl⟩
                · -- Off-diagonal 1: delimiter_both vs delimiter_lr
                  have hp1_eq : p1 = { label := "statement_delimiter_both", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_delimiter_both" →
                      q = { label := "statement_delimiter_both", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .lit ";"] } by decide +kernel) p1 hm1 hl1
                  have hp2_eq : p2 = { label := "statement_delimiter_lr", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_delimiter_lr" →
                      q = { label := "statement_delimiter_lr", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"] } by decide +kernel) p2 hm2 hl2
                  subst hp1_eq; subst hp2_eq
                  obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨_, _, _, rfl, _, _, i1'⟩ := di_tok i1
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1'; obtain ⟨rfl, _⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨_, _, _, rfl, _, _, i2'⟩ := di_tok i2
                  obtain ⟨rt2, _, _, rfl, _, hrt2, _⟩ := di_tok i2'
                  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
                  obtain ⟨_, hsem, _⟩ := heq; subst hsem
                  simp [inSortUtf8, mathTok_false_of_punct.1] at hrt2
                · -- Off-diagonal 2: delimiter_lr vs delimiter_both
                  have hp1_eq : p1 = { label := "statement_delimiter_lr", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_delimiter_lr" →
                      q = { label := "statement_delimiter_lr", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"] } by decide +kernel) p1 hm1 hl1
                  have hp2_eq : p2 = { label := "statement_delimiter_both", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_delimiter_both" →
                      q = { label := "statement_delimiter_both", lhs := "statement", rhs := [.lit "delimiter", .tok "math_tok", .lit ";"] } by decide +kernel) p2 hm2 hl2
                  subst hp1_eq; subst hp2_eq
                  obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨_, _, _, rfl, _, _, i1'⟩ := di_tok i1
                  obtain ⟨rt1, _, _, rfl, _, hrt1, _⟩ := di_tok i1'
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨_, _, _, rfl, _, _, i2'⟩ := di_tok i2
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2'; obtain ⟨rfl, _⟩ := di_nil i2e
                  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
                  obtain ⟨_, hsem, _⟩ := heq; subst hsem
                  simp [inSortUtf8, mathTok_false_of_punct.1] at hrt1
                · -- Off-diagonal 3: def_abstract vs def_value
                  have hp1_eq : p1 = { label := "statement_def_abstract", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_def_abstract" →
                      q = { label := "statement_def_abstract", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"] } by decide +kernel) p1 hm1 hl1
                  have hp2_eq : p2 = { label := "statement_def_value", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_def_value" →
                      q = { label := "statement_def_value", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"] } by decide +kernel) p2 hm2 hl2
                  subst hp1_eq; subst hp2_eq
                  obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨_, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                  obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                  obtain ⟨_, rfl, i1c⟩ := di_lit i1b; obtain ⟨ar1, _, tar1, _, rfl, rfl, har1, i1d⟩ := di_nt i1c
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨rfl, rfl⟩ := di_nil i1e
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨_, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                  obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                  obtain ⟨_, rfl, i2c⟩ := di_lit i2b; obtain ⟨ar2, _, tar2, _, rfl, rfl, har2, i2d⟩ := di_nt i2c
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨m2, _, _, rfl, rfl, _, i2f⟩ := di_tok i2e
                  obtain ⟨_, rfl, i2g⟩ := di_lit i2f; obtain ⟨rfl, rfl⟩ := di_nil i2g
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  obtain ⟨rfl, htail⟩ := heq
                  rw [treeSize_node_3, treeSize_node_4] at hsz
                  obtain ⟨rfl, _⟩ := ih "dbinders" bs1 bs2
                    (":" :: (ar1 ++ ";" :: r1)) (":" :: (ar2 ++ "=" :: m2 :: ";" :: r2))
                    tbs1 tbs2 (by have := treeSize_pos tar1; have := treeSize_pos tar2; simp [treeSize] at hsz ⊢; omega)
                    hbs1 hbs2 htail rfl rfl
                  have htail2 : ar1 ++ ";" :: r1 = ar2 ++ "=" :: m2 :: ";" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left htail)).2
                  obtain ⟨rfl, _⟩ := ih "arrow" ar1 ar2 (";" :: r1) ("=" :: m2 :: ";" :: r2) tar1 tar2
                    (by have := treeSize_pos tbs1; simp [treeSize] at hsz ⊢; omega)
                    har1 har2 htail2 (Or.inl rfl) (Or.inr rfl)
                  have hbad := List.append_cancel_left htail2; simp at hbad
                · -- Off-diagonal 4: def_value vs def_abstract
                  have hp1_eq : p1 = { label := "statement_def_value", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_def_value" →
                      q = { label := "statement_def_value", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit "=", .tok "math_tok", .lit ";"] } by decide +kernel) p1 hm1 hl1
                  have hp2_eq : p2 = { label := "statement_def_abstract", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"] } :=
                    (show ∀ q ∈ prodsOfLhs "statement", q.label = "statement_def_abstract" →
                      q = { label := "statement_def_abstract", lhs := "statement", rhs := [.lit "def", .tok "id_tok", .nt "dbinders", .lit ":", .nt "arrow", .lit ";"] } by decide +kernel) p2 hm2 hl2
                  subst hp1_eq; subst hp2_eq
                  obtain ⟨_, rfl, i1⟩ := di_lit items1; obtain ⟨_, _, _, rfl, rfl, _, i1a⟩ := di_tok i1
                  obtain ⟨bs1, _, tbs1, _, rfl, rfl, hbs1, i1b⟩ := di_nt i1a
                  obtain ⟨_, rfl, i1c⟩ := di_lit i1b; obtain ⟨ar1, _, tar1, _, rfl, rfl, har1, i1d⟩ := di_nt i1c
                  obtain ⟨_, rfl, i1e⟩ := di_lit i1d; obtain ⟨m1, _, _, rfl, rfl, _, i1f⟩ := di_tok i1e
                  obtain ⟨_, rfl, i1g⟩ := di_lit i1f; obtain ⟨rfl, rfl⟩ := di_nil i1g
                  obtain ⟨_, rfl, i2⟩ := di_lit items2; obtain ⟨_, _, _, rfl, rfl, _, i2a⟩ := di_tok i2
                  obtain ⟨bs2, _, tbs2, _, rfl, rfl, hbs2, i2b⟩ := di_nt i2a
                  obtain ⟨_, rfl, i2c⟩ := di_lit i2b; obtain ⟨ar2, _, tar2, _, rfl, rfl, har2, i2d⟩ := di_nt i2c
                  obtain ⟨_, rfl, i2e⟩ := di_lit i2d; obtain ⟨rfl, rfl⟩ := di_nil i2e
                  simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
                  obtain ⟨rfl, htail⟩ := heq
                  rw [treeSize_node_4, treeSize_node_3] at hsz
                  obtain ⟨rfl, _⟩ := ih "dbinders" bs1 bs2
                    (":" :: (ar1 ++ "=" :: m1 :: ";" :: r1)) (":" :: (ar2 ++ ";" :: r2))
                    tbs1 tbs2 (by have := treeSize_pos tar1; have := treeSize_pos tar2; simp [treeSize] at hsz ⊢; omega)
                    hbs1 hbs2 htail rfl rfl
                  have htail2 : ar1 ++ "=" :: m1 :: ";" :: r1 = ar2 ++ ";" :: r2 := by
                    exact (List.cons.inj (List.append_cancel_left htail)).2
                  obtain ⟨rfl, _⟩ := ih "arrow" ar1 ar2 ("=" :: m1 :: ";" :: r1) (";" :: r2) tar1 tar2
                    (by have := treeSize_pos tbs1; simp [treeSize] at hsz ⊢; omega)
                    har1 har2 htail2 (Or.inr rfl) (Or.inl rfl)
                  have hbad := List.append_cancel_left htail2; simp at hbad
              -- 25. mm0_file
              · rw [hL] at hm1 hm2 hf1 hf2
                rw [show prodsOfLhs "mm0_file" =
                  [{ label := "file_empty", lhs := "mm0_file", rhs := [] },
                   { label := "file_more", lhs := "mm0_file", rhs := [.nt "statement", .nt "mm0_file"] }]
                  by decide] at hm1 hm2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · obtain ⟨rfl, rfl⟩ := di_nil items1; obtain ⟨rfl, rfl⟩ := di_nil items2; exact ⟨rfl, rfl⟩
                · obtain ⟨rfl, rfl⟩ := di_nil items1
                  obtain ⟨st2, _, _, _, rfl, _, hst2, _⟩ := di_nt items2
                  have hr1 : r1 = [] := List.head?_eq_none_iff.mp hf1; subst hr1
                  have hne := statement_nonempty hst2
                  cases st2 with
                  | nil => exact absurd rfl hne
                  | cons _ _ => simp at heq
                · obtain ⟨a1, _, _, _, rfl, _, ha1, _⟩ := di_nt items1
                  obtain ⟨rfl, rfl⟩ := di_nil items2
                  have hr2 : r2 = [] := List.head?_eq_none_iff.mp hf2; subst hr2
                  have hne := statement_nonempty ha1
                  cases a1 with
                  | nil => exact absurd rfl hne
                  | cons _ _ => simp at heq
                · obtain ⟨a1, _, ta1, _, rfl, rfl, ha1, i1⟩ := di_nt items1
                  obtain ⟨b1, _, tb1, _, rfl, rfl, hb1, i1'⟩ := di_nt i1; obtain ⟨rfl, rfl⟩ := di_nil i1'
                  obtain ⟨a2, _, ta2, _, rfl, rfl, ha2, i2⟩ := di_nt items2
                  obtain ⟨b2, _, tb2, _, rfl, rfl, hb2, i2'⟩ := di_nt i2; obtain ⟨rfl, rfl⟩ := di_nil i2'
                  simp only [List.append_nil, List.append_assoc] at heq
                  rw [treeSize_node_2, treeSize_node_2] at hsz
                  obtain ⟨rfl, rfl⟩ := ih "statement" a1 a2 (b1 ++ r1) (b2 ++ r2) ta1 ta2
                    (by have := treeSize_pos tb1; have := treeSize_pos tb2; omega) ha1 ha2 heq trivial trivial
                  have htail := List.append_cancel_left heq
                  obtain ⟨rfl, rfl⟩ := ih "mm0_file" b1 b2 r1 r2 tb1 tb2
                    (by have := treeSize_pos ta1; omega) hb1 hb2 htail hf1 hf2
                  exact ⟨rfl, rfl⟩

/-- **Stage 1 Whole-File Unambiguity:** any token stream has at most one Stage 1 parse tree
under `mm0Stage1Grammar` (all 66 productions of `MM0Syntax.module`). -/
theorem stage1_file_derives_unique (toks : List String) (t1 t2 : Tree)
    (h1 : Derives mm0Stage1Grammar "mm0_file" toks t1)
    (h2 : Derives mm0Stage1Grammar "mm0_file" toks t2) :
    t1 = t2 := by
  have heq : toks ++ ([] : List String) = toks ++ [] := rfl
  exact (stage1_derives_prefix_unique "mm0_file" toks toks [] [] t1 t2 h1 h2 heq rfl rfl).2

/-- **Stage 1 Unambiguity on `SpecCorrespondence.setting.grammar`:** direct specialization
to the exact grammar of `MM0Syntax.module` (`SpecCorrespondence.check_iff` / `reader_sound`). -/
theorem specCorrespondence_file_derives_unique (toks : List String) (t1 t2 : Tree)
    (h1 : Derives SpecCorrespondence.setting.grammar "mm0_file" toks t1)
    (h2 : Derives SpecCorrespondence.setting.grammar "mm0_file" toks t2) :
    t1 = t2 :=
  stage1_file_derives_unique toks t1 t2
    (specCorrespondence_derives_to_stage1 h1)
    (specCorrespondence_derives_to_stage1 h2)

/-- **Combined Stage 0/1 Byte-to-Tree Uniqueness:** any `.mm0` byte stream determines at most
one token stream and at most one Stage 1 parse tree. -/
theorem stage1_bytes_tree_unique (bs : List UInt8) (toks1 toks2 : List String) (t1 t2 : Tree)
    (hl1 : LexesTo bs toks1) (hd1 : Derives mm0Stage1Grammar "mm0_file" toks1 t1)
    (hl2 : LexesTo bs toks2) (hd2 : Derives mm0Stage1Grammar "mm0_file" toks2 t2) :
    toks1 = toks2 ∧ t1 = t2 := by
  have htoks : toks1 = toks2 := lexesTo_unique hl1 hl2
  subst htoks
  exact ⟨rfl, stage1_file_derives_unique toks1 t1 t2 hd1 hd2⟩

/-! ## Section 5: Total (Non-`partial`) Stage 1 AST Decoding -/

/-- A variable binder in Stage 1 concrete syntax (`bound = true` for `{...}`, `false` for `(...)`;
`dummy = true` for `.x`). -/
structure RawBinder where
  name : Option String
  sort : String
  bound : Bool
  deps : List String
  dummy : Bool
  deriving DecidableEq, Repr

/-- A binder group of a declaration: variables or hypotheses sharing one math string. -/
inductive RawGroup where
  | vars (bs : List RawBinder)
  | hyps (count : Nat) (math : String)
  deriving DecidableEq, Repr

/-- An arrow-type item: either a `sort deps` type or an assertion formula `$ ... $`. -/
inductive RawArrowItem where
  | type (sort : String) (deps : List String)
  | formula (math : String)
  deriving DecidableEq, Repr

/-- A Stage 1 precedence token (`0 | [1-9][0-9]* | max`). -/
inductive RawPrec where
  | num (n : Nat)
  | max
  deriving DecidableEq, Repr

/-- A Stage 1 notation literal after the head constant. -/
inductive RawNLit where
  | const (math : String) (prec : RawPrec)
  | var (name : String)
  deriving DecidableEq, Repr

/-- A decoded Stage 1 `.mm0` statement (exact algebraic image of `MM0Syntax.module`). -/
inductive RawStmt where
  | sort (name : String) (isPure isStrict isProvable isFree : Bool)
  | term (name : String) (groups : List RawGroup) (arrow : List RawArrowItem)
  | def_ (name : String) (groups : List RawGroup) (arrow : List RawArrowItem) (value : Option String)
  | axiom_ (name : String) (groups : List RawGroup) (arrow : List RawArrowItem)
  | theorem_ (name : String) (groups : List RawGroup) (arrow : List RawArrowItem)
  | delimiter (left right : String)
  | prefix_ (term : String) (math : String) (prec : RawPrec)
  | infix_ (right : Bool) (term : String) (math : String) (prec : RawPrec)
  | coercion (term src tgt : String)
  | notation (term : String) (groups : List RawGroup) (retSort : String) (retDeps : List String)
      (headMath : String) (headPrec : RawPrec) (lits : List RawNLit)
  | input_ (kind : String)
  | output_ (kind : String)
  deriving DecidableEq, Repr

def decodeLeaf (want : String) : Tree → Option String
  | .leaf c x => if c == want then some x else none
  | .node _ _ => none

def decodeIds : Tree → Option (List String)
  | .node "ids_empty" [] => some []
  | .node "ids_more" [x, rest] => do pure ((← decodeLeaf "id_tok" x) :: (← decodeIds rest))
  | _ => none

def decodeBids : Tree → Option (List (Option String))
  | .node "bids_empty" [] => some []
  | .node "bids_more" [x, rest] => do pure (some (← decodeLeaf "id_tok" x) :: (← decodeBids rest))
  | .node "bids_blank" [rest] => do pure (none :: (← decodeBids rest))
  | _ => none

def decodeTyp : Tree → Option (String × List String)
  | .node "typ_deps" [s, ds] => do pure (← decodeLeaf "id_tok" s, ← decodeIds ds)
  | _ => none

def decodeArrow : Tree → Option (List RawArrowItem)
  | .node "arrow_last" [t] => do let (s, d) ← decodeTyp t; pure [.type s d]
  | .node "arrow_more" [t, rest] => do let (s, d) ← decodeTyp t; pure (.type s d :: (← decodeArrow rest))
  | _ => none

def decodeFArrow : Tree → Option (List RawArrowItem)
  | .node "farrow_last" [m] => do pure [.formula (← decodeLeaf "math_tok" m)]
  | .node "farrow_type" [t, rest] => do let (s, d) ← decodeTyp t; pure (.type s d :: (← decodeFArrow rest))
  | .node "farrow_hyp" [m, rest] => do pure (.formula (← decodeLeaf "math_tok" m) :: (← decodeFArrow rest))
  | _ => none

def decodeTBinder : Tree → Option RawGroup
  | .node "tbinder_bound" [xs, t] => do
      let (s, d) ← decodeTyp t
      pure (.vars ((← decodeIds xs).map fun x => ⟨some x, s, true, d, false⟩))
  | .node "tbinder_regular" [xs, t] => do
      let (s, d) ← decodeTyp t
      pure (.vars ((← decodeBids xs).map fun x => ⟨x, s, false, d, false⟩))
  | _ => none

def decodeTBinders : Tree → Option (List RawGroup)
  | .node "tbinders_empty" [] => some []
  | .node "tbinders_more" [g, rest] => do pure ((← decodeTBinder g) :: (← decodeTBinders rest))
  | _ => none

def decodeFBinder : Tree → Option RawGroup
  | .node "fbinder_bound" [xs, t] => do
      let (s, d) ← decodeTyp t
      pure (.vars ((← decodeIds xs).map fun x => ⟨some x, s, true, d, false⟩))
  | .node "fbinder_regular" [xs, t] => do
      let (s, d) ← decodeTyp t
      pure (.vars ((← decodeBids xs).map fun x => ⟨x, s, false, d, false⟩))
  | .node "fbinder_hyp" [xs, m] => do
      pure (.hyps (← decodeBids xs).length (← decodeLeaf "math_tok" m))
  | _ => none

def decodeFBinders : Tree → Option (List RawGroup)
  | .node "fbinders_empty" [] => some []
  | .node "fbinders_more" [g, rest] => do pure ((← decodeFBinder g) :: (← decodeFBinders rest))
  | _ => none

def decodeDummyId : Tree → Option (Option String × Bool)
  | .node "dummy_dot" [x] => do pure (some (← decodeLeaf "id_tok" x), true)
  | .node "dummy_plain" [x] => do pure (some (← decodeLeaf "id_tok" x), false)
  | .node "dummy_blank" [] => some (none, false)
  | _ => none

def decodeDummyIds : Tree → Option (List (Option String × Bool))
  | .node "dummy_ids_empty" [] => some []
  | .node "dummy_ids_more" [d, rest] => do pure ((← decodeDummyId d) :: (← decodeDummyIds rest))
  | _ => none

def decodeDBinder : Tree → Option RawGroup
  | .node "dbinder_bound" [xs, t] => do
      let (s, d) ← decodeTyp t
      pure (.vars ((← decodeDummyIds xs).map fun (n, dum) => ⟨n, s, true, d, dum⟩))
  | .node "dbinder_regular" [xs, t] => do
      let (s, d) ← decodeTyp t
      pure (.vars ((← decodeDummyIds xs).map fun (n, dum) => ⟨n, s, false, d, dum⟩))
  | _ => none

def decodeDBinders : Tree → Option (List RawGroup)
  | .node "dbinders_empty" [] => some []
  | .node "dbinders_more" [g, rest] => do pure ((← decodeDBinder g) :: (← decodeDBinders rest))
  | _ => none

def decodePrec : Tree → Option RawPrec
  | .node "prec_number" [n] => do
      let s ← decodeLeaf "num_tok" n
      let k ← s.toNat?
      pure (.num k)
  | .node "prec_zero" [] => some (.num 0)
  | .node "prec_max" [] => some .max
  | _ => none

def decodePrecConst : Tree → Option (String × RawPrec)
  | .node "prec_const_one" [m, p] => do pure (← decodeLeaf "math_tok" m, ← decodePrec p)
  | _ => none

def decodeNLit : Tree → Option RawNLit
  | .node "nlit_const" [c] => do let (m, p) ← decodePrecConst c; pure (.const m p)
  | .node "nlit_var" [x] => do pure (.var (← decodeLeaf "id_tok" x))
  | _ => none

def decodeNLits : Tree → Option (List RawNLit)
  | .node "nlits_empty" [] => some []
  | .node "nlits_more" [l, rest] => do pure ((← decodeNLit l) :: (← decodeNLits rest))
  | _ => none

def decodeFlag (yes no : String) : Tree → Option Bool
  | .node l [] => if l == yes then some true else if l == no then some false else none
  | _ => none

def decodeStmt : Tree → Option RawStmt
  | .node "statement_sort" [mp, ms, mv, mf, n] => do
      pure (.sort (← decodeLeaf "id_tok" n)
        (← decodeFlag "pure_yes" "pure_no" mp)
        (← decodeFlag "strict_yes" "strict_no" ms)
        (← decodeFlag "provable_yes" "provable_no" mv)
        (← decodeFlag "free_yes" "free_no" mf))
  | .node "statement_term" [n, bs, a] => do
      pure (.term (← decodeLeaf "id_tok" n) (← decodeTBinders bs) (← decodeArrow a))
  | .node "statement_axiom" [n, bs, a] => do
      pure (.axiom_ (← decodeLeaf "id_tok" n) (← decodeFBinders bs) (← decodeFArrow a))
  | .node "statement_theorem" [n, bs, a] => do
      pure (.theorem_ (← decodeLeaf "id_tok" n) (← decodeFBinders bs) (← decodeFArrow a))
  | .node "statement_def_abstract" [n, bs, a] => do
      pure (.def_ (← decodeLeaf "id_tok" n) (← decodeDBinders bs) (← decodeArrow a) none)
  | .node "statement_def_value" [n, bs, a, v] => do
      pure (.def_ (← decodeLeaf "id_tok" n) (← decodeDBinders bs) (← decodeArrow a)
        (some (← decodeLeaf "math_tok" v)))
  | .node "statement_delimiter_both" [m] => do
      let s ← decodeLeaf "math_tok" m; pure (.delimiter s s)
  | .node "statement_delimiter_lr" [l, r] => do
      pure (.delimiter (← decodeLeaf "math_tok" l) (← decodeLeaf "math_tok" r))
  | .node "statement_prefix" [n, m, p] => do
      pure (.prefix_ (← decodeLeaf "id_tok" n) (← decodeLeaf "math_tok" m) (← decodePrec p))
  | .node "statement_infixl" [n, m, p] => do
      pure (.infix_ false (← decodeLeaf "id_tok" n) (← decodeLeaf "math_tok" m) (← decodePrec p))
  | .node "statement_infixr" [n, m, p] => do
      pure (.infix_ true (← decodeLeaf "id_tok" n) (← decodeLeaf "math_tok" m) (← decodePrec p))
  | .node "statement_coercion" [n, a, b] => do
      pure (.coercion (← decodeLeaf "id_tok" n) (← decodeLeaf "id_tok" a) (← decodeLeaf "id_tok" b))
  | .node "statement_notation" [n, bs, ty, hd, lits] => do
      let (rs, rd) ← decodeTyp ty
      let (hm, hp) ← decodePrecConst hd
      pure (.notation (← decodeLeaf "id_tok" n) (← decodeTBinders bs) rs rd hm hp (← decodeNLits lits))
  | .node "statement_input" [k, _] => do pure (.input_ (← decodeLeaf "id_tok" k))
  | .node "statement_output" [k, _] => do pure (.output_ (← decodeLeaf "id_tok" k))
  | _ => none

def decodeFileTree : Tree → Option (List RawStmt)
  | .node "file_empty" [] => some []
  | .node "file_more" [st, rest] => do pure ((← decodeStmt st) :: (← decodeFileTree rest))
  | _ => none

/-- Stage 1 declarative byte-to-statement relation. -/
def Stage1Reads (bs : List UInt8) (stmts : List RawStmt) : Prop :=
  ∃ toks t, Stage1ValidLex bs toks ∧
    Derives mm0Stage1Grammar "mm0_file" toks t ∧
    decodeFileTree t = some stmts

/-- **Stage 1 Byte-to-Statements Uniqueness:** any `.mm0` byte stream determines at most one
Stage 1 statement sequence. -/
theorem stage1Reads_unique {bs : List UInt8} {s1 s2 : List RawStmt}
    (h1 : Stage1Reads bs s1) (h2 : Stage1Reads bs s2) : s1 = s2 := by
  obtain ⟨toks1, t1, ⟨_, _, hl1⟩, hd1, hdec1⟩ := h1
  obtain ⟨toks2, t2, ⟨_, _, hl2⟩, hd2, hdec2⟩ := h2
  obtain ⟨_, rfl⟩ := stage1_bytes_tree_unique bs toks1 toks2 t1 t2 hl1 hd1 hl2 hd2
  rw [hdec1] at hdec2
  exact Option.some.inj hdec2

/-! ## Section 6: Positive and Negative Controls -/

def strBytes (s : String) : List UInt8 :=
  s.toUTF8.toList

/-- Positive control 1: `provable sort wff;` with valid UTF-8 comment `-- café ⊢` and
pseudo-keyword identifier `sort sort;` lexes, derives, and decodes cleanly. -/
theorem ctrl_stage1_positive_sort_and_utf8_comment :
    let bs := strBytes "-- caf\u00e9 \u22a2\nprovable sort wff; sort sort;"
    specCheckBytes bs = true ∧
    stage1Lex? bs = some ["provable", "sort", "wff", ";", "sort", "sort", ";"] ∧
    let t : Tree :=
      .node "file_more"
        [ .node "statement_sort"
            [.node "pure_no" [], .node "strict_no" [], .node "provable_yes" [], .node "free_no" [],
             .leaf "id_tok" "wff"],
          .node "file_more"
            [ .node "statement_sort"
                [.node "pure_no" [], .node "strict_no" [], .node "provable_no" [], .node "free_no" [],
                 .leaf "id_tok" "sort"],
              .node "file_empty" [] ] ]
    check mm0Stage1Grammar "mm0_file" ["provable", "sort", "wff", ";", "sort", "sort", ";"] t = true ∧
    decodeFileTree t = some [.sort "wff" false false true false, .sort "sort" false false false false] := by
  decide +kernel

/-- Positive control 2: math string containing valid multi-byte UTF-8 (`⊢`) checks under
`mm0Stage1Grammar`. -/
theorem ctrl_stage1_positive_utf8_math :
    let bs := strBytes "axiom a1: $ x \u22a2 y $;"
    let m := bytesToRawString (strBytes "$ x \u22a2 y $")
    specCheckBytes bs = true ∧
    stage1Lex? bs = some ["axiom", "a1", ":", m, ";"] ∧
    check mm0Stage1Grammar "statement" ["axiom", "a1", ":", m, ";"]
      (.node "statement_axiom" [.leaf "id_tok" "a1", .node "fbinders_empty" [],
        .node "farrow_last" [.leaf "math_tok" m]]) = true := by
  decide +kernel

/-- Negative controls: leading zero (`01`), unclosed math string, forbidden tab, and
out-of-order sort modifiers (`provable strict sort wff;`) are all refused. -/
theorem ctrl_stage1_negatives :
    stage1Lex? (strBytes "infixr im: $->$ prec 01;") = none ∧
    stage1Lex? (strBytes "axiom a: $ unclosed") = none ∧
    specCheckBytes (strBytes "sort wff\t;") = false ∧
    check mm0Stage1Grammar "statement" ["provable", "strict", "sort", "wff", ";"]
      (.node "statement_sort"
        [.node "pure_no" [], .node "strict_yes" [], .node "provable_yes" [], .node "free_no" [],
         .leaf "id_tok" "wff"]) = false := by
  decide +kernel

end Mettapedia.Languages.MM0.SpecGrammarStage1
