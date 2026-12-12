module

public import Mettapedia.Languages.MM0.SpecParserSoundness.Pratt

public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Pratt
import all Mettapedia.Languages.MM0.SpecParserSoundness.Pratt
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
@[expose] public section

/-!
# `MM0Spec.module` Soundness: Outer Lexer, `SpecStateRefines`, and Simple Statements
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MM0.SpecParserSoundness

open Mettapedia.GSLT.Readers.SLR (Sym Prod)
open Mettapedia.GSLT.Readers.TreeCheck (Tree Grammar Derives DerivesItems check)
open Mettapedia.GSLT.Readers.MM0.Math
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness

/-! ## Section 5: Full Outer Byte Reader, Statement Parsers & Closed End-to-End Soundness -/

/-! ### Section 5a: Stage 0 Byte Validity & Outer Lexer (`MM0Spec.module` lines 1545–1675) -/

/-- Stage 0 byte validity invariant preserved across every outer lexer step. -/
def BytesValid (bs : List UInt8) : Prop :=
  ValidUtf8 bs ∧ ∀ b ∈ bs, b ≠ 0 ∧ isForbiddenWs b = false

theorem bytesValid_of_specCheckBytes {bs : List UInt8} (h : specCheckBytes bs = true) :
    BytesValid bs :=
  specCheckBytes_sound bs h

theorem bytesValid_cons_ascii {b : UInt8} {rest : List UInt8}
    (hb : b < 0x80) (h : BytesValid (b :: rest)) : BytesValid rest := by
  have ⟨_, hutf⟩ := validUtf8_split_ascii (pre := []) hb h.1
  exact ⟨hutf, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩

theorem bytesValid_append_ascii {pre suf : List UInt8} {sep : UInt8}
    (hsep : sep < 0x80) (h : BytesValid (pre ++ sep :: suf)) :
    BytesValid pre ∧ BytesValid suf := by
  have ⟨hp, hs⟩ := validUtf8_split_ascii hsep h.1
  exact ⟨⟨hp, fun x hx => h.2 x (List.mem_append_left _ hx)⟩,
         ⟨hs, fun x hx => h.2 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))⟩⟩

theorem bytesValid_drop_ascii {pre suf : List UInt8}
    (hpre : ∀ b ∈ pre, b < 0x80) (h : BytesValid (pre ++ suf)) : BytesValid suf := by
  induction pre with
  | nil => exact h
  | cons b rest ih =>
      exact ih (fun x hx => hpre x (List.mem_cons_of_mem _ hx))
        (bytesValid_cons_ascii (hpre b List.mem_cons_self) h)

private theorem specCheckNul_complete {bs : List UInt8} (h : ∀ b ∈ bs, b ≠ 0) :
    specCheckNul bs = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [specCheckNul, Bool.and_eq_true, bne_iff_ne]
      exact ⟨h b List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem specCheckBytes_complete {bs : List UInt8} (h : BytesValid bs) :
    specCheckBytes bs = true := by
  unfold specCheckBytes
  rw [specCheckNul_complete (fun b hb => (h.2 b hb).1),
      specCheckUtf8_complete h.1 (fun b hb => (h.2 b hb).2)]
  rfl

private theorem map_uint8_char_id (xs : List UInt8) :
    (xs.map fun b => Char.ofNat b.toNat).map (fun ch => UInt8.ofNat ch.toNat) = xs := by
  induction xs with
  | nil => rfl
  | cons b r ih =>
      simp only [List.map_cons, char_ofNat_uint8_toNat, UInt8.ofNat_toNat]
      exact congrArg (b :: ·) ih

theorem bytesValid_mathTok {inner after : List UInt8}
    (hv : BytesValid (0x24 :: inner ++ 0x24 :: after))
    (hnoDol : ∀ b ∈ inner, b ≠ 0x24) :
    BytesValid after ∧ isMathTokUtf8 (bytesToRawString (0x24 :: inner ++ [0x24])) = true := by
  have hv1 : BytesValid (inner ++ 0x24 :: after) :=
    bytesValid_cons_ascii (by decide : (0x24 : UInt8) < 0x80) hv
  have ⟨hvIn, hvAf⟩ := bytesValid_append_ascii (by decide : (0x24 : UInt8) < 0x80) hv1
  refine ⟨hvAf, ?_⟩
  have hvTok : BytesValid (0x24 :: inner ++ [0x24]) := by
    refine ⟨.ascii (by decide) (validUtf8_append hvIn.1 (.ascii (by decide) .nil)), fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hrest
    · decide
    · rcases List.mem_append.mp hrest with hin | hend
      · exact hvIn.2 b hin
      · rw [List.mem_singleton] at hend; subst hend; decide
  have hchk := specCheckBytes_complete hvTok
  unfold isMathTokUtf8 bytesToRawString
  rw [String.toList_ofList]
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil]
  have hchar24 : Char.ofNat (0x24 : UInt8).toNat = '$' := rfl
  rw [hchar24]
  have hlast : (inner.map (fun b => Char.ofNat b.toNat) ++ ['$']).getLast? = some '$' := by
    rw [List.getLast?_concat]
  have hdrop : (inner.map (fun b => Char.ofNat b.toNat) ++ ['$']).dropLast =
      inner.map (fun b => Char.ofNat b.toNat) := List.dropLast_concat
  have hall : (inner.map (fun b => Char.ofNat b.toNat)).all (fun ch => ch != '$' && ch.toNat < 256) = true := by
    rw [List.all_eq_true]
    intro ch hch
    rw [List.mem_map] at hch
    rcases hch with ⟨b, hb, rfl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨?_, by rw [char_ofNat_uint8_toNat]; exact b.toNat_lt⟩
    intro heq
    have hnat := congrArg Char.toNat heq
    rw [char_ofNat_uint8_toNat] at hnat
    exact hnoDol b hb (uint8_eq_of_toNat hnat)
  simp only [beq_self_eq_true, hlast, hdrop, hall, Bool.and_self, Bool.true_and, map_uint8_char_id]
  exact hchk

/-- Exact transcription of `bytes.drop-non-nl` (`MM0Spec.module` lines 1445–1448). -/
def dropNonNl : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if b == 0x0A then b :: rest else dropNonNl rest

private theorem dropNonNl_spec (bs : List UInt8) :
    (dropNonNl bs = [] ∧ ∀ b ∈ bs, b ≠ 0x0A) ∨
    ∃ pre after, bs = pre ++ 0x0A :: after ∧ (∀ b ∈ pre, b ≠ 0x0A) ∧
      dropNonNl bs = 0x0A :: after ∧ after.length < bs.length := by
  induction bs with
  | nil => exact Or.inl ⟨rfl, fun _ h => by cases h⟩
  | cons b rest ih =>
      unfold dropNonNl
      by_cases hnl : (b == 0x0A) = true
      · have hb : b = 0x0A := eq_of_beq hnl
        subst hb
        exact Or.inr ⟨[], rest, rfl, (fun _ h => by cases h), by simp, by simp⟩
      · have hne : b ≠ 0x0A := fun h => hnl (by subst h; rfl)
        simp only [hnl]
        rcases ih with ⟨hnil, hall⟩ | ⟨pre, after, hEq, hpre, hdrop, hlt⟩
        · refine Or.inl ⟨hnil, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hne
          · exact hall x hx'
        · refine Or.inr ⟨b :: pre, after, by simp [hEq], (fun x hx => ?_), hdrop, by simp; omega⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hne
          · exact hpre x hx'

private theorem wsMath_outer_spec (bs : List UInt8) :
    (wsMath bs).length ≤ bs.length ∧
    (BytesValid bs → BytesValid (wsMath bs)) ∧
    (∀ toks, LexesTo (wsMath bs) toks → LexesTo bs toks) := by
  induction bs with
  | nil => exact ⟨Nat.le_refl _, id, fun _ h => h⟩
  | cons b rest ih =>
      unfold wsMath
      by_cases hb : isBlankByte b = true
      · simp only [hb, ↓reduceIte]
        have hlt80 : b < 0x80 := by
          unfold isBlankByte at hb
          simp only [Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb with rfl | rfl <;> decide
        refine ⟨by have := ih.1; simp; omega, fun hv => ih.2.1 (bytesValid_cons_ascii hlt80 hv),
          fun toks h => .blank hb (ih.2.2 toks h)⟩
      · simp only [hb]
        exact ⟨Nat.le_refl _, id, fun _ h => h⟩

/-- Exact transcription of `ws` (`MM0Spec.module` lines 1545–1561): skips `0x20`/`0x0A` blanks
and `-- ...` line comments. -/
def wsOuterLoop : Nat → List UInt8 → List UInt8
  | 0, bs => bs
  | fuel + 1, bs =>
      match wsMath bs with
      | b1 :: b2 :: rest =>
          if b1 == 0x2D && b2 == 0x2D then
            match dropNonNl rest with
            | [] => []
            | _ :: afterNl => wsOuterLoop fuel afterNl
          else b1 :: b2 :: rest
      | rest => rest

def wsOuter (bs : List UInt8) : List UInt8 :=
  wsOuterLoop (bs.length + 1) bs

private theorem wsOuterLoop_spec :
    ∀ fuel bs,
      (wsOuterLoop fuel bs).length ≤ bs.length ∧
      (BytesValid bs → BytesValid (wsOuterLoop fuel bs)) ∧
      (∀ toks, LexesTo (wsOuterLoop fuel bs) toks → LexesTo bs toks)
  | 0, bs => ⟨Nat.le_refl _, id, fun _ h => h⟩
  | fuel + 1, bs => by
      have ⟨hlenM, hvM, hlexM⟩ := wsMath_outer_spec bs
      unfold wsOuterLoop
      cases hwm : wsMath bs with
      | nil =>
          rw [hwm] at hlenM hvM hlexM
          exact ⟨hlenM, hvM, hlexM⟩
      | cons b1 r1 =>
          rw [hwm] at hlenM hvM hlexM
          cases r1 with
          | nil => exact ⟨hlenM, hvM, hlexM⟩
          | cons b2 r2 =>
              dsimp only
              by_cases hd : (b1 == 0x2D && b2 == 0x2D) = true
              · simp only [hd, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq] at hd
                rcases hd with ⟨rfl, rfl⟩
                rcases dropNonNl_spec r2 with ⟨hdnil, hall⟩ | ⟨pre, after, hr2Eq, hpre, hdcons, hlt⟩
                · rw [hdnil]
                  refine ⟨Nat.zero_le _, fun _ => ⟨.nil, fun _ h => by cases h⟩, fun toks h => ?_⟩
                  cases h
                  exact hlexM [] (.commentEof hall)
                · rw [hdcons]; dsimp only
                  have ⟨hlenR, hvR, hlexR⟩ := wsOuterLoop_spec fuel after
                  refine ⟨by simp at hlenM; omega, fun hv => ?_, fun toks h => ?_⟩
                  · have hv1 := bytesValid_cons_ascii (by decide : (0x2D : UInt8) < 0x80) (hvM hv)
                    have hv2 := bytesValid_cons_ascii (by decide : (0x2D : UInt8) < 0x80) hv1
                    rw [hr2Eq] at hv2
                    exact hvR (bytesValid_append_ascii (by decide : (0x0A : UInt8) < 0x80) hv2).2
                  · exact hlexM toks (hr2Eq ▸ .commentNl hpre (hlexR toks h))
              · simp only [hd]
                exact ⟨hlenM, hvM, hlexM⟩

theorem wsOuter_spec (bs : List UInt8) :
    (wsOuter bs).length ≤ bs.length ∧
    (BytesValid bs → BytesValid (wsOuter bs)) ∧
    (∀ toks, LexesTo (wsOuter bs) toks → LexesTo bs toks) :=
  wsOuterLoop_spec (bs.length + 1) bs

/-- Exact transcription of `ch` (`MM0Spec.module` lines 1563–1566). -/
def chOuter (want : UInt8) (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | b :: rest => if b == want then some (wsOuter rest) else none
  | [] => none

private theorem isSingleDelimByte_lt_80 {c : UInt8} (h : isSingleDelimByte c = true) : c < 0x80 := by
  unfold isSingleDelimByte at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide

theorem chOuter_spec {want : UInt8} {bs rest : List UInt8}
    (hdelim : isSingleDelimByte want = true)
    (hch : chOuter want bs = some rest) :
    rest.length < bs.length ∧
    (BytesValid bs → BytesValid rest) ∧
    (∀ toks, LexesTo rest toks → LexesTo bs (bytesToRawString [want] :: toks)) := by
  cases bs with
  | nil => simp [chOuter] at hch
  | cons b rem =>
      unfold chOuter at hch
      by_cases hb : (b == want) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at hch
        subst rest
        have hbw : b = want := eq_of_beq hb
        subst hbw
        have ⟨hlen, hv, hlex⟩ := wsOuter_spec rem
        refine ⟨by simp; omega,
          fun hvb => hv (bytesValid_cons_ascii (isSingleDelimByte_lt_80 hdelim) hvb),
          fun toks ht => .delim hdelim (hlex toks ht)⟩
      · simp only [hb] at hch; cases hch

/-- Exact transcription of `lex.ident` (`MM0Spec.module` lines 1568–1572). -/
def lexIdent (bs : List UInt8) : Option (String × Bool × List UInt8) :=
  match bs with
  | b :: rest =>
      if isIdentStartByte b then
        let (more, rem) := spanBytes isIdentRestByte rest
        let s := bytesToRawString (b :: more)
        some (s, s == "_", wsOuter rem)
      else none
  | [] => none

/-- Exact transcription of `lex.named-ident` (`MM0Spec.module` lines 1574–1577). -/
def lexNamedIdent (bs : List UInt8) : Option (String × List UInt8) :=
  match lexIdent bs with
  | some (s, false, rest) => some (s, rest)
  | _ => none

private theorem isIdentStartByte_lt_80 {b : UInt8} (h : isIdentStartByte b = true) : b < 0x80 := by
  revert b h; decide

private theorem isDigitByte_lt_80 {b : UInt8} (h : isDigitByte b = true) : b < 0x80 := by
  revert b h; decide

private theorem isIdentRestByte_lt_80 {b : UInt8} (h : isIdentRestByte b = true) : b < 0x80 := by
  revert b h; decide

private theorem isAsciiIdentStart_charOfNat {b : UInt8} (h : isIdentStartByte b = true) :
    isAsciiIdentStart (Char.ofNat b.toNat) = true := by
  revert b h; decide

private theorem isAsciiDigit_charOfNat {b : UInt8} (h : isDigitByte b = true) :
    isAsciiDigit (Char.ofNat b.toNat) = true := by
  revert b h; decide

private theorem isAsciiPosDigit_charOfNat {b : UInt8} (h : isPosDigitByte b = true) :
    isAsciiPosDigit (Char.ofNat b.toNat) = true := by
  revert b h; decide

private theorem isPosDigitByte_implies_isDigitByte {b : UInt8} (h : isPosDigitByte b = true) :
    isDigitByte b = true := by
  revert b h; decide

private theorem isDigitByte_ne_zero_implies_pos {b : UInt8} (hd : isDigitByte b = true)
    (hne : (b == 0x30) = false) : isPosDigitByte b = true := by
  revert b hd hne; decide

private theorem isAsciiIdentRest_charOfNat {b : UInt8} (h : isIdentRestByte b = true) :
    isAsciiIdentRest (Char.ofNat b.toNat) = true := by
  revert b h; decide

theorem lexIdent_spec {bs rest : List UInt8} {s : String} {blank : Bool}
    (h : lexIdent bs = some (s, blank, rest)) :
    rest.length < bs.length ∧
    (BytesValid bs → BytesValid rest) ∧
    (blank = true → s = "_") ∧
    (blank = false → isIdTok s = true) ∧
    (∀ toks, LexesTo rest toks → LexesTo bs (s :: toks)) := by
  cases bs with
  | nil => simp [lexIdent] at h
  | cons b tail =>
      unfold lexIdent at h
      by_cases hb : isIdentStartByte b = true
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases hsp : spanBytes isIdentRestByte tail with ⟨more, rem⟩
        rw [hsp] at h
        dsimp only at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hspec := spanBytes_spec isIdentRestByte tail
        rw [hsp] at hspec
        dsimp only at hspec
        rcases hspec with ⟨happ, hmore, hstop, hlenRem⟩
        have ⟨hlenW, hvW, hlexW⟩ := wsOuter_spec rem
        refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
        · intro hvb
          have hv1 := bytesValid_cons_ascii (isIdentStartByte_lt_80 hb) hvb
          rw [← happ] at hv1
          exact hvW (bytesValid_drop_ascii (fun x hx => isIdentRestByte_lt_80 (hmore x hx)) hv1)
        · intro hbl; exact eq_of_beq hbl
        · intro hne
          unfold isIdTok bytesToRawString
          rw [String.toList_ofList]
          simp only [List.map_cons, isAsciiIdentStart_charOfNat hb, Bool.true_and,
            Bool.and_eq_true, bne_iff_ne]
          refine ⟨?_, fun heq => by
            have hraw : bytesToRawString (b :: more) = "_" := heq
            rw [hraw] at hne; exact Bool.noConfusion hne⟩
          rw [List.all_eq_true]
          intro c hc
          rw [List.mem_map] at hc
          rcases hc with ⟨x, hx, rfl⟩
          exact isAsciiIdentRest_charOfNat (hmore x hx)
        · intro toks ht
          rw [← happ]
          exact .ident hb hmore hstop (hlexW toks ht)
      · simp only [hb] at h; cases h

theorem lexNamedIdent_spec {bs rest : List UInt8} {s : String}
    (h : lexNamedIdent bs = some (s, rest)) :
    rest.length < bs.length ∧
    (BytesValid bs → BytesValid rest) ∧
    isIdTok s = true ∧
    (∀ toks, LexesTo rest toks → LexesTo bs (s :: toks)) := by
  unfold lexNamedIdent at h
  cases hi : lexIdent bs with
  | none => simp [hi] at h
  | some triple =>
      rcases triple with ⟨s', blank, r'⟩
      cases blank with
      | true => simp [hi] at h
      | false =>
          simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hlen, hv, _, hid, hlex⟩ := lexIdent_spec hi
          exact ⟨hlen, hv, hid rfl, hlex⟩

/-- All 20 MM0 pseudo-keywords plus `.none` (`MM0Spec.module` lines 1580–1607). -/
inductive OuterKw where
  | none | axiom_ | coercion | def_ | delimiter | free | import_ | infixl_ | infixr_
  | input_ | max | notation_ | output_ | prec | prefix_ | provable | pure | sort
  | strict | term | theorem_
  deriving DecidableEq, Repr

def classifyKw (s : String) : OuterKw :=
  match s with
  | "theorem" => .theorem_
  | "def" => .def_
  | "term" => .term
  | "axiom" => .axiom_
  | "sort" => .sort
  | "prefix" => .prefix_
  | "infixl" => .infixl_
  | "infixr" => .infixr_
  | "notation" => .notation_
  | "delimiter" => .delimiter
  | "coercion" => .coercion
  | "pure" => .pure
  | "strict" => .strict
  | "provable" => .provable
  | "free" => .free
  | "prec" => .prec
  | "max" => .max
  | "input" => .input_
  | "output" => .output_
  | "import" => .import_
  | _ => .none

def OuterKw.toToken : OuterKw → String
  | .none => ""
  | .axiom_ => "axiom"
  | .coercion => "coercion"
  | .def_ => "def"
  | .delimiter => "delimiter"
  | .free => "free"
  | .import_ => "import"
  | .infixl_ => "infixl"
  | .infixr_ => "infixr"
  | .input_ => "input"
  | .max => "max"
  | .notation_ => "notation"
  | .output_ => "output"
  | .prec => "prec"
  | .prefix_ => "prefix"
  | .provable => "provable"
  | .pure => "pure"
  | .sort => "sort"
  | .strict => "strict"
  | .term => "term"
  | .theorem_ => "theorem"

/-- Exact transcription of `lex.kw` (`MM0Spec.module` lines 1584–1607). -/
def lexKw (bs : List UInt8) : OuterKw × List UInt8 :=
  match lexIdent bs with
  | none => (.none, bs)
  | some (s, _, rest) =>
      match classifyKw s with
      | .none => (.none, bs)
      | k => (k, rest)

theorem classifyKw_eq_toToken {s : String} {k : OuterKw}
    (hk : classifyKw s = k) (hne : k ≠ .none) : s = k.toToken := by
  unfold classifyKw at hk
  split at hk <;> subst hk
  all_goals first | rfl | exact absurd rfl hne

theorem lexKw_spec {bs rest : List UInt8} {k : OuterKw}
    (h : lexKw bs = (k, rest)) :
    (k = .none → rest = bs) ∧
    (k ≠ .none →
      rest.length < bs.length ∧
      (BytesValid bs → BytesValid rest) ∧
      (∀ toks, LexesTo rest toks → LexesTo bs (k.toToken :: toks))) := by
  unfold lexKw at h
  cases hi : lexIdent bs with
  | none =>
      simp only [hi, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun _ => rfl, fun hne => absurd rfl hne⟩
  | some triple =>
      rcases triple with ⟨s, blank, r'⟩
      simp only [hi] at h
      cases hc : classifyKw s with
      | none =>
          simp only [hc, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨fun _ => rfl, fun hne => absurd rfl hne⟩
      | axiom_ | coercion | def_ | delimiter | free | import_ | infixl_ | infixr_
      | input_ | max | notation_ | output_ | prec | prefix_ | provable | pure | sort
      | strict | term | theorem_ =>
          simp only [hc, Prod.mk.injEq] at h
          rcases h with ⟨hkEq, rfl⟩
          subst k
          have hs : s = (classifyKw s).toToken := by rw [hc]; exact classifyKw_eq_toToken hc (by intro heq; cases heq)
          rw [hc] at hs
          obtain ⟨hlen, hv, _, _, hlex⟩ := lexIdent_spec hi
          exact ⟨(fun heq => by cases heq), fun _ => ⟨hlen, hv, hs ▸ hlex⟩⟩

/-- Exact transcription of `lex.prec.loop` and `lex.prec` (`MM0Spec.module` lines 1610–1650). -/
def lexPrecLoop : List UInt8 → Nat → Option (Nat × List UInt8)
  | [], val => some (val, [])
  | b :: rest, val =>
      if isDigitByte b then
        let nv := val * 10 + (b.toNat - 48)
        if nv ≤ precLim then lexPrecLoop rest nv else none
      else if isIdentRestByte b then none
      else some (val, wsOuter (b :: rest))

def lexPrec (bs : List UInt8) : Option (Nat × List UInt8) :=
  match bs with
  | [] => none
  | b :: rest =>
      if isDigitByte b then
        if b == 0x30 then
          match rest with
          | [] => some (0, [])
          | c :: _ =>
              if isDigitByte c || isIdentRestByte c then none
              else some (0, wsOuter rest)
        else
          lexPrecLoop rest (b.toNat - 48)
      else
        match lexKw (b :: rest) with
        | (.max, r') => some (precMax, r')
        | _ => none

theorem stage1_prod_eq (l : String) :
    mm0Stage1Grammar.prodOf? l =
      match expectedRows.filter (·.label == l) with | [p] => some p | _ => none := by
  unfold Grammar.prodOf?
  rw [show mm0Stage1Grammar.prods = expectedRows from specCorrespondence_rows_eq]
  rfl

private theorem char_isDigit_of_isDigitByte {b : UInt8} (h : isDigitByte b = true) :
    (Char.ofNat b.toNat).isDigit = true ∧ Char.ofNat b.toNat ≠ '_' := by
  revert b h; decide

private theorem list_forIn_isNat_digits (cs : List Char)
    (hdig : ∀ c ∈ cs, c.isDigit = true ∧ c ≠ '_') (b0 : Bool) :
    forIn (m := Id) cs (none, b0) (fun c s =>
      if c = '_' then
        if (!s.snd) = true then pure (ForInStep.done (some false, s.snd))
        else pure (ForInStep.yield (none, false))
      else if c.isDigit = true then pure (ForInStep.yield (none, true))
      else pure (ForInStep.done (some false, s.snd))) =
    (none, if cs.isEmpty then b0 else true) := by
  induction cs generalizing b0 with
  | nil => rfl
  | cons c rest ih =>
      have ⟨hd, hne⟩ := hdig c List.mem_cons_self
      have hrec := ih (fun x hx => hdig x (List.mem_cons_of_mem _ hx)) true
      simp only [List.forIn_cons, hne, ↓reduceIte, hd, pure] at hrec ⊢
      cases rest with
      | nil => rfl
      | cons _ _ => exact hrec

private theorem digits_toNat?_eq (b : UInt8) (ds : List UInt8)
    (hb : isPosDigitByte b = true) (hds : ∀ d ∈ ds, isDigitByte d = true) :
    (bytesToRawString (b :: ds)).toNat? =
      some (ds.foldl (fun acc d => acc * 10 + (d.toNat - 48)) (b.toNat - 48)) := by
  have hbDig : isDigitByte b = true := isPosDigitByte_implies_isDigitByte hb
  let cs := (b :: ds).map fun d => Char.ofNat d.toNat
  have hlist : (bytesToRawString (b :: ds)).toList = cs := by
    unfold bytesToRawString; exact String.toList_ofList
  have hdigCs : ∀ c ∈ cs, c.isDigit = true ∧ c ≠ '_' := by
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨d, hd, rfl⟩
    rcases List.mem_cons.mp hd with rfl | htl
    · exact char_isDigit_of_isDigitByte hbDig
    · exact char_isDigit_of_isDigitByte (hds d htl)
  have hisNat : (bytesToRawString (b :: ds)).toSlice.isNat = true := by
    unfold String.Slice.isNat
    dsimp only
    rw [String.Slice.forIn_eq_forIn_toList, String.copy_toSlice, hlist]
    have hstep := list_forIn_isNat_digits cs hdigCs false
    simp only [bind]
    rw [hstep]
    rfl
  unfold String.toNat? String.Slice.toNat?
  simp only [hisNat, ↓reduceIte]
  rw [String.Slice.foldl_eq_foldl_toList, String.copy_toSlice, hlist]
  congr 1
  have hfold : ∀ (l : List UInt8) (init : Nat),
      (∀ d ∈ l, isDigitByte d = true) →
      List.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) init
        (l.map fun d => Char.ofNat d.toNat) =
      l.foldl (fun acc d => acc * 10 + (d.toNat - 48)) init := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons d tl ih =>
        intro init htl
        have hne := (char_isDigit_of_isDigitByte (htl d List.mem_cons_self)).2
        simp only [List.map_cons, List.foldl_cons, hne, ↓reduceIte, char_ofNat_uint8_toNat]
        exact ih _ (fun x hx => htl x (List.mem_cons_of_mem _ hx))
  have hbne := (char_isDigit_of_isDigitByte hbDig).2
  simp only [cs, List.map_cons, List.foldl_cons, hbne, ↓reduceIte, char_ofNat_uint8_toNat,
    Nat.zero_mul, Nat.zero_add]
  exact hfold ds (b.toNat - 48) hds

private theorem lexPrecLoop_spec :
    ∀ bs val p rest,
      val ≤ precLim →
      lexPrecLoop bs val = some (p, rest) →
      ∃ ds rem,
        bs = ds ++ rem ∧
        (∀ d ∈ ds, isDigitByte d = true) ∧
        (∀ c r, rem = c :: r → isIdentRestByte c = false) ∧
        p = ds.foldl (fun acc d => acc * 10 + (d.toNat - 48)) val ∧
        p ≤ precLim ∧
        rest = wsOuter rem ∧
        rest.length ≤ bs.length := by
  intro bs
  induction bs with
  | nil =>
      intro val p rest hval h
      simp only [lexPrecLoop, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], [], rfl, by simp, (fun _ _ h => by cases h), rfl, hval, rfl, Nat.le_refl _⟩
  | cons b tail ih =>
      intro val p rest hval h
      unfold lexPrecLoop at h
      by_cases hdig : isDigitByte b = true
      · simp only [hdig, ↓reduceIte] at h
        by_cases hle : val * 10 + (b.toNat - 48) ≤ precLim
        · simp only [hle, ↓reduceIte] at h
          obtain ⟨ds, rem, htailEq, hds, hstop, hpEq, hpLim, hrest, hlen⟩ :=
            ih (val * 10 + (b.toNat - 48)) p rest hle h
          exact ⟨b :: ds, rem, by simp [htailEq],
            fun d hd => by rcases List.mem_cons.mp hd with rfl | h' <;> [exact hdig; exact hds d h'],
            hstop, hpEq, hpLim, hrest, by simp; omega⟩
        · simp only [hle, ↓reduceIte] at h; cases h
      · simp only [hdig] at h
        by_cases hid : isIdentRestByte b = true
        · simp only [hid, ↓reduceIte] at h; cases h
        · have hidf : isIdentRestByte b = false := by cases h' : isIdentRestByte b <;> simp_all
          simp only [hidf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨[], b :: tail, rfl, by simp, (fun c r heq => by cases heq; exact hidf),
            rfl, hval, rfl, (wsOuter_spec (b :: tail)).1⟩

theorem lexPrec_spec {bs rest : List UInt8} {p : Nat}
    (h : lexPrec bs = some (p, rest)) :
    rest.length < bs.length ∧
    (BytesValid bs → BytesValid rest) ∧
    (p ≤ precLim ∨ p = precMax) ∧
    ∃ tok t rp,
      Derives mm0Stage1Grammar "prec" [tok] t ∧
      decodePrec t = some rp ∧
      rawPrecToPrec rp = natToPrec p ∧
      (∀ toks, LexesTo rest toks → LexesTo bs (tok :: toks)) := by
  cases bs with
  | nil => simp [lexPrec] at h
  | cons b tail =>
      unfold lexPrec at h
      by_cases hdig : isDigitByte b = true
      · simp only [hdig, ↓reduceIte] at h
        by_cases hz : (b == 0x30) = true
        · simp only [hz, ↓reduceIte] at h
          have hb0 : b = 0x30 := eq_of_beq hz
          subst hb0
          cases tail with
          | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              refine ⟨by simp, fun _ => ⟨.nil, fun _ h => by cases h⟩, Or.inl (Nat.zero_le _),
                "0", .node "prec_zero" [], .num 0, ?_, rfl, ?_, ?_⟩
              · exact Derives.node ⟨"prec_zero", "prec", [.lit "0"]⟩
                  (by rw [stage1_prod_eq]; rfl) ["0"] [] (.lit "0" .nil)
              · exact (natToPrec_of_le_lim (Nat.zero_le _)).symm
              · intro toks ht; exact .numZero (fun _ _ h => by cases h) ht
          | cons c r2 =>
              by_cases hbad : (isDigitByte c || isIdentRestByte c) = true
              · simp only [hbad, ↓reduceIte] at h; cases h
              · simp only [hbad] at h
                cases h
                have hcf : isIdentRestByte c = false := by
                  cases hc' : isIdentRestByte c with
                  | false => rfl
                  | true => exfalso; exact hbad (by simp [hc'])
                have ⟨hlenW, hvW, hlexW⟩ := wsOuter_spec (c :: r2)
                refine ⟨by simp at hlenW ⊢; omega,
                  fun hv => hvW (bytesValid_cons_ascii (by decide : (0x30 : UInt8) < 0x80) hv),
                  Or.inl (Nat.zero_le _), "0", .node "prec_zero" [], .num 0, ?_, rfl, ?_, ?_⟩
                · exact Derives.node ⟨"prec_zero", "prec", [.lit "0"]⟩
                    (by rw [stage1_prod_eq]; rfl) ["0"] [] (.lit "0" .nil)
                · exact (natToPrec_of_le_lim (Nat.zero_le _)).symm
                · intro toks ht
                  exact .numZero (fun c' r' heq => by cases heq; exact hcf) (hlexW toks ht)
        · have hzf : (b == 0x30) = false := by cases h' : (b == 0x30) <;> simp_all
          simp only [hzf, Bool.false_eq_true, ↓reduceIte] at h
          have hbPos : isPosDigitByte b = true := isDigitByte_ne_zero_implies_pos hdig hzf
          have hv0 : b.toNat - 48 ≤ precLim := by
            unfold precLim; have := b.toNat_lt; omega
          obtain ⟨ds, rem, htailEq, hds, hstop, hpEq, hpLim, hrest, hlen⟩ :=
            lexPrecLoop_spec tail (b.toNat - 48) p rest hv0 h
          subst hrest
          have hnumTok : isNumTok (bytesToRawString (b :: ds)) = true := by
            unfold isNumTok bytesToRawString
            rw [String.toList_ofList]
            simp only [List.map_cons, isAsciiPosDigit_charOfNat hbPos, Bool.true_and]
            rw [List.all_eq_true]
            intro ch hch
            rw [List.mem_map] at hch
            rcases hch with ⟨d, hd, rfl⟩
            exact isAsciiDigit_charOfNat (hds d hd)
          have htoNat : (bytesToRawString (b :: ds)).toNat? = some p := by
            rw [hpEq]; exact digits_toNat?_eq b ds hbPos hds
          refine ⟨by simp; omega, ?_, Or.inl hpLim,
            bytesToRawString (b :: ds), .node "prec_number" [.leaf "num_tok" (bytesToRawString (b :: ds))],
            .num p, ?_, ?_, ?_, ?_⟩
          · intro hv
            have hv1 := bytesValid_cons_ascii (isDigitByte_lt_80 hdig) hv
            rw [htailEq] at hv1
            exact (wsOuter_spec rem).2.1 (bytesValid_drop_ascii (fun d hd => isDigitByte_lt_80 (hds d hd)) hv1)
          · exact Derives.node ⟨"prec_number", "prec", [.tok "num_tok"]⟩
              (by rw [stage1_prod_eq]; rfl) [bytesToRawString (b :: ds)]
              [.leaf "num_tok" (bytesToRawString (b :: ds))]
              (.tok "num_tok" (bytesToRawString (b :: ds))
                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                (by simp [mm0Stage1Grammar, inSortUtf8, hnumTok]) .nil)
          · simp [decodePrec, decodeLeaf, htoNat]
          · exact (natToPrec_of_le_lim (Nat.le_succ_of_le hpLim)).symm
          · intro toks ht
            rw [htailEq]
            exact .numPos hbPos hds hstop ((wsOuter_spec rem).2.2 toks ht)
      · simp only [hdig] at h
        cases hkw : lexKw (b :: tail) with
        | mk k r' =>
            cases k with
            | max =>
                simp only [hkw] at h
                cases h
                obtain ⟨_, hspec⟩ := lexKw_spec hkw
                obtain ⟨hlen, hv, hlex⟩ := hspec (by intro heq; cases heq)
                refine ⟨hlen, hv, Or.inr rfl, "max", .node "prec_max" [], .max, ?_, rfl, rfl, hlex⟩
                exact Derives.node ⟨"prec_max", "prec", [.lit "max"]⟩
                  (by rw [stage1_prod_eq]; rfl) ["max"] [] (.lit "max" .nil)
            | none | axiom_ | coercion | def_ | delimiter | free | import_ | infixl_ | infixr_
            | input_ | notation_ | output_ | prec | prefix_ | provable | pure | sort
            | strict | term | theorem_ =>
                simp [hkw] at h

/-- Full executable `MM0Spec.module` state + `Kernel.Theory` (`SpecState` from `MM0Spec.module`
lines 2644–2734). -/
structure SpecByteState where
  rest : List UInt8
  bytesOk : Bool := false
  sortMap : List (String × Nat) := []
  termMap : List (String × Nat) := []
  thmNames : List String := []
  tokMap : List (String × Nat) := [("(", 0), (")", 1)]
  nsorts : Nat := 0
  nterms : Nat := 0
  nthms : Nat := 0
  delims : Nat → Nat := initDelims
  tokens : List SpecTok := [⟨"(", none, none, false, none⟩, ⟨")", none, none, false, none⟩]
  prefixes : List SpecPrefix := []
  infixes : List SpecInfix := []
  precAssoc : List (Nat × Bool) := []
  coe : CoeState := {}
  termSig : TermSignature := fun _ => none
  theory : Theory := {}

def SpecByteState.init (bs : List UInt8) : SpecByteState :=
  { rest := bs }

/-- Build the `SpecParseCtx` used by Section 4's iterative Pratt parser (`parseFormula`). -/
def SpecByteState.toParseCtx (st : SpecByteState) (varMap : List (String × Nat))
    (varInfo : Nat → Option (Nat × Bool)) : SpecParseCtx :=
  { delims := st.delims
    tokMap := st.tokMap
    tokens := st.tokens
    prefixes := st.prefixes
    infixes := st.infixes
    terms := st.termMap
    vars := varMap
    varInfo := varInfo
    termSig := st.termSig
    coe := st.coe
    coeFuel := st.nsorts + 2 }

/-- Exact transcription of `bytes.span-new-tok` (`MM0Spec.module` lines 1456–1460). -/
def spanNewTok : List UInt8 → List UInt8 × List UInt8 :=
  spanBytes fun b => !(isBlankByte b || b == 0x24)

/-- Exact transcription of `tok.intern` (`MM0Spec.module` lines 1654–1658). -/
def internTok (sym : String) (st : SpecByteState) : Nat × SpecByteState :=
  match st.tokMap.lookup sym with
  | some tid => (tid, st)
  | none =>
      let tid := st.tokens.length
      (tid, { st with
        tokMap := st.tokMap ++ [(sym, tid)]
        tokens := st.tokens ++ [⟨sym, none, none, false, none⟩] })

/-- Exact transcription of `lex.new-tok` (`MM0Spec.module` lines 1660–1675). -/
def lexNewTok (st : SpecByteState) : Option (Nat × SpecByteState) :=
  match st.rest with
  | 0x24 :: afterOpen =>
      let s0 := wsMath afterOpen
      let (tokBytes, afterTok) := spanNewTok s0
      match tokBytes, afterTok with
      | _ :: _, _ :: _ =>
          match wsMath afterTok with
          | 0x24 :: afterClose =>
              let sym := bytesToRawString tokBytes
              let (tid, st1) := internTok sym { st with rest := wsOuter afterClose }
              if tid == 0 || tid == 1 then none else some (tid, st1)
          | _ => none
      | _, _ => none
  | _ => none

/-! ### Section 5b: `SpecNotationsRel`, `SpecStateRefines`, and Non-Exporting Statements -/

/-- Exact refinement between `MM0Spec.module`'s notation tables (`tokMap`, `tokens`, `prefixes`,
`infixes`, `precAssoc`) and `Math.Env` (`consts`, `infixy`, `notations`, `infixes`, `assoc`). -/
structure SpecNotationsRel (env : Env) (termMap tokMap : List (String × Nat))
    (tokens : List SpecTok) (prefixes : List SpecPrefix) (infixes : List SpecInfix)
    (precAssoc : List (Nat × Bool)) : Prop where
  lparen : ∀ sym, tokMap.lookup sym = some 0 ↔ sym = "("
  rparen : ∀ sym, tokMap.lookup sym = some 1 ↔ sym = ")"
  isConst : ∀ sym, (tokMap.lookup sym).isSome = env.isConst sym
  tokMapDom : ∀ sym tid, tokMap.lookup sym = some tid →
    ∃ tk, tokens[tid]? = some tk ∧ tk.sym = sym
  tokMapInj : ∀ s1 s2 tid, tokMap.lookup s1 = some tid → tokMap.lookup s2 = some tid → s1 = s2
  tokSymMap : ∀ tid tk, tokens[tid]? = some tk → tokMap.lookup tk.sym = some tid
  infixyInConsts : ∀ sym, sym ∈ env.infixy → (env.consts.lookup sym).isSome = true
  notaInConsts : ∀ sym, (env.notation? sym).isSome = true → (env.consts.lookup sym).isSome = true
  infInConsts : ∀ sym, (env.infix? sym).isSome = true → (env.consts.lookup sym).isSome = true
  prefInRange : ∀ (tid : Nat) (tk : SpecTok) (pid : Nat), tokens[tid]? = some tk → tk.pref = some pid → pid < prefixes.length
  infInRange : ∀ (tid : Nat) (tk : SpecTok) (iid : Nat), tokens[tid]? = some tk → tk.inf = some iid → iid < infixes.length
  tokPrecSome : ∀ sym tid tk p,
    tokMap.lookup sym = some tid → tokens[tid]? = some tk →
    (tk.prec = some p ↔ (p ≤ precLim ∨ p = precMax) ∧ env.consts.lookup sym = some (natToPrec p))
  tokPrecNone : ∀ sym tid tk,
    tokMap.lookup sym = some tid → tokens[tid]? = some tk →
    (tk.prec = none ↔ env.consts.lookup sym = none)
  tokPrefIff : ∀ sym tid tk,
    tokMap.lookup sym = some tid → tokens[tid]? = some tk →
    (tk.pref.isSome = true ↔ (env.notation? sym).isSome = true)
  tokInfIff : ∀ sym tid tk,
    tokMap.lookup sym = some tid → tokens[tid]? = some tk →
    (tk.inf.isSome = true ↔ (env.infix? sym).isSome = true)
  tokInyIff : ∀ sym tid tk,
    tokMap.lookup sym = some tid → tokens[tid]? = some tk →
    (tk.iny = true ↔ sym ∈ env.infixy)
  precAssocSome : ∀ p r, (p ≤ precLim ∨ p = precMax) →
    (precAssoc.lookup p = some r ↔ env.assoc.lookup (natToPrec p) = some r)
  precAssocNone : ∀ p, (p ≤ precLim ∨ p = precMax) →
    (precAssoc.lookup p = none ↔ env.assoc.lookup (natToPrec p) = none)
  tokPref : ∀ s tokId tk pid tp pr,
    tokMap.lookup s = some tokId →
    tokens[tokId]? = some tk →
    tk.pref = some pid →
    tk.prec = some tp →
    prefixes[pid]? = some pr →
    ∃ n, env.notation? s = some n ∧ ValidSpecPrec tp ∧ natToPrec tp = n.prec ∧
      termMap.lookup n.term = some pr.tid ∧
      (∃ ts, env.term? n.term = some ts ∧ pr.nargs = ts.args.length) ∧
      SpecLitsRel tokMap pr.lits n.lits
  tokInf : ∀ s tokId tk iid tp,
    tokMap.lookup s = some tokId →
    tokens[tokId]? = some tk →
    tk.inf = some iid →
    tk.prec = some tp →
    ∃ inf op, infixes[iid]? = some inf ∧ env.infix? s = some op ∧ tp ≤ precLim ∧
      tp = op.prec ∧ inf.rassoc = op.right ∧ termMap.lookup op.term = some inf.tid

/-- Exact refinement between `SpecByteState` (`MM0Spec.module` runtime state) and
`SpecGrammarStage2.SpecDeclEnv`. -/
structure SpecStateRefines (senv : SpecDeclEnv) (st : SpecByteState) : Prop where
  bytesValid : st.bytesOk = true → BytesValid st.rest
  sortMapEq : st.sortMap = senv.sortIdx
  termMapEq : st.termMap = senv.termIdx
  thmNamesEq : st.thmNames = senv.thmNames
  nsortsEq : st.nsorts = senv.nextSort
  ntermsEq : st.nterms = senv.nextTerm
  nthmsEq : st.nthms = senv.nextThm
  envWF : EnvWF senv.mathEnv
  sorts : SortMapRel senv.mathEnv senv.sortIdx st.nsorts
  terms : TermMapRel senv.mathEnv senv.sortIdx senv.termIdx st.termSig st.nterms
  coe : CoeStateRel senv.mathEnv senv.sortIdx senv.termIdx st.nsorts st.coe
  delims : DelimsRel senv.mathEnv.left senv.mathEnv.right st.delims
  notas : SpecNotationsRel senv.mathEnv st.termMap st.tokMap st.tokens st.prefixes st.infixes st.precAssoc

theorem specStateRefines_init (bs : List UInt8) :
    SpecStateRefines SpecDeclEnv.empty (SpecByteState.init bs) where
  bytesValid := fun h => by simp [SpecByteState.init] at h
  sortMapEq := rfl
  termMapEq := rfl
  thmNamesEq := rfl
  nsortsEq := rfl
  ntermsEq := rfl
  nthmsEq := rfl
  envWF := envWF_empty
  sorts := ⟨rfl, fun _ _ h => by simp [SpecDeclEnv.empty] at h, fun _ _ _ h => by simp [SpecDeclEnv.empty] at h,
    fun _ h => by simp [SpecByteState.init] at h, fun _ => by simp [SpecDeclEnv.empty]⟩
  terms := ⟨rfl, fun _ _ h => by simp [SpecDeclEnv.empty] at h, fun _ _ _ h => by simp [SpecDeclEnv.empty] at h,
    fun _ h => by simp [SpecByteState.init] at h, fun _ _ h => by simp [SpecDeclEnv.empty] at h,
    fun _ h => by simp [SpecDeclEnv.empty, Env.term?] at h⟩
  coe := coeStateRel_empty
  delims := delimsRel_init
  notas :=
    { lparen := fun sym => by
        simp only [SpecByteState.init, List.lookup_cons]
        by_cases h1 : sym = "("
        · subst h1; simp
        · by_cases h2 : sym = ")"
          · subst h2; simp
          · simp [beq_false_of_ne h1, beq_false_of_ne h2, h1]
      rparen := fun sym => by
        simp only [SpecByteState.init, List.lookup_cons]
        by_cases h1 : sym = "("
        · subst h1; simp
        · by_cases h2 : sym = ")"
          · subst h2; simp
          · simp [beq_false_of_ne h1, beq_false_of_ne h2, h2]
      isConst := fun sym => by
        simp only [SpecByteState.init, SpecDeclEnv.empty, Env.isConst, List.lookup_cons, List.any_nil, Bool.or_false]
        by_cases h1 : sym = "("
        · subst h1; simp
        · by_cases h2 : sym = ")"
          · subst h2; simp
          · simp [beq_false_of_ne h1, beq_false_of_ne h2]
      tokMapDom := fun sym tid hl => by
        simp only [SpecByteState.init, List.lookup_cons] at hl
        by_cases h1 : sym = "("
        · subst h1; simp at hl; subst hl; exact ⟨⟨"(", none, none, false, none⟩, rfl, rfl⟩
        · by_cases h2 : sym = ")"
          · subst h2; simp [beq_false_of_ne h1] at hl; subst hl
            exact ⟨⟨")", none, none, false, none⟩, rfl, rfl⟩
          · simp [beq_false_of_ne h1, beq_false_of_ne h2] at hl
      tokMapInj := fun s1 s2 tid h1 h2 => by
        simp only [SpecByteState.init, List.lookup_cons] at h1 h2
        by_cases a1 : s1 = "("
        · subst a1; simp at h1; subst tid
          by_cases b1 : s2 = "("
          · exact b1.symm
          · by_cases b2 : s2 = ")"
            · subst b2; simp [beq_false_of_ne b1] at h2
            · simp [beq_false_of_ne b1, beq_false_of_ne b2] at h2
        · by_cases a2 : s1 = ")"
          · subst a2; simp [beq_false_of_ne a1] at h1; subst tid
            by_cases b1 : s2 = "("
            · subst b1; simp at h2
            · by_cases b2 : s2 = ")"
              · exact b2.symm
              · simp [beq_false_of_ne b1, beq_false_of_ne b2] at h2
          · simp [beq_false_of_ne a1, beq_false_of_ne a2] at h1
      tokSymMap := fun tid tk hg => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; rfl
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; rfl
            | succ _ => simp [SpecByteState.init] at hg
      infixyInConsts := fun _ h => by simp [SpecDeclEnv.empty] at h
      notaInConsts := fun _ h => by simp [SpecDeclEnv.empty, Env.notation?] at h
      infInConsts := fun _ h => by simp [SpecDeclEnv.empty, Env.infix?] at h
      prefInRange := fun tid tk _ hg hp => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; cases hp
        | succ k => cases k <;> simp [SpecByteState.init] at hg; subst hg; cases hp
      infInRange := fun tid tk _ hg hi => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; cases hi
        | succ k => cases k <;> simp [SpecByteState.init] at hg; subst hg; cases hi
      tokPrecSome := fun _ tid tk _ _ hg => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty]
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty]
            | succ _ => simp [SpecByteState.init] at hg
      tokPrecNone := fun _ tid tk _ hg => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty]
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty]
            | succ _ => simp [SpecByteState.init] at hg
      tokPrefIff := fun _ tid tk _ hg => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty, Env.notation?]
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty, Env.notation?]
            | succ _ => simp [SpecByteState.init] at hg
      tokInfIff := fun _ tid tk _ hg => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty, Env.infix?]
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty, Env.infix?]
            | succ _ => simp [SpecByteState.init] at hg
      tokInyIff := fun _ tid tk _ hg => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty]
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; simp [SpecDeclEnv.empty]
            | succ _ => simp [SpecByteState.init] at hg
      precAssocSome := fun _ _ _ => by simp [SpecByteState.init, SpecDeclEnv.empty]
      precAssocNone := fun _ _ => by simp [SpecByteState.init, SpecDeclEnv.empty]
      tokPref := fun _ tid _ _ _ _ _ hg hp => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; cases hp
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; cases hp
            | succ _ => simp [SpecByteState.init] at hg
      tokInf := fun _ tid _ _ _ _ hg hi => by
        cases tid with
        | zero => simp [SpecByteState.init] at hg; subst hg; cases hi
        | succ k =>
            cases k with
            | zero => simp [SpecByteState.init] at hg; subst hg; cases hi
            | succ _ => simp [SpecByteState.init] at hg }

/-- Build `ParseCtxRefines` for Section 4's Pratt parser from `SpecStateRefines` plus a local
variable scope. -/
theorem specStateRefines_toParseCtx
    {senv : SpecDeclEnv} {st : SpecByteState}
    (href : SpecStateRefines senv st)
    {scope : List Var} {varIdx : List (String × Nat)} {varInfo : Nat → Option (Nat × Bool)}
    (hvarInj : ∀ x1 x2 vid, varIdx.lookup x1 = some vid → varIdx.lookup x2 = some vid → x1 = x2)
    (hvarRel : ∀ x vid, varIdx.lookup x = some vid →
      ∃ v s, scope.find? (·.name == x) = some v ∧
        senv.sortIdx.lookup v.sort = some s ∧ varInfo vid = some (s, v.bound))
    (hscopeHas : ∀ v, v ∈ scope → (varIdx.lookup v.name).isSome = true) :
    ParseCtxRefines senv.mathEnv senv.sortIdx scope varIdx st.nsorts st.nterms
      (st.toParseCtx varIdx varInfo) where
  envWF := href.envWF
  delims := href.delims
  sorts := href.sorts
  terms := by dsimp [SpecByteState.toParseCtx]; rw [href.termMapEq]; exact href.terms
  coe := by dsimp [SpecByteState.toParseCtx]; rw [href.termMapEq]; exact href.coe
  lparen := href.notas.lparen
  rparen := href.notas.rparen
  isConst := href.notas.isConst
  tokPref := href.notas.tokPref
  tokInf := href.notas.tokInf
  varsEq := rfl
  varInj := hvarInj
  varRel := hvarRel
  scopeHasVar := hscopeHas

/-! ### Token / Prec / Assoc Helpers (`tok.set-prec`, `pa.insert`, `lex.new-tok`) -/

theorem natToPrec_inj {a b : Nat}
    (ha : a ≤ precLim ∨ a = precMax) (hb : b ≤ precLim ∨ b = precMax)
    (h : natToPrec a = natToPrec b) : a = b := by
  have hva : ValidSpecPrec a := ha.elim (fun h => Or.inl (Nat.le_succ_of_le h)) Or.inr
  have hvb : ValidSpecPrec b := hb.elim (fun h => Or.inl (Nat.le_succ_of_le h)) Or.inr
  have h1 := (natToPrec_le_iff hva hvb).mp (by rw [h]; cases natToPrec b <;> simp [Prec.le])
  have h2 := (natToPrec_le_iff hvb hva).mp (by rw [h]; cases natToPrec b <;> simp [Prec.le])
  omega

theorem specLitsRel_mono {m1 m2 : List (String × Nat)}
    (hmono : ∀ sym tid, m1.lookup sym = some tid → m2.lookup sym = some tid)
    (hinj : ∀ s1 s2 tid, m2.lookup s1 = some tid → m2.lookup s2 = some tid → s1 = s2) :
    ∀ {xs ys}, SpecLitsRel m1 xs ys → SpecLitsRel m2 xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .const hl hr =>
      .const (fun s => ⟨fun hs => hinj s _ _ hs (hmono _ _ ((hl _).mpr rfl)),
        fun h => h ▸ hmono _ _ ((hl _).mpr rfl)⟩)
        (specLitsRel_mono hmono hinj hr)
  | _ :: _, _ :: _, .var hv hp hr => .var hv hp (specLitsRel_mono hmono hinj hr)

theorem lookup_isSome_iff_any {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) :
    (xs.lookup k).isSome = xs.any (·.1 == k) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      by_cases hka : k = a
      · subst hka; simp
      · have h1 : (k == a) = false := beq_false_of_ne hka
        have h2 : (a == k) = false := beq_false_of_ne (Ne.symm hka)
        simp [List.lookup_cons, h1, h2, ih]

private theorem wsMath_prefix_blanks (bs : List UInt8) :
    ∃ pre, pre ++ wsMath bs = bs ∧ (∀ b ∈ pre, isBlankByte b = true) ∧
      (∀ c r, wsMath bs = c :: r → isBlankByte c = false) := by
  induction bs with
  | nil => exact ⟨[], rfl, by simp, fun _ _ h => by cases h⟩
  | cons b rest ih =>
      unfold wsMath
      by_cases hb : isBlankByte b = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨pre, happ, hpre, hhead⟩ := ih
        exact ⟨b :: pre, by simp [happ],
          fun x hx => by rcases List.mem_cons.mp hx with rfl | h' <;> [exact hb; exact hpre x h'],
          hhead⟩
      · have hbf : isBlankByte b = false := by cases h : isBlankByte b <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨[], rfl, by simp, fun c r heq => by cases heq; exact hbf⟩

private theorem lexGo_empty_blanks (pre rest : List UInt8)
    (hpre : ∀ b ∈ pre, isBlankByte b = true) :
    lexGo [] [] [] ((pre ++ rest).map UInt8.toNat) = lexGo [] [] [] (rest.map UInt8.toNat) := by
  induction pre with
  | nil => rfl
  | cons b tl ih =>
      have hms : isMathSpace b.toNat = true := (isBlankByte_iff_isMathSpace b).symm.trans (hpre b List.mem_cons_self)
      simp only [List.cons_append, List.map_cons, lexGo, hms, ↓reduceIte, List.isEmpty_nil, List.nil_append]
      exact ih (fun x hx => hpre x (List.mem_cons_of_mem _ hx))

private theorem lexGo_empty_nonblanks (tok rest : List UInt8) (acc : List Nat)
    (htok : ∀ b ∈ tok, isBlankByte b = false) :
    lexGo [] [] acc ((tok ++ rest).map UInt8.toNat) =
      lexGo [] [] (tok.reverse.map UInt8.toNat ++ acc) (rest.map UInt8.toNat) := by
  induction tok generalizing acc with
  | nil => simp
  | cons b tl ih =>
      have hms : isMathSpace b.toNat = false :=
        (isBlankByte_iff_isMathSpace b).symm.trans (htok b List.mem_cons_self)
      simp only [List.cons_append, List.map_cons, lexGo, hms, Bool.false_eq_true, ↓reduceIte,
        List.contains_nil, Bool.or_self]
      cases acc with
      | nil =>
          dsimp only
          rw [ih [b.toNat] (fun x hx => htok x (List.mem_cons_of_mem _ hx))]
          simp [List.reverse_cons, List.map_append]
      | cons a ar =>
          dsimp only
          rw [ih (b.toNat :: a :: ar) (fun x hx => htok x (List.mem_cons_of_mem _ hx))]
          simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- Exact byte/token specification of `lexNewTok` (`MM0Spec.module` lines 1660–1675). -/
theorem lexNewTok_spec {st st1 : SpecByteState} {tid : Nat}
    (h : lexNewTok st = some (tid, st1)) :
    ∃ inner tokBytes after,
      st.rest = 0x24 :: inner ++ 0x24 :: after ∧
      (∀ b ∈ inner, b ≠ 0x24) ∧
      tokBytes ≠ [] ∧
      st1.rest = wsOuter after ∧
      st1.rest.length < st.rest.length ∧
      (BytesValid st.rest → BytesValid st1.rest ∧ isMathTokUtf8 (bytesToRawString (0x24 :: inner ++ [0x24])) = true) ∧
      mathTokens [] [] (inside (bytesToRawString (0x24 :: inner ++ [0x24]))) = [bytesToRawString tokBytes] ∧
      (tid, st1) = internTok (bytesToRawString tokBytes) { st with rest := wsOuter after } ∧
      tid ≠ 0 ∧ tid ≠ 1 ∧
      (∀ toks, LexesTo st1.rest toks → LexesTo st.rest (bytesToRawString (0x24 :: inner ++ [0x24]) :: toks)) := by
  cases hrest : st.rest with
  | nil => simp [lexNewTok, hrest] at h
  | cons b afterOpen =>
      by_cases hb : b = 0x24
      · subst hb
        unfold lexNewTok at h
        rw [hrest] at h
        obtain ⟨ws1, hws1App, hws1Bl, _⟩ := wsMath_prefix_blanks afterOpen
        rcases hsp : spanNewTok (wsMath afterOpen) with ⟨tokBytes, afterTok⟩
        simp only [hsp] at h
        have hspSpec := spanBytes_spec (fun b => !(isBlankByte b || b == 0x24)) (wsMath afterOpen)
        have hsp' : spanBytes (fun b => !(isBlankByte b || b == 0x24)) (wsMath afterOpen) = (tokBytes, afterTok) := hsp
        rw [hsp'] at hspSpec
        dsimp only at hspSpec
        rcases hspSpec with ⟨hspApp, htokP, hstopTok, _⟩
        cases tokBytes with
        | nil => simp at h
        | cons tb tr =>
            cases afterTok with
            | nil => simp at h
            | cons ab ar =>
                dsimp only at h
                obtain ⟨ws2, hws2App, hws2Bl, _⟩ := wsMath_prefix_blanks (ab :: ar)
                cases hwm2 : wsMath (ab :: ar) with
                | nil => simp [hwm2] at h
                | cons b2 afterClose =>
                    by_cases hb2 : b2 = 0x24
                    · subst hb2
                      simp only [hwm2] at h
                      rw [hwm2] at hws2App
                      rcases hint : internTok (bytesToRawString (tb :: tr)) { st with rest := wsOuter afterClose } with ⟨tid', st'⟩
                      rw [hint] at h
                      by_cases hpar : (tid' == 0 || tid' == 1) = true
                      · simp [hpar] at h
                      · simp only [hpar, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨htidEq, hstEq⟩
                        subst tid'; subst st'
                        have htidNe : tid ≠ 0 ∧ tid ≠ 1 := by
                          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hpar; exact hpar
                        have hst1Rest : st1.rest = wsOuter afterClose := by
                          unfold internTok at hint
                          cases hlu : st.tokMap.lookup (bytesToRawString (tb :: tr)) with
                          | some _ => simp [hlu] at hint; exact hint.2 ▸ rfl
                          | none => simp [hlu] at hint; exact hint.2 ▸ rfl
                        let inner := ws1 ++ (tb :: tr) ++ ws2
                        have hafterOpenEq : afterOpen = inner ++ 0x24 :: afterClose := by
                          calc afterOpen = ws1 ++ wsMath afterOpen := hws1App.symm
                            _ = ws1 ++ ((tb :: tr) ++ (ab :: ar)) := by rw [← hspApp]
                            _ = ws1 ++ ((tb :: tr) ++ (ws2 ++ 0x24 :: afterClose)) := by rw [← hws2App]
                            _ = inner ++ 0x24 :: afterClose := by simp [inner, List.append_assoc]
                        have hblNoDol : ∀ x, isBlankByte x = true → x ≠ 0x24 := by
                          intro x hx; revert x hx; decide
                        have htokNo : ∀ x ∈ tb :: tr, isBlankByte x = false ∧ x ≠ 0x24 := by
                          intro x hx
                          have hp := htokP x hx
                          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
                          exact hp
                        have hnoDol : ∀ x ∈ inner, x ≠ 0x24 := by
                          intro x hx
                          rcases List.mem_append.mp hx with h1 | h2
                          · rcases List.mem_append.mp h1 with hws | htk
                            · exact hblNoDol x (hws1Bl x hws)
                            · exact (htokNo x htk).2
                          · exact hblNoDol x (hws2Bl x h2)
                        have ⟨hlenW, hvW, hlexW⟩ := wsOuter_spec afterClose
                        have hmt : mathTokens [] [] (inside (bytesToRawString (0x24 :: inner ++ [0x24]))) =
                            [bytesToRawString (tb :: tr)] := by
                          rw [inside_math_bytes]
                          unfold mathTokens
                          rw [bytesOf_bytesToRawString]
                          simp only [inner, List.append_assoc]
                          rw [lexGo_empty_blanks ws1 _ hws1Bl]
                          rw [lexGo_empty_nonblanks (tb :: tr) ws2 [] (fun x hx => (htokNo x hx).1)]
                          simp only [List.append_nil]
                          have hne : ((tb :: tr).reverse.map UInt8.toNat).isEmpty = false := by simp
                          cases ws2 with
                          | nil =>
                              simp only [List.map_nil, lexGo, hne, Bool.false_eq_true, ↓reduceIte,
                                List.map_cons, ← List.map_reverse, List.reverse_reverse]
                              rw [← List.map_cons, ofBytes_map_toNat]
                          | cons w wr =>
                              have hwms : isMathSpace w.toNat = true :=
                                (isBlankByte_iff_isMathSpace w).symm.trans (hws2Bl w List.mem_cons_self)
                              have hrestNil : lexGo [] [] [] (wr.map UInt8.toNat) = [] := by
                                rw [show wr = wr ++ [] by simp, lexGo_empty_blanks wr []
                                  (fun x hx => hws2Bl x (List.mem_cons_of_mem _ hx))]
                                rfl
                              simp only [List.map_cons, lexGo, hwms, hne, Bool.false_eq_true, ↓reduceIte,
                                hrestNil, List.singleton_append, List.map_nil,
                                ← List.map_reverse, List.reverse_reverse]
                              rw [← List.map_cons, ofBytes_map_toNat]
                        refine ⟨inner, tb :: tr, afterClose, by simp [hafterOpenEq], hnoDol,
                          List.cons_ne_nil _ _, hst1Rest, ?_, ?_, hmt, hint.symm, htidNe.1, htidNe.2, ?_⟩
                        · rw [hst1Rest, hafterOpenEq]; simp; omega
                        · intro hv
                          rw [hafterOpenEq] at hv
                          have ⟨hvAf, hmTok⟩ := bytesValid_mathTok hv hnoDol
                          exact ⟨hst1Rest ▸ hvW hvAf, hmTok⟩
                        · intro toks ht
                          rw [hafterOpenEq]
                          exact .math hnoDol (hlexW toks (hst1Rest ▸ ht))
                    · exfalso
                      rw [hwm2] at h
                      have hne2 : (match b2 :: afterClose with | 0x24 :: _ => true | _ => false) = false := by
                        cases b2; simp_all
                      split at h
                      · next heq => exact hb2 (List.cons.inj heq).1
                      · cases h
      · exfalso
        unfold lexNewTok at h; rw [hrest] at h
        split at h
        · next heq => exact hb (List.cons.inj heq).1
        · cases h

/-- Exact transcription of `tok.set-prec` (`MM0Spec.module` lines 1678–1684). -/
def tokSetPrec (tid p : Nat) (st : SpecByteState) : Option SpecByteState :=
  match st.tokens[tid]? with
  | none => none
  | some tk =>
      match tk.prec with
      | none => some { st with tokens := st.tokens.set tid { tk with prec := some p } }
      | some oldp => if oldp == p then some st else none

/-- Exact transcription of `pa.insert` / `st.insert-pa` (`MM0Spec.module` lines 1686–1699). -/
def insertPrecAssocList : List (Nat × Bool) → Nat → Bool → Option (List (Nat × Bool))
  | [], p, r => some [(p, r)]
  | (hp, hr) :: t, p, r =>
      if hp == p then
        if hr == r then some ((hp, hr) :: t) else none
      else (insertPrecAssocList t p r).map ((hp, hr) :: ·)

def insertPrecAssoc (p : Nat) (r : Bool) (st : SpecByteState) : Option SpecByteState :=
  (insertPrecAssocList st.precAssoc p r).map fun npas => { st with precAssoc := npas }

/-- Atomic soundness of `internTok` followed by `tokSetPrec` against `Math.Env.setPrec`. -/
theorem internAndSetPrec_refines
    {env : Env} {termMap tokMap : List (String × Nat)}
    {tokens : List SpecTok} {prefixes : List SpecPrefix} {infixes : List SpecInfix}
    {precAssoc : List (Nat × Bool)}
    {st st1 st2 : SpecByteState} {sym : String} {tid p : Nat}
    (hrel : SpecNotationsRel env termMap tokMap tokens prefixes infixes precAssoc)
    (hfields : st.tokMap = tokMap ∧ st.tokens = tokens ∧ st.prefixes = prefixes ∧
               st.infixes = infixes ∧ st.precAssoc = precAssoc ∧ st.termMap = termMap)
    (hp : p ≤ precLim ∨ p = precMax)
    (hin : internTok sym st = (tid, st1))
    (hne0 : tid ≠ 0) (hne1 : tid ≠ 1)
    (hsp : tokSetPrec tid p st1 = some st2) :
    ∃ env',
      env.setPrec sym (natToPrec p) = .ok env' ∧
      st2.rest = st.rest ∧ st2.bytesOk = st.bytesOk ∧
      st2.sortMap = st.sortMap ∧ st2.termMap = st.termMap ∧ st2.thmNames = st.thmNames ∧
      st2.nsorts = st.nsorts ∧ st2.nterms = st.nterms ∧ st2.nthms = st.nthms ∧
      st2.delims = st.delims ∧ st2.coe = st.coe ∧ st2.termSig = st.termSig ∧ st2.theory = st.theory ∧
      st2.prefixes = st.prefixes ∧ st2.infixes = st.infixes ∧ st2.precAssoc = st.precAssoc ∧
      st2.tokMap.lookup sym = some tid ∧
      (∃ tk, st2.tokens[tid]? = some tk ∧ tk.sym = sym ∧ tk.prec = some p ∧
        (tk.pref.isSome = true ↔ (env'.notation? sym).isSome = true) ∧
        (tk.inf.isSome = true ↔ (env'.infix? sym).isSome = true) ∧
        (tk.iny = true ↔ sym ∈ env'.infixy)) ∧
      (∀ s t, st.tokMap.lookup s = some t → st2.tokMap.lookup s = some t) ∧
      SpecNotationsRel env' termMap st2.tokMap st2.tokens st2.prefixes st2.infixes st2.precAssoc := by
  rcases hfields with ⟨htm, htk, hpr, hinf, hpa, htmM⟩
  have hsymNeParen : sym ≠ "(" ∧ sym ≠ ")" := by
    constructor <;> intro heq <;> subst heq
    · have h0 := (hrel.lparen "(").mpr rfl
      unfold internTok at hin; rw [htm, h0] at hin; simp at hin; exact hne0 hin.1.symm
    · have h1 := (hrel.rparen ")").mpr rfl
      unfold internTok at hin; rw [htm, h1] at hin; simp at hin; exact hne1 hin.1.symm
  unfold internTok at hin
  rw [htm] at hin
  cases hlu : tokMap.lookup sym with
  | some existing =>
      simp only [hlu, Prod.mk.injEq] at hin
      rcases hin with ⟨rfl, rfl⟩
      obtain ⟨tk, hget, hsym⟩ := hrel.tokMapDom sym existing hlu
      unfold tokSetPrec at hsp
      rw [htk, hget] at hsp
      cases hprec : tk.prec with
      | none =>
          simp only [hprec, Option.some.injEq] at hsp
          subst st2
          have hcNone : env.consts.lookup sym = none := (hrel.tokPrecNone sym existing tk hlu hget).mp hprec
          set env' : Env := { env with consts := env.consts ++ [(sym, natToPrec p)] }
          have hsetOk : env.setPrec sym (natToPrec p) = .ok env' := by
            simp [Env.setPrec, beq_false_of_ne hsymNeParen.1, beq_false_of_ne hsymNeParen.2, hcNone, env']
          have hlt : existing < tokens.length := (List.getElem?_eq_some_iff.mp hget).1
          have hsetGet : ∀ i, (tokens.set existing { tk with prec := some p })[i]? =
              if i == existing then some { tk with prec := some p } else tokens[i]? := by
            intro i
            by_cases hi : i = existing
            · subst i; simp [List.getElem?_set_self hlt]
            · simp [List.getElem?_set_ne (Ne.symm hi), beq_false_of_ne hi]
          have hconstsLook : ∀ s, env'.consts.lookup s =
              if s == sym then some (natToPrec p) else env.consts.lookup s := by
            intro s; simp only [env', lookup_append_single]
            by_cases h : s = sym
            · subst s; simp [hcNone]
            · cases env.consts.lookup s <;> simp [beq_false_of_ne h]
          refine ⟨env', hsetOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, htm ▸ hlu, ?_, fun _ _ h => h, ?_⟩
          · refine ⟨{ tk with prec := some p }, by dsimp only; rw [hsetGet]; simp, hsym, rfl,
              hrel.tokPrefIff sym existing tk hlu hget,
              hrel.tokInfIff sym existing tk hlu hget,
              hrel.tokInyIff sym existing tk hlu hget⟩
          · dsimp only; rw [htm, hpr, hinf, hpa]
            exact
              { lparen := hrel.lparen
                rparen := hrel.rparen
                isConst := fun s => by
                  rw [hrel.isConst s]
                  simp only [Env.isConst, env', List.any_append, List.any_cons, List.any_nil, Bool.or_false]
                  by_cases h : s = sym
                  · subst s
                    have hsome : (tokMap.lookup sym).isSome = true := by simp [hlu]
                    rw [hrel.isConst sym] at hsome
                    simp [Env.isConst] at hsome ⊢
                    rcases hsome with (rfl | rfl) | h' <;> simp_all
                  · simp [beq_false_of_ne (Ne.symm h)]
                tokMapDom := fun s t hl => by
                  rw [hsetGet t]
                  by_cases ht : t = existing
                  · subst t
                    have hsEq := hrel.tokMapInj s sym existing hl hlu
                    subst s; exact ⟨{ tk with prec := some p }, by simp, hsym⟩
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
                    exact hrel.tokMapDom s t hl
                tokMapInj := hrel.tokMapInj
                tokSymMap := fun t tk' hg => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'; exact hsym ▸ hlu
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.tokSymMap t tk' hg
                infixyInConsts := fun s hm => by
                  rw [hconstsLook]
                  by_cases h : s = sym
                  · subst s; simp
                  · simp [beq_false_of_ne h, hrel.infixyInConsts s hm]
                notaInConsts := fun s hm => by
                  rw [hconstsLook]
                  by_cases h : s = sym
                  · subst s; simp
                  · simp [beq_false_of_ne h, hrel.notaInConsts s hm]
                infInConsts := fun s hm => by
                  rw [hconstsLook]
                  by_cases h : s = sym
                  · subst s; simp
                  · simp [beq_false_of_ne h, hrel.infInConsts s hm]
                prefInRange := fun t tk' pid hg hp => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'; exact hrel.prefInRange existing tk pid hget hp
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.prefInRange t tk' pid hg hp
                infInRange := fun t tk' iid hg hi => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'; exact hrel.infInRange existing tk iid hget hi
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.infInRange t tk' iid hg hi
                tokPrecSome := fun s t tk' q hl hg => by
                  rw [hsetGet t] at hg; rw [hconstsLook]
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'
                    have hsEq := hrel.tokMapInj s sym existing hl hlu
                    subst s
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
                    constructor
                    · rintro rfl; exact ⟨hp, rfl⟩
                    · rintro ⟨hq, hnp⟩; exact natToPrec_inj hp hq hnp
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    have hsne : s ≠ sym := fun h => by subst s; rw [hlu] at hl; exact ht (Option.some.inj hl).symm
                    simp only [beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte]
                    exact hrel.tokPrecSome s t tk' q hl hg
                tokPrecNone := fun s t tk' hl hg => by
                  rw [hsetGet t] at hg; rw [hconstsLook]
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'
                    have hsEq := hrel.tokMapInj s sym existing hl hlu
                    subst s; simp
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    have hsne : s ≠ sym := fun h => by subst s; rw [hlu] at hl; exact ht (Option.some.inj hl).symm
                    simp only [beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte]
                    exact hrel.tokPrecNone s t tk' hl hg
                tokPrefIff := fun s t tk' hl hg => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'; have := hrel.tokMapInj s sym existing hl hlu; subst s
                    exact hrel.tokPrefIff sym existing tk hlu hget
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.tokPrefIff s t tk' hl hg
                tokInfIff := fun s t tk' hl hg => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'; have := hrel.tokMapInj s sym existing hl hlu; subst s
                    exact hrel.tokInfIff sym existing tk hlu hget
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.tokInfIff s t tk' hl hg
                tokInyIff := fun s t tk' hl hg => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'; have := hrel.tokMapInj s sym existing hl hlu; subst s
                    exact hrel.tokInyIff sym existing tk hlu hget
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.tokInyIff s t tk' hl hg
                precAssocSome := hrel.precAssocSome
                precAssocNone := hrel.precAssocNone
                tokPref := fun s t tk' pid tp pr hl hg hpf hpr' hpget => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'
                    have hsEq := hrel.tokMapInj s sym existing hl hlu
                    subst s
                    have hpfSome : (env.notation? sym).isSome = true :=
                      (hrel.tokPrefIff sym existing tk hlu hget).mp (by rw [show tk.pref = some pid from hpf]; rfl)
                    have hcs := hrel.notaInConsts sym hpfSome
                    rw [hcNone] at hcs; cases hcs
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.tokPref s t tk' pid tp pr hl hg hpf hpr' hpget
                tokInf := fun s t tk' iid tp hl hg hif hpr' => by
                  rw [hsetGet t] at hg
                  by_cases ht : t = existing
                  · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                    subst tk'
                    have hsEq := hrel.tokMapInj s sym existing hl hlu
                    subst s
                    have hifSome : (env.infix? sym).isSome = true :=
                      (hrel.tokInfIff sym existing tk hlu hget).mp (by rw [show tk.inf = some iid from hif]; rfl)
                    have hcs := hrel.infInConsts sym hifSome
                    rw [hcNone] at hcs; cases hcs
                  · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                    exact hrel.tokInf s t tk' iid tp hl hg hif hpr' }
      | some oldp =>
          simp only [hprec] at hsp
          by_cases heq : (oldp == p) = true
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hsp
            subst st2
            have hop : oldp = p := eq_of_beq heq
            subst oldp
            have ⟨_, hcl⟩ := (hrel.tokPrecSome sym existing tk p hlu hget).mp hprec
            have hsetOk : env.setPrec sym (natToPrec p) = .ok env := by
              simp [Env.setPrec, beq_false_of_ne hsymNeParen.1, beq_false_of_ne hsymNeParen.2, hcl]
            refine ⟨env, hsetOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, htm ▸ hlu, ?_, fun _ _ h => h, ?_⟩
            · exact ⟨tk, htk ▸ hget, hsym, hprec,
                hrel.tokPrefIff sym existing tk hlu hget,
                hrel.tokInfIff sym existing tk hlu hget,
                hrel.tokInyIff sym existing tk hlu hget⟩
            · rw [htm, htk, hpr, hinf, hpa]; exact hrel
          · simp only [heq] at hsp; cases hsp
  | none =>
      simp only [hlu, Prod.mk.injEq] at hin
      rcases hin with ⟨rfl, rfl⟩
      unfold tokSetPrec at hsp
      rw [htk] at hsp
      have hgetNew : (tokens ++ [⟨sym, none, none, false, none⟩])[tokens.length]? =
          some ⟨sym, none, none, false, none⟩ := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [hgetNew] at hsp
      simp only [Option.some.injEq] at hsp
      subst st2
      have hnotConstBool : env.isConst sym = false := by
        rw [← hrel.isConst sym, hlu]; rfl
      have hcNone : env.consts.lookup sym = none := by
        unfold Env.isConst at hnotConstBool
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotConstBool
        have hfalse := hnotConstBool.2
        rw [← lookup_isSome_iff_any] at hfalse
        cases hl' : env.consts.lookup sym with
        | none => rfl
        | some _ => simp [hl'] at hfalse
      set env' : Env := { env with consts := env.consts ++ [(sym, natToPrec p)] }
      have hsetOk : env.setPrec sym (natToPrec p) = .ok env' := by
        simp [Env.setPrec, beq_false_of_ne hsymNeParen.1, beq_false_of_ne hsymNeParen.2, hcNone, env']
      have hsetEq : (tokens ++ [(⟨sym, none, none, false, none⟩ : SpecTok)]).set tokens.length
          ⟨sym, none, none, false, some p⟩ =
          tokens ++ [⟨sym, none, none, false, some p⟩] := by
        simp [List.set_append_right]
      have hlook : ∀ s, (tokMap ++ [(sym, tokens.length)]).lookup s =
          if s == sym then some tokens.length else tokMap.lookup s := by
        intro s; rw [lookup_append_single]
        by_cases h : s = sym
        · subst s; simp [hlu]
        · cases tokMap.lookup s <;> simp [beq_false_of_ne h]
      have hmono : ∀ s t, tokMap.lookup s = some t → (tokMap ++ [(sym, tokens.length)]).lookup s = some t := by
        intro s t hs; rw [lookup_append_single, hs]
      have hltLen : ∀ s t, tokMap.lookup s = some t → t < tokens.length := by
        intro s t hs; exact (List.getElem?_eq_some_iff.mp (hrel.tokMapDom s t hs).choose_spec.1).1
      have hlenGe2 : 2 ≤ tokens.length := by
        have h1 := hltLen ")" 1 ((hrel.rparen ")").mpr rfl); omega
      have hconstsLook : ∀ s, env'.consts.lookup s =
          if s == sym then some (natToPrec p) else env.consts.lookup s := by
        intro s; simp only [env', lookup_append_single]
        by_cases h : s = sym
        · subst s; simp [hcNone]
        · cases env.consts.lookup s <;> simp [beq_false_of_ne h]
      have hnotIny : sym ∉ env.infixy := by
        intro hm; have hs := hrel.infixyInConsts sym hm; rw [hcNone] at hs; simp at hs
      have hnotNota : (env.notation? sym).isSome = false := by
        cases h : (env.notation? sym).isSome with
        | false => rfl
        | true => have hs := hrel.notaInConsts sym h; rw [hcNone] at hs; simp at hs
      have hnotInf : (env.infix? sym).isSome = false := by
        cases h : (env.infix? sym).isSome with
        | false => rfl
        | true => have hs := hrel.infInConsts sym h; rw [hcNone] at hs; simp at hs
      have hgetApp : ∀ i, (tokens ++ [⟨sym, none, none, false, some p⟩])[i]? =
          if i == tokens.length then some ⟨sym, none, none, false, some p⟩ else tokens[i]? := by
        intro i
        by_cases hi : i = tokens.length
        · subst i; simp
        · by_cases hlt : i < tokens.length
          · simp [List.getElem?_append_left hlt, beq_false_of_ne hi]
          · have hgt : tokens.length < i := by omega
            have hge1 : tokens.length + 1 ≤ i := hgt
            rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
            simp [beq_false_of_ne hi]
      have htokMapInjNew : ∀ s1 s2 t,
          (tokMap ++ [(sym, tokens.length)]).lookup s1 = some t →
          (tokMap ++ [(sym, tokens.length)]).lookup s2 = some t → s1 = s2 := by
        intro s1 s2 t h1 h2
        rw [hlook] at h1 h2
        by_cases hs1 : s1 = sym <;> by_cases hs2 : s2 = sym
        · rw [hs1, hs2]
        · subst s1; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1
          subst t; simp only [beq_false_of_ne hs2, Bool.false_eq_true, ↓reduceIte] at h2
          have := hltLen s2 tokens.length h2; omega
        · subst s2; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
          subst t; simp only [beq_false_of_ne hs1, Bool.false_eq_true, ↓reduceIte] at h1
          have := hltLen s1 tokens.length h1; omega
        · simp only [beq_false_of_ne hs1, beq_false_of_ne hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2
          exact hrel.tokMapInj s1 s2 t h1 h2
      refine ⟨env', hsetOk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, by dsimp only; rw [htk, hlook]; simp, ?_, fun s t hs => by dsimp only; exact htm ▸ hmono s t (htm ▸ hs), ?_⟩
      · refine ⟨⟨sym, none, none, false, some p⟩, by dsimp only; rw [htk, hsetEq, hgetApp]; simp, rfl, rfl,
          ?_, ?_, by simp [env', hnotIny]⟩
        · rw [show env'.notation? sym = env.notation? sym from rfl, hnotNota]; simp
        · rw [show env'.infix? sym = env.infix? sym from rfl, hnotInf]; simp
      · dsimp only; rw [hsetEq, hpr, hinf, hpa]
        exact
          { lparen := fun s => by
              rw [hlook]
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, hsymNeParen.1, iff_false]; omega
              · simp [beq_false_of_ne hs, hrel.lparen s]
            rparen := fun s => by
              rw [hlook]
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, hsymNeParen.2, iff_false]; omega
              · simp [beq_false_of_ne hs, hrel.rparen s]
            isConst := fun s => by
              rw [hlook]
              by_cases hs : s = sym
              · subst s; simp [Env.isConst, env']
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
                rw [hrel.isConst s]
                simp [Env.isConst, env', beq_false_of_ne (Ne.symm hs)]
            tokMapDom := fun s t hl => by
              rw [hlook] at hl; rw [hgetApp]
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; exact ⟨⟨sym, none, none, false, some p⟩, by simp, rfl⟩
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte]
                exact hrel.tokMapDom s t hl
            tokMapInj := htokMapInjNew
            tokSymMap := fun t tk' hg => by
              rw [hgetApp] at hg; rw [hlook]
              by_cases ht : t = tokens.length
              · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; simp
              · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                have hsm := hrel.tokSymMap t tk' hg
                have hne : tk'.sym ≠ sym := fun h => by rw [h, hlu] at hsm; cases hsm
                simp [beq_false_of_ne hne, hsm]
            infixyInConsts := fun s hm => by
              rw [hconstsLook]
              by_cases h : s = sym
              · subst s; simp
              · simp [beq_false_of_ne h, hrel.infixyInConsts s hm]
            notaInConsts := fun s hm => by
              rw [hconstsLook]
              by_cases h : s = sym
              · subst s; simp
              · simp [beq_false_of_ne h, hrel.notaInConsts s hm]
            infInConsts := fun s hm => by
              rw [hconstsLook]
              by_cases h : s = sym
              · subst s; simp
              · simp [beq_false_of_ne h, hrel.infInConsts s hm]
            prefInRange := fun t tk' pid hg hp => by
              rw [hgetApp] at hg
              by_cases ht : t = tokens.length
              · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; cases hp
              · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.prefInRange t tk' pid hg hp
            infInRange := fun t tk' iid hg hi => by
              rw [hgetApp] at hg
              by_cases ht : t = tokens.length
              · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; cases hi
              · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.infInRange t tk' iid hg hi
            tokPrecSome := fun s t tk' q hl hg => by
              rw [hlook] at hl; rw [hgetApp] at hg; rw [hconstsLook]
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
                constructor
                · rintro rfl; exact ⟨hp, rfl⟩
                · rintro ⟨hq, hnp⟩; exact natToPrec_inj hp hq hnp
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.tokPrecSome s t tk' q hl hg
            tokPrecNone := fun s t tk' hl hg => by
              rw [hlook] at hl; rw [hgetApp] at hg; rw [hconstsLook]
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; simp
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.tokPrecNone s t tk' hl hg
            tokPrefIff := fun s t tk' hl hg => by
              rw [hlook] at hl; rw [hgetApp] at hg
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'
                rw [show env'.notation? sym = env.notation? sym from rfl, hnotNota]; simp
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.tokPrefIff s t tk' hl hg
            tokInfIff := fun s t tk' hl hg => by
              rw [hlook] at hl; rw [hgetApp] at hg
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'
                rw [show env'.infix? sym = env.infix? sym from rfl, hnotInf]; simp
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.tokInfIff s t tk' hl hg
            tokInyIff := fun s t tk' hl hg => by
              rw [hlook] at hl; rw [hgetApp] at hg
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; simp [env', hnotIny]
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.tokInyIff s t tk' hl hg
            precAssocSome := hrel.precAssocSome
            precAssocNone := hrel.precAssocNone
            tokPref := fun s t tk' pid tp pr hl hg hpf hpr' hpget => by
              rw [hlook] at hl; rw [hgetApp] at hg
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; cases hpf
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte] at hg
                obtain ⟨n, hnf, hvtp, hnp, htmL, hts, hlits⟩ := hrel.tokPref s t tk' pid tp pr hl hg hpf hpr' hpget
                exact ⟨n, hnf, hvtp, hnp, htmL, hts, specLitsRel_mono hmono htokMapInjNew hlits⟩
            tokInf := fun s t tk' iid tp hl hg hif hpr' => by
              rw [hlook] at hl; rw [hgetApp] at hg
              by_cases hs : s = sym
              · subst s; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl
                subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
                subst tk'; cases hif
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hl
                have hlt := hltLen s t hl
                simp only [beq_false_of_ne (Nat.ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte] at hg
                exact hrel.tokInf s t tk' iid tp hl hg hif hpr' }

theorem insertPrecAssocList_spec (pas : List (Nat × Bool)) (p : Nat) (r : Bool)
    {npas : List (Nat × Bool)} (h : insertPrecAssocList pas p r = some npas) :
    (pas.lookup p = none ∧ npas = pas ++ [(p, r)]) ∨
    (pas.lookup p = some r ∧ npas = pas) := by
  induction pas generalizing npas with
  | nil =>
      simp only [insertPrecAssocList, Option.some.injEq] at h
      subst npas; exact Or.inl ⟨rfl, rfl⟩
  | cons hd tl ih =>
      rcases hd with ⟨hp, hr⟩
      unfold insertPrecAssocList at h
      by_cases hpeq : (hp == p) = true
      · simp only [hpeq, ↓reduceIte] at h
        have hpe : hp = p := eq_of_beq hpeq
        subst hp
        by_cases hreq : (hr == r) = true
        · simp only [hreq, ↓reduceIte, Option.some.injEq] at h
          subst npas
          have hre : hr = r := eq_of_beq hreq
          subst hr
          exact Or.inr ⟨by simp, rfl⟩
        · simp only [hreq] at h; cases h
      · have hne : p ≠ hp := fun heq => hpeq (by subst heq; simp)
        simp only [hpeq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨tl', htl', rfl⟩ := h
        rcases ih htl' with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
        · exact Or.inl ⟨by simp [List.lookup_cons, beq_false_of_ne hne, hl], rfl⟩
        · exact Or.inr ⟨by simp [List.lookup_cons, beq_false_of_ne hne, hl], rfl⟩

/-- Soundness of `insertPrecAssoc` against `Math.Env.setAssoc`. -/
theorem insertPrecAssoc_refines
    {env : Env} {termMap tokMap : List (String × Nat)}
    {tokens : List SpecTok} {prefixes : List SpecPrefix} {infixes : List SpecInfix}
    {st st1 : SpecByteState} {p : Nat} {r : Bool}
    (hrel : SpecNotationsRel env termMap tokMap tokens prefixes infixes st.precAssoc)
    (hp : p ≤ precLim ∨ p = precMax)
    (hins : insertPrecAssoc p r st = some st1) :
    ∃ env',
      env.setAssoc (natToPrec p) r = .ok env' ∧
      st1 = { st with precAssoc := st1.precAssoc } ∧
      SpecNotationsRel env' termMap tokMap tokens prefixes infixes st1.precAssoc := by
  unfold insertPrecAssoc at hins
  rw [Option.map_eq_some_iff] at hins
  obtain ⟨npas, hlist, rfl⟩ := hins
  rcases insertPrecAssocList_spec st.precAssoc p r hlist with ⟨hnone, rfl⟩ | ⟨hsome, rfl⟩
  · have hEnvNone : env.assoc.lookup (natToPrec p) = none := (hrel.precAssocNone p hp).mp hnone
    set env' : Env := { env with assoc := env.assoc ++ [(natToPrec p, r)] }
    refine ⟨env', by simp [Env.setAssoc, hEnvNone, env'], rfl,
      { lparen := hrel.lparen
        rparen := hrel.rparen
        isConst := hrel.isConst
        tokMapDom := hrel.tokMapDom
        tokMapInj := hrel.tokMapInj
        tokSymMap := hrel.tokSymMap
        infixyInConsts := hrel.infixyInConsts
        notaInConsts := hrel.notaInConsts
        infInConsts := hrel.infInConsts
        prefInRange := hrel.prefInRange
        infInRange := hrel.infInRange
        tokPrecSome := hrel.tokPrecSome
        tokPrecNone := hrel.tokPrecNone
        tokPrefIff := hrel.tokPrefIff
        tokInfIff := hrel.tokInfIff
        tokInyIff := hrel.tokInyIff
        precAssocSome := fun q rq hq => by
          simp only [env', lookup_append_single]
          by_cases hqp : q = p
          · subst q; simp [hnone, hEnvNone]
          · have hnp : natToPrec q ≠ natToPrec p := fun h => hqp (natToPrec_inj hq hp h)
            cases h1 : st.precAssoc.lookup q with
            | none =>
                have h2 := (hrel.precAssocNone q hq).mp h1
                simp [h2, beq_false_of_ne hqp, beq_false_of_ne hnp]
            | some r0 =>
                have h2 := (hrel.precAssocSome q r0 hq).mp h1
                simp [h2]
        precAssocNone := fun q hq => by
          simp only [env', lookup_append_single]
          by_cases hqp : q = p
          · subst q; simp [hnone, hEnvNone]
          · have hnp : natToPrec q ≠ natToPrec p := fun h => hqp (natToPrec_inj hq hp h)
            cases h1 : st.precAssoc.lookup q with
            | none =>
                have h2 := (hrel.precAssocNone q hq).mp h1
                simp [h2, beq_false_of_ne hqp, beq_false_of_ne hnp]
            | some r0 =>
                have h2 := (hrel.precAssocSome q r0 hq).mp h1
                simp [h2]
        tokPref := hrel.tokPref
        tokInf := hrel.tokInf }⟩
  · have hEnvSome : env.assoc.lookup (natToPrec p) = some r := (hrel.precAssocSome p r hp).mp hsome
    exact ⟨env, by simp [Env.setAssoc, hEnvSome], rfl, hrel⟩

/-! ### `stmt.delimiter` (`MM0Spec.module` lines 1759–1795) -/

private theorem wsMath_length_le (bs : List UInt8) : (wsMath bs).length ≤ bs.length := by
  obtain ⟨pre, happ, _, _⟩ := wsMath_prefix_blanks bs
  have := congrArg List.length happ
  simp only [List.length_append] at this
  omega

/-- Exact transcription of `stmt.delimiter.loop` (`MM0Spec.module` lines 1766–1781). -/
def stmtDelimiterLoop (flag : Nat) : List UInt8 → (Nat → Nat) → Option ((Nat → Nat) × List UInt8)
  | [], _ => none
  | b :: rest, dt =>
      if b == 0x24 then some (dt, rest)
      else if isIdentRestByte b then none
      else
        match rest with
        | [] => none
        | b2 :: rest2 =>
            if isBlankByte b2 || b2 == 0x24 then
              stmtDelimiterLoop flag (wsMath (b2 :: rest2)) (addDelimFlag dt b.toNat flag)
            else none
termination_by bs => bs.length
decreasing_by
  have := wsMath_length_le (b2 :: rest2)
  simp only [List.length_cons] at this ⊢
  omega

/-- Exact transcription of `stmt.delimiter` (`MM0Spec.module` lines 1759–1795). -/
def stmtDelimiter (st : SpecByteState) : Option SpecByteState :=
  match st.rest with
  | 0x24 :: afterOpen1 =>
      let start1 := wsMath afterOpen1
      match stmtDelimiterLoop 1 start1 st.delims with
      | none => none
      | some (dt1, afterClose1) =>
          match wsOuter afterClose1 with
          | 0x3B :: afterSemi =>
              match stmtDelimiterLoop 2 start1 dt1 with
              | none => none
              | some (dt2, _) => some { st with rest := wsOuter afterSemi, delims := dt2 }
          | 0x24 :: afterOpen2 =>
              match stmtDelimiterLoop 2 (wsMath afterOpen2) dt1 with
              | none => none
              | some (dt2, afterClose2) =>
                  match chOuter 0x3B (wsOuter afterClose2) with
                  | none => none
                  | some rest' => some { st with rest := rest', delims := dt2 }
          | _ => none
  | _ => none

private theorem stmtDelimiterLoop_spec (flag : Nat) :
    ∀ (bs : List UInt8) (dt dt' : Nat → Nat) (after : List UInt8),
      (∀ c r, bs = c :: r → isBlankByte c = false) →
      stmtDelimiterLoop flag bs dt = some (dt', after) →
      ∃ (inner chars : List UInt8),
        bs = inner ++ 0x24 :: after ∧
        (∀ x ∈ inner, x ≠ 0x24) ∧
        (∀ c ∈ chars, c.toNat ≠ 32 ∧ c.toNat ≠ 10 ∧ c.toNat ≠ 36) ∧
        lexGo [] [] [] (inner.map UInt8.toNat) = chars.map (fun c => [c.toNat]) ∧
        dt' = chars.foldl (fun d c => addDelimFlag d c.toNat flag) dt := by
  intro bs
  suffices key : ∀ n (bs : List UInt8) (dt dt' : Nat → Nat) (after : List UInt8),
      bs.length ≤ n →
      (∀ c r, bs = c :: r → isBlankByte c = false) →
      stmtDelimiterLoop flag bs dt = some (dt', after) →
      ∃ (inner chars : List UInt8),
        bs = inner ++ 0x24 :: after ∧
        (∀ x ∈ inner, x ≠ 0x24) ∧
        (∀ c ∈ chars, c.toNat ≠ 32 ∧ c.toNat ≠ 10 ∧ c.toNat ≠ 36) ∧
        lexGo [] [] [] (inner.map UInt8.toNat) = chars.map (fun c => [c.toNat]) ∧
        dt' = chars.foldl (fun d c => addDelimFlag d c.toNat flag) dt from
    fun dt dt' after hhead hrun => key bs.length bs dt dt' after (Nat.le_refl _) hhead hrun
  intro n
  induction n with
  | zero =>
      intro bs dt dt' after hlen _ hrun
      cases bs with
      | nil => rw [stmtDelimiterLoop.eq_def] at hrun; cases hrun
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs dt dt' after hlen hhead hrun
      cases bs with
      | nil => rw [stmtDelimiterLoop.eq_def] at hrun; cases hrun
      | cons b rest =>
          rw [stmtDelimiterLoop.eq_def] at hrun
          by_cases hdol : (b == 0x24) = true
          · simp only [hdol, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
            rcases hrun with ⟨rfl, rfl⟩
            have hbEq : b = 0x24 := eq_of_beq hdol
            subst hbEq
            exact ⟨[], [], rfl, by simp, by simp, rfl, rfl⟩
          · simp only [hdol, Bool.false_eq_true, ↓reduceIte] at hrun
            have hbNoDol : b ≠ 0x24 := beq_eq_false_iff_ne.mp (by cases h : (b == 0x24) <;> simp_all)
            have hbNotBlank : isBlankByte b = false := hhead b rest rfl
            have hb32 : b.toNat ≠ 32 ∧ b.toNat ≠ 10 ∧ b.toNat ≠ 36 := by
              have hms : isMathSpace b.toNat = false := (isBlankByte_iff_isMathSpace b).symm.trans hbNotBlank
              unfold isMathSpace at hms
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hms
              exact ⟨hms.1, hms.2, fun h36 => hbNoDol (uint8_eq_of_toNat h36)⟩
            by_cases hid : isIdentRestByte b = true
            · simp [hid] at hrun
            · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hrun
              cases rest with
              | nil => simp at hrun
              | cons b2 rest2 =>
                  by_cases hsep : (isBlankByte b2 || b2 == 0x24) = true
                  · simp only [hsep, ↓reduceIte] at hrun
                    obtain ⟨ws, hwsApp, hwsBl, hwsHead⟩ := wsMath_prefix_blanks (b2 :: rest2)
                    have hwmLen : (wsMath (b2 :: rest2)).length ≤ n := by
                      have := wsMath_length_le (b2 :: rest2)
                      simp only [List.length_cons] at hlen this ⊢
                      omega
                    obtain ⟨inner1, chars1, hwmEq, hnoDol1, hchars1, hlex1, hdt1⟩ :=
                      ih (wsMath (b2 :: rest2)) (addDelimFlag dt b.toNat flag) dt' after hwmLen hwsHead hrun
                    have hblNoDol : ∀ x, isBlankByte x = true → x ≠ 0x24 := by
                      intro x hx; revert x hx; decide
                    refine ⟨b :: (ws ++ inner1), b :: chars1, ?_, ?_, ?_, ?_, hdt1⟩
                    · simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
                      rw [← hwmEq, hwsApp]
                    · intro x hx
                      rcases List.mem_cons.mp hx with rfl | h1
                      · exact hbNoDol
                      · rcases List.mem_append.mp h1 with hws | hin1
                        · exact hblNoDol x (hwsBl x hws)
                        · exact hnoDol1 x hin1
                    · intro c hc
                      rcases List.mem_cons.mp hc with rfl | htl
                      · exact hb32
                      · exact hchars1 c htl
                    · have hbMs : isMathSpace b.toNat = false := (isBlankByte_iff_isMathSpace b).symm.trans hbNotBlank
                      simp only [List.map_cons, List.map_append, lexGo, hbMs, Bool.false_eq_true, ↓reduceIte]
                      cases ws with
                      | nil =>
                          simp only [List.nil_append] at hwsApp ⊢
                          simp only [Bool.or_eq_true, beq_iff_eq] at hsep
                          rcases hsep with hbl2 | hdol2
                          · have := hwsHead b2 rest2 hwsApp; rw [hbl2] at this; exact Bool.noConfusion this
                          · subst hdol2
                            rw [hwsApp] at hwmEq
                            cases inner1 with
                            | nil => simp [lexGo] at hlex1 ⊢; rw [hlex1]
                            | cons u ur =>
                                simp only [List.cons_append, List.cons.injEq] at hwmEq
                                exact absurd hwmEq.1.symm (hnoDol1 u List.mem_cons_self)
                      | cons w wr =>
                          have hwMs : isMathSpace w.toNat = true :=
                            (isBlankByte_iff_isMathSpace w).symm.trans (hwsBl w List.mem_cons_self)
                          simp only [List.map_cons, List.cons_append, lexGo, hwMs, ↓reduceIte,
                            List.isEmpty_cons, Bool.false_eq_true, List.reverse_cons, List.reverse_nil,
                            List.nil_append]
                          rw [← List.map_append, lexGo_empty_blanks wr inner1
                            (fun x hx => hwsBl x (List.mem_cons_of_mem _ hx)), hlex1]
                  · simp [hsep] at hrun

private theorem stmtDelimiterLoop_det (flag1 flag2 : Nat) (bs : List UInt8) (dt1 dt2 : Nat → Nat) :
    ∀ {dt1' dt2' : Nat → Nat} {after1 after2 : List UInt8},
      stmtDelimiterLoop flag1 bs dt1 = some (dt1', after1) →
      stmtDelimiterLoop flag2 bs dt2 = some (dt2', after2) →
      after1 = after2 := by
  suffices key : ∀ n (bs : List UInt8) (dt1 dt2 dt1' dt2' : Nat → Nat) (after1 after2 : List UInt8),
      bs.length ≤ n →
      stmtDelimiterLoop flag1 bs dt1 = some (dt1', after1) →
      stmtDelimiterLoop flag2 bs dt2 = some (dt2', after2) →
      after1 = after2 from
    fun {dt1' dt2' after1 after2} h1 h2 => key bs.length bs dt1 dt2 dt1' dt2' after1 after2 (Nat.le_refl _) h1 h2
  intro n
  induction n with
  | zero =>
      intro bs _ _ _ _ _ _ hlen h1 _
      cases bs with
      | nil => rw [stmtDelimiterLoop.eq_def] at h1; cases h1
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro bs dt1 dt2 dt1' dt2' after1 after2 hlen h1 h2
      cases bs with
      | nil => rw [stmtDelimiterLoop.eq_def] at h1; cases h1
      | cons b rest =>
          rw [stmtDelimiterLoop.eq_def] at h1 h2
          by_cases hdol : (b == 0x24) = true
          · simp only [hdol, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 h2
            exact h1.2.symm.trans h2.2
          · simp only [hdol, Bool.false_eq_true, ↓reduceIte] at h1 h2
            by_cases hid : isIdentRestByte b = true
            · simp [hid] at h1
            · simp only [hid, Bool.false_eq_true, ↓reduceIte] at h1 h2
              cases rest with
              | nil => simp at h1
              | cons b2 rest2 =>
                  by_cases hsep : (isBlankByte b2 || b2 == 0x24) = true
                  · simp only [hsep, ↓reduceIte] at h1 h2
                    have hwmLen : (wsMath (b2 :: rest2)).length ≤ n := by
                      have := wsMath_length_le (b2 :: rest2)
                      simp only [List.length_cons] at hlen this ⊢
                      omega
                    exact ih (wsMath (b2 :: rest2)) _ _ dt1' dt2' after1 after2 hwmLen h1 h2
                  · simp [hsep] at h1

private theorem delimsRel_foldl_left (chars : List UInt8)
    (hc : ∀ c ∈ chars, c.toNat ≠ 32 ∧ c.toNat ≠ 10 ∧ c.toNat ≠ 36) :
    ∀ {left right : List Nat} {dt : Nat → Nat},
      DelimsRel left right dt →
      DelimsRel (left ++ chars.map UInt8.toNat) right
        (chars.foldl (fun d c => addDelimFlag d c.toNat 1) dt) := by
  induction chars with
  | nil => intro left right dt h; simpa using h
  | cons c tl ih =>
      intro left right dt h
      have ⟨h32, h10, h36⟩ := hc c List.mem_cons_self
      have h1 := delimsRel_addLeft h h32 h10 h36
      have h2 := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h1
      simpa [List.foldl_cons, List.map_cons, List.append_assoc] using h2

private theorem delimsRel_foldl_right (chars : List UInt8)
    (hc : ∀ c ∈ chars, c.toNat ≠ 32 ∧ c.toNat ≠ 10 ∧ c.toNat ≠ 36) :
    ∀ {left right : List Nat} {dt : Nat → Nat},
      DelimsRel left right dt →
      DelimsRel left (right ++ chars.map UInt8.toNat)
        (chars.foldl (fun d c => addDelimFlag d c.toNat 2) dt) := by
  induction chars with
  | nil => intro left right dt h; simpa using h
  | cons c tl ih =>
      intro left right dt h
      have ⟨h32, h10, h36⟩ := hc c List.mem_cons_self
      have h1 := delimsRel_addRight h h32 h10 h36
      have h2 := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h1
      simpa [List.foldl_cons, List.map_cons, List.append_assoc] using h2

private theorem addDelimiters_map_chars (env : Env) (lChars rChars : List UInt8) :
    env.addDelimiters (lChars.map fun c => ofBytes [c.toNat]) (rChars.map fun c => ofBytes [c.toNat]) =
      .ok { env with left := env.left ++ lChars.map UInt8.toNat, right := env.right ++ rChars.map UInt8.toNat } := by
  have hmapM : ∀ (f : String → Except String Nat),
      (∀ c : UInt8, f (ofBytes [c.toNat]) = .ok c.toNat) →
      ∀ (cs : List UInt8), (cs.map fun c => ofBytes [c.toNat]).mapM f = .ok (cs.map UInt8.toNat) := by
    intro f hf cs
    induction cs with
    | nil => rfl
    | cons c tl ih =>
        simp only [List.map_cons, List.mapM_cons, hf c, bind, Except.bind, pure, Except.pure]
        rw [ih]
  unfold Env.addDelimiters
  dsimp only
  simp only [bind, Except.bind, pure, Except.pure]
  have hone : ∀ c : UInt8, (match bytesOf (ofBytes [c.toNat]) with
      | [b] => Except.ok b
      | _ => Except.error s!"delimiter {ofBytes [c.toNat]} is not one character") = .ok c.toNat := by
    intro c
    have hbo : bytesOf (ofBytes [c.toNat]) = [c.toNat] := by
      unfold bytesOf ofBytes; simp [char_ofNat_uint8_toNat]
    rw [hbo]
  rw [hmapM _ hone lChars, hmapM _ hone rChars]

theorem coeStateRel_of_env_eq {e1 e2 : Env} {sortIdx termIdx : List (String × Nat)}
    {nsorts : Nat} {st : CoeState}
    (h : CoeStateRel e1 sortIdx termIdx nsorts st)
    (hcoe : e2.coercions = e1.coercions) (hsrt : e2.sorts = e1.sorts) :
    CoeStateRel e2 sortIdx termIdx nsorts st where
  coeInRange := h.coeInRange
  provInRange := h.provInRange
  coeOne := hcoe ▸ h.coeOne
  reachesIff := hcoe ▸ h.reachesIff
  compForest := h.compForest
  compIff := hcoe ▸ h.compIff
  provSome := fun a s1 ps ha => by simpa [Env.provableReach, hcoe, hsrt] using h.provSome a s1 ps ha
  provNone := fun a s1 ha => by simpa [Env.provableReach, hcoe, hsrt] using h.provNone a s1 ha

theorem notationsRel_of_env_eq {e1 e2 : Env} {termMap tokMap : List (String × Nat)}
    {tokens : List SpecTok} {prefixes : List SpecPrefix} {infixes : List SpecInfix}
    {precAssoc : List (Nat × Bool)}
    (h : SpecNotationsRel e1 termMap tokMap tokens prefixes infixes precAssoc)
    (hc : e2.consts = e1.consts) (hiy : e2.infixy = e1.infixy)
    (hn : e2.notations = e1.notations) (hi : e2.infixes = e1.infixes)
    (ha : e2.assoc = e1.assoc) (ht : e2.terms = e1.terms) :
    SpecNotationsRel e2 termMap tokMap tokens prefixes infixes precAssoc where
  lparen := h.lparen
  rparen := h.rparen
  isConst := fun s => by simpa [Env.isConst, hc] using h.isConst s
  tokMapDom := h.tokMapDom
  tokMapInj := h.tokMapInj
  tokSymMap := h.tokSymMap
  infixyInConsts := fun s hm => by rw [hc]; exact h.infixyInConsts s (hiy ▸ hm)
  notaInConsts := fun s hm => by rw [hc]; exact h.notaInConsts s (by simpa [Env.notation?, hn] using hm)
  infInConsts := fun s hm => by rw [hc]; exact h.infInConsts s (by simpa [Env.infix?, hi] using hm)
  prefInRange := h.prefInRange
  infInRange := h.infInRange
  tokPrecSome := fun s t tk p hl hg => by simpa [hc] using h.tokPrecSome s t tk p hl hg
  tokPrecNone := fun s t tk hl hg => by simpa [hc] using h.tokPrecNone s t tk hl hg
  tokPrefIff := fun s t tk hl hg => by simpa [Env.notation?, hn] using h.tokPrefIff s t tk hl hg
  tokInfIff := fun s t tk hl hg => by simpa [Env.infix?, hi] using h.tokInfIff s t tk hl hg
  tokInyIff := fun s t tk hl hg => by simpa [hiy] using h.tokInyIff s t tk hl hg
  precAssocSome := fun p r hp => by simpa [ha] using h.precAssocSome p r hp
  precAssocNone := fun p hp => by simpa [ha] using h.precAssocNone p hp
  tokPref := fun s t tk pid tp pr hl hg hpf hpr hpget => by
    simpa [Env.notation?, Env.term?, hn, ht] using h.tokPref s t tk pid tp pr hl hg hpf hpr hpget
  tokInf := fun s t tk iid tp hl hg hif hpr => by
    simpa [Env.infix?, hi] using h.tokInf s t tk iid tp hl hg hif hpr

/-- **Soundness of `stmtDelimiter`** (`MM0Spec.module` lines 1759–1795) against Stage 1
`statement_delimiter_both` / `statement_delimiter_lr` and Stage 2 `StepStmt.delimiter`. -/
theorem stmtDelimiter_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState}
    (href : SpecStateRefines senv st)
    (hbok : st.bytesOk = true)
    (hrun : stmtDelimiter st = some st') :
    ∃ senv' stmt stmtToks stmtTree,
      st'.rest.length < st.rest.length ∧
      st'.bytesOk = true ∧
      Derives mm0Stage1Grammar "statement" ("delimiter" :: stmtToks) stmtTree ∧
      decodeStmt stmtTree = some stmt ∧
      StepStmt senv stmt senv' none ∧
      SpecStateRefines senv' st' ∧
      (∀ toks, LexesTo st'.rest toks → LexesTo st.rest (stmtToks ++ toks)) := by
  have hbv : BytesValid st.rest := href.bytesValid hbok
  cases hrest : st.rest with
  | nil => simp [stmtDelimiter, hrest] at hrun
  | cons b0 afterOpen1 =>
      by_cases hb0 : b0 = 0x24
      · subst hb0
        unfold stmtDelimiter at hrun
        rw [hrest] at hrun
        dsimp only at hrun
        obtain ⟨ws1, hws1App, hws1Bl, hws1Head⟩ := wsMath_prefix_blanks afterOpen1
        cases hl1 : stmtDelimiterLoop 1 (wsMath afterOpen1) st.delims with
        | none => simp [hl1] at hrun
        | some p1 =>
            rcases p1 with ⟨dt1, afterClose1⟩
            simp only [hl1] at hrun
            obtain ⟨inner1, chars1, hwm1Eq, hnoDol1, hchars1, hlex1, hdt1Eq⟩ :=
              stmtDelimiterLoop_spec 1 (wsMath afterOpen1) st.delims dt1 afterClose1 hws1Head hl1
            have hblNoDol : ∀ x, isBlankByte x = true → x ≠ 0x24 := by
              intro x hx; revert x hx; decide
            let full1 := ws1 ++ inner1
            have hafterOpen1Eq : afterOpen1 = full1 ++ 0x24 :: afterClose1 := by
              simp only [full1, List.append_assoc]; rw [← hwm1Eq, hws1App]
            have hnoDolFull1 : ∀ x ∈ full1, x ≠ 0x24 := by
              intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact hblNoDol x (hws1Bl x h1)
              · exact hnoDol1 x h2
            rw [hrest, hafterOpen1Eq] at hbv
            obtain ⟨hbvClose1, hmTok1⟩ := bytesValid_mathTok hbv hnoDolFull1
            have ⟨hlenW1, hbvW1, hlexW1⟩ := wsOuter_spec afterClose1
            have hmt1 : mathTokens [] [] (inside (bytesToRawString (0x24 :: full1 ++ [0x24]))) =
                chars1.map (fun c => ofBytes [c.toNat]) := by
              rw [inside_math_bytes]; unfold mathTokens
              rw [bytesOf_bytesToRawString, show full1 = ws1 ++ inner1 from rfl,
                lexGo_empty_blanks ws1 inner1 hws1Bl, hlex1, List.map_map]
              rfl
            have hdt1Rel : DelimsRel (senv.mathEnv.left ++ chars1.map UInt8.toNat) senv.mathEnv.right dt1 :=
              hdt1Eq ▸ delimsRel_foldl_left chars1 hchars1 href.delims
            cases hwo1 : wsOuter afterClose1 with
            | nil => simp [hwo1] at hrun
            | cons sep afterSep =>
                by_cases hsemi : sep = 0x3B
                · subst hsemi
                  rw [hwo1] at hrun
                  cases hl2 : stmtDelimiterLoop 2 (wsMath afterOpen1) dt1 with
                  | none => simp [hl2] at hrun
                  | some p2 =>
                      rcases p2 with ⟨dt2, afterClose2⟩
                      simp only [hl2, Option.some.injEq] at hrun
                      subst st'
                      obtain ⟨inner1', chars1', hwm1'Eq, hnoDol1', hchars1', hlex1', hdt2Eq⟩ :=
                        stmtDelimiterLoop_spec 2 (wsMath afterOpen1) dt1 dt2 afterClose2 hws1Head hl2
                      have hcloseEq : afterClose1 = afterClose2 := stmtDelimiterLoop_det 1 2 _ _ _ hl1 hl2
                      subst hcloseEq
                      have hinnerEq : inner1 = inner1' :=
                        List.append_cancel_right (hwm1Eq.symm.trans hwm1'Eq)
                      subst hinnerEq
                      have hcharsEq : chars1 = chars1' := by
                        have hmapEq := hlex1.symm.trans hlex1'
                        clear hchars1 hchars1' hlex1 hlex1' hdt2Eq hdt1Eq hdt1Rel hmt1
                        induction chars1 generalizing chars1' with
                        | nil => cases chars1' <;> simp_all
                        | cons a al iha =>
                            cases chars1' with
                            | nil => simp at hmapEq
                            | cons b bl =>
                                simp only [List.map_cons, List.cons.injEq] at hmapEq
                                exact congrArg₂ List.cons (uint8_eq_of_toNat hmapEq.1.1) (iha bl hmapEq.2)
                      subst hcharsEq
                      have hdt2Rel : DelimsRel (senv.mathEnv.left ++ chars1.map UInt8.toNat)
                          (senv.mathEnv.right ++ chars1.map UInt8.toNat) dt2 :=
                        hdt2Eq ▸ delimsRel_foldl_right chars1 hchars1 hdt1Rel
                      have haddOk := addDelimiters_map_chars senv.mathEnv chars1 chars1
                      set env' : Env := { senv.mathEnv with
                        left := senv.mathEnv.left ++ chars1.map UInt8.toNat
                        right := senv.mathEnv.right ++ chars1.map UInt8.toNat }
                      let m1 := bytesToRawString (0x24 :: full1 ++ [0x24])
                      have ⟨hlenW2, hbvW2, hlexW2⟩ := wsOuter_spec afterSep
                      have hbvSep : BytesValid (wsOuter afterSep) := by
                        have hbv1' : BytesValid (0x3B :: afterSep) := hwo1 ▸ hbvW1 hbvClose1
                        exact hbvW2 (bytesValid_cons_ascii (by decide : (0x3B : UInt8) < 0x80) hbv1')
                      refine ⟨{ senv with mathEnv := env' }, .delimiter m1 m1, [m1, ";"],
                        .node "statement_delimiter_both" [.leaf "math_tok" m1], ?_, hbok, ?_, ?_, ?_, ?_, ?_⟩
                      · rw [hafterOpen1Eq]
                        have hwLen : (0x3B :: afterSep).length ≤ afterClose1.length := hwo1 ▸ hlenW1
                        simp at hwLen hlenW2 ⊢; omega
                      · exact Derives.node
                          ⟨"statement_delimiter_both", "statement", [.lit "delimiter", .tok "math_tok", .lit ";"]⟩
                          (by rw [stage1_prod_eq]; rfl) ["delimiter", m1, ";"] [.leaf "math_tok" m1]
                          (.lit "delimiter" (.tok "math_tok" m1
                            (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                            (by simpa [mm0Stage1Grammar, inSortUtf8, m1] using hmTok1)
                            (.lit ";" .nil)))
                      · simp [decodeStmt, decodeLeaf]
                      · exact StepStmt.delimiter (by rw [hmt1]; exact haddOk)
                      · exact
                          { bytesValid := fun _ => hbvSep
                            sortMapEq := href.sortMapEq
                            termMapEq := href.termMapEq
                            thmNamesEq := href.thmNamesEq
                            nsortsEq := href.nsortsEq
                            ntermsEq := href.ntermsEq
                            nthmsEq := href.nthmsEq
                            envWF := envWF_addDelimiters href.envWF haddOk
                            sorts := href.sorts
                            terms := href.terms
                            coe := coeStateRel_of_env_eq href.coe rfl rfl
                            delims := hdt2Rel
                            notas := notationsRel_of_env_eq href.notas rfl rfl rfl rfl rfl rfl }
                      · intro toks ht
                        rw [hafterOpen1Eq]
                        have hlexSemi : LexesTo (0x3B :: afterSep) (";" :: toks) :=
                          .delim (by decide : isSingleDelimByte 0x3B = true) (hlexW2 toks ht)
                        exact .math hnoDolFull1 (hlexW1 (";" :: toks) (hwo1 ▸ hlexSemi))
                · by_cases hdol2 : sep = 0x24
                  · subst hdol2
                    rw [hwo1] at hrun
                    obtain ⟨ws2, hws2App, hws2Bl, hws2Head⟩ := wsMath_prefix_blanks afterSep
                    cases hl2 : stmtDelimiterLoop 2 (wsMath afterSep) dt1 with
                    | none => simp [hl2] at hrun
                    | some p2 =>
                        rcases p2 with ⟨dt2, afterClose2⟩
                        simp only [hl2] at hrun
                        cases hch : chOuter 0x3B (wsOuter afterClose2) with
                        | none => simp [hch] at hrun
                        | some rest' =>
                            simp only [hch, Option.some.injEq] at hrun
                            subst st'
                            obtain ⟨inner2, chars2, hwm2Eq, hnoDol2, hchars2, hlex2, hdt2Eq⟩ :=
                              stmtDelimiterLoop_spec 2 (wsMath afterSep) dt1 dt2 afterClose2 hws2Head hl2
                            let full2 := ws2 ++ inner2
                            have hafterSepEq : afterSep = full2 ++ 0x24 :: afterClose2 := by
                              simp only [full2, List.append_assoc]; rw [← hwm2Eq, hws2App]
                            have hnoDolFull2 : ∀ x ∈ full2, x ≠ 0x24 := by
                              intro x hx
                              rcases List.mem_append.mp hx with h1 | h2
                              · exact hblNoDol x (hws2Bl x h1)
                              · exact hnoDol2 x h2
                            have hbv2Pre : BytesValid (0x24 :: full2 ++ 0x24 :: afterClose2) := by
                              have := hwo1 ▸ hbvW1 hbvClose1
                              simpa [hafterSepEq] using this
                            obtain ⟨hbvClose2, hmTok2⟩ := bytesValid_mathTok hbv2Pre hnoDolFull2
                            have ⟨hlenW2, hbvW2, hlexW2⟩ := wsOuter_spec afterClose2
                            have ⟨hlenCh, hbvCh, hlexCh⟩ :=
                              chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hch
                            have hmt2 : mathTokens [] [] (inside (bytesToRawString (0x24 :: full2 ++ [0x24]))) =
                                chars2.map (fun c => ofBytes [c.toNat]) := by
                              rw [inside_math_bytes]; unfold mathTokens
                              rw [bytesOf_bytesToRawString, show full2 = ws2 ++ inner2 from rfl,
                                lexGo_empty_blanks ws2 inner2 hws2Bl, hlex2, List.map_map]
                              rfl
                            have hdt2Rel : DelimsRel (senv.mathEnv.left ++ chars1.map UInt8.toNat)
                                (senv.mathEnv.right ++ chars2.map UInt8.toNat) dt2 :=
                              hdt2Eq ▸ delimsRel_foldl_right chars2 hchars2 hdt1Rel
                            have haddOk := addDelimiters_map_chars senv.mathEnv chars1 chars2
                            set env' : Env := { senv.mathEnv with
                              left := senv.mathEnv.left ++ chars1.map UInt8.toNat
                              right := senv.mathEnv.right ++ chars2.map UInt8.toNat }
                            let m1 := bytesToRawString (0x24 :: full1 ++ [0x24])
                            let m2 := bytesToRawString (0x24 :: full2 ++ [0x24])
                            refine ⟨{ senv with mathEnv := env' }, .delimiter m1 m2, [m1, m2, ";"],
                              .node "statement_delimiter_lr" [.leaf "math_tok" m1, .leaf "math_tok" m2],
                              ?_, hbok, ?_, ?_, ?_, ?_, ?_⟩
                            · rw [hafterOpen1Eq]
                              have hwLen1 : (0x24 :: afterSep).length ≤ afterClose1.length := hwo1 ▸ hlenW1
                              rw [hafterSepEq] at hwLen1
                              simp at hwLen1 hlenW2 hlenCh ⊢; omega
                            · exact Derives.node
                                ⟨"statement_delimiter_lr", "statement",
                                  [.lit "delimiter", .tok "math_tok", .tok "math_tok", .lit ";"]⟩
                                (by rw [stage1_prod_eq]; rfl) ["delimiter", m1, m2, ";"]
                                [.leaf "math_tok" m1, .leaf "math_tok" m2]
                                (.lit "delimiter" (.tok "math_tok" m1
                                  (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                  (by simpa [mm0Stage1Grammar, inSortUtf8, m1] using hmTok1)
                                  (.tok "math_tok" m2
                                    (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                    (by simpa [mm0Stage1Grammar, inSortUtf8, m2] using hmTok2)
                                    (.lit ";" .nil))))
                            · simp [decodeStmt, decodeLeaf]
                            · exact StepStmt.delimiter (by rw [hmt1, hmt2]; exact haddOk)
                            · exact
                                { bytesValid := fun _ => hbvCh (hbvW2 hbvClose2)
                                  sortMapEq := href.sortMapEq
                                  termMapEq := href.termMapEq
                                  thmNamesEq := href.thmNamesEq
                                  nsortsEq := href.nsortsEq
                                  ntermsEq := href.ntermsEq
                                  nthmsEq := href.nthmsEq
                                  envWF := envWF_addDelimiters href.envWF haddOk
                                  sorts := href.sorts
                                  terms := href.terms
                                  coe := coeStateRel_of_env_eq href.coe rfl rfl
                                  delims := hdt2Rel
                                  notas := notationsRel_of_env_eq href.notas rfl rfl rfl rfl rfl rfl }
                            · intro toks ht
                              rw [hafterOpen1Eq]
                              have hlex2' : LexesTo (0x24 :: afterSep) (m2 :: ";" :: toks) := by
                                rw [hafterSepEq]
                                exact .math hnoDolFull2 (hlexW2 (";" :: toks) (hlexCh toks ht))
                              exact .math hnoDolFull1 (hlexW1 (m2 :: ";" :: toks) (hwo1 ▸ hlex2'))
                  · exfalso
                    rw [hwo1] at hrun
                    split at hrun
                    · next heq => exact hsemi (List.cons.inj heq).1
                    · next heq => exact hdol2 (List.cons.inj heq).1
                    · cases hrun
      · exfalso
        unfold stmtDelimiter at hrun; rw [hrest] at hrun
        split at hrun
        · next heq => exact hb0 (List.cons.inj heq).1
        · cases hrun

/-! ### `stmt.simple-nota` (`prefix` / `infixl` / `infixr`, `MM0Spec.module` lines 1797–1873) -/

/-- Exact transcription of `prefix.make-lits` (`MM0Spec.module` lines 1797–1801). -/
def prefixMakeLits (nargs p : Nat) : List SpecNLit :=
  (List.range nargs).map fun i => SpecNLit.var i (if i + 1 == nargs then p else precMax)

/-- Simple notation kind (`prefix`, `infixl`, `infixr`). -/
inductive SimpleNotaKind where
  | prefix_ | infixl_ | infixr_
  deriving DecidableEq, Repr

def SimpleNotaKind.toToken : SimpleNotaKind → String
  | .prefix_ => "prefix"
  | .infixl_ => "infixl"
  | .infixr_ => "infixr"

/-- Exact transcription of `stmt.simple-nota` (`MM0Spec.module` lines 1803–1873). -/
def stmtSimpleNota (k : SimpleNotaKind) (st : SpecByteState) : Option SpecByteState := do
  let (fname, r1) ← lexNamedIdent st.rest
  let tid ← st.termMap.lookup fname
  let r2 ← chOuter 0x3A r1
  let (tok, st1) ← lexNewTok { st with rest := r2 }
  let (kw, r3) := lexKw st1.rest
  if kw != .prec then none
  let (p, r4) ← lexPrec r3
  let st2 ← tokSetPrec tok p { st1 with rest := r4 }
  let decl ← st2.termSig tid
  let nargs := decl.arguments.length
  let tk ← st2.tokens[tok]?
  let st3 ← match k with
    | .prefix_ =>
        if tk.pref.isSome || tk.inf.isSome || tk.iny then none
        else
          let pid := st2.prefixes.length
          let stP : SpecByteState := { st2 with
            tokens := st2.tokens.set tok { tk with pref := some pid }
            prefixes := st2.prefixes ++ [⟨tid, nargs, prefixMakeLits nargs p⟩] }
          if nargs > 0 then insertPrecAssoc p true stP else some stP
    | .infixl_ | .infixr_ =>
        let rassoc := k == .infixr_
        if nargs != 2 || !(p ≤ precLim) || tk.pref.isSome || tk.inf.isSome then none
        else
          let iid := st2.infixes.length
          let stI : SpecByteState := { st2 with
            tokens := st2.tokens.set tok { tk with inf := some iid }
            infixes := st2.infixes ++ [⟨tid, rassoc⟩] }
          insertPrecAssoc p rassoc stI
  let r5 ← chOuter 0x3B st3.rest
  some { st3 with rest := r5 }

private theorem prefixMakeLits_rel (tokMap : List (String × Nat)) (nargs p : Nat)
    (hp : p ≤ precLim ∨ p = precMax) :
    SpecLitsRel tokMap (prefixMakeLits nargs p)
      ((List.range nargs).map fun i => Lit.var i (if i + 1 == nargs then natToPrec p else .max)) := by
  have hvp : ValidSpecPrec p := hp.elim (fun h => Or.inl (Nat.le_succ_of_le h)) Or.inr
  have hvm : ValidSpecPrec precMax := Or.inr rfl
  have hgo : ∀ (xs : List Nat),
      SpecLitsRel tokMap
        (xs.map fun i => SpecNLit.var i (if i + 1 == nargs then p else precMax))
        (xs.map fun i => Lit.var i (if i + 1 == nargs then natToPrec p else .max)) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons i tl ih =>
        simp only [List.map_cons]
        by_cases h : (i + 1 == nargs) = true
        · simp only [h, ↓reduceIte]; exact .var hvp rfl ih
        · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact .var hvm rfl ih
  exact hgo (List.range nargs)

theorem notationsRel_installPrefix
    {env : Env} {termMap tokMap : List (String × Nat)}
    {tokens : List SpecTok} {prefixes : List SpecPrefix} {infixes : List SpecInfix}
    {precAssoc : List (Nat × Bool)}
    {f sym : String} {tid tok p nargs : Nat} {tk : SpecTok} {ts : TermSig}
    {slits : List SpecNLit} {lits : List Lit}
    (hrel : SpecNotationsRel env termMap tokMap tokens prefixes infixes precAssoc)
    (hf : termMap.lookup f = some tid)
    (hts : env.term? f = some ts)
    (hnargs : nargs = ts.args.length)
    (htokLook : tokMap.lookup sym = some tok)
    (htkGet : tokens[tok]? = some tk)
    (htkSym : tk.sym = sym)
    (htkPref : tk.pref = none)
    (htkPrec : tk.prec = some p)
    (hp : p ≤ precLim ∨ p = precMax)
    (hlitsRel : SpecLitsRel tokMap slits lits) :
    SpecNotationsRel
      { env with notations := env.notations ++ [⟨sym, natToPrec p, f, lits⟩] }
      termMap tokMap
      (tokens.set tok { tk with pref := some prefixes.length })
      (prefixes ++ [⟨tid, nargs, slits⟩])
      infixes precAssoc := by
  have hlt : tok < tokens.length := (List.getElem?_eq_some_iff.mp htkGet).1
  have hvp : ValidSpecPrec p := hp.elim (fun h => Or.inl (Nat.le_succ_of_le h)) Or.inr
  have hcl : env.consts.lookup sym = some (natToPrec p) :=
    ((hrel.tokPrecSome sym tok tk p htokLook htkGet).mp htkPrec).2
  have hnotNota : env.notation? sym = none := by
    cases h : env.notation? sym with
    | none => rfl
    | some _ =>
        have := (hrel.tokPrefIff sym tok tk htokLook htkGet).mpr (by simp [h])
        simp [htkPref] at this
  have hsetGet : ∀ i, (tokens.set tok { tk with pref := some prefixes.length })[i]? =
      if i == tok then some { tk with pref := some prefixes.length } else tokens[i]? := by
    intro i
    by_cases hi : i = tok
    · subst i; simp [List.getElem?_set_self hlt]
    · simp [List.getElem?_set_ne (Ne.symm hi), beq_false_of_ne hi]
  have hnotaLook : ∀ s, ({ env with notations := env.notations ++ [⟨sym, natToPrec p, f, lits⟩] } : Env).notation? s =
      if s == sym then some ⟨sym, natToPrec p, f, lits⟩ else env.notation? s := by
    intro s
    unfold Env.notation?
    simp only [List.find?_append]
    by_cases hs : s = sym
    · subst s; simp [show env.notations.find? (·.head == sym) = none from hnotNota]
    · cases env.notations.find? (·.head == s) <;> simp [beq_false_of_ne hs, beq_false_of_ne (Ne.symm hs)]
  have hprefGet : ∀ i, (prefixes ++ [⟨tid, nargs, slits⟩])[i]? =
      if i == prefixes.length then some ⟨tid, nargs, slits⟩ else prefixes[i]? := by
    intro i
    by_cases hi : i = prefixes.length
    · subst i; simp
    · by_cases hlt' : i < prefixes.length
      · simp [List.getElem?_append_left hlt', beq_false_of_ne hi]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
        simp [beq_false_of_ne hi]
  exact
    { lparen := hrel.lparen
      rparen := hrel.rparen
      isConst := hrel.isConst
      tokMapDom := fun s t hl => by
        rw [hsetGet t]
        by_cases ht : t = tok
        · subst t; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact ⟨{ tk with pref := some prefixes.length }, by simp, htkSym⟩
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
          exact hrel.tokMapDom s t hl
      tokMapInj := hrel.tokMapInj
      tokSymMap := fun t tk' hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; exact htkSym ▸ htokLook
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokSymMap t tk' hg
      infixyInConsts := hrel.infixyInConsts
      notaInConsts := fun s hm => by
        rw [hnotaLook] at hm
        by_cases hs : s = sym
        · subst s; simp [hcl]
        · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hm
          exact hrel.notaInConsts s hm
      infInConsts := hrel.infInConsts
      prefInRange := fun t tk' pid hg hp => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; simp only [Option.some.injEq] at hp; subst pid; simp
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          have := hrel.prefInRange t tk' pid hg hp; simp; omega
      infInRange := fun t tk' iid hg hi => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; exact hrel.infInRange tok tk iid htkGet hi
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.infInRange t tk' iid hg hi
      tokPrecSome := fun s t tk' q hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokPrecSome sym tok tk q htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokPrecSome s t tk' q hl hg
      tokPrecNone := fun s t tk' hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokPrecNone sym tok tk htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokPrecNone s t tk' hl hg
      tokPrefIff := fun s t tk' hl hg => by
        rw [hsetGet t] at hg; rw [hnotaLook]
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s; simp
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          have hsne : s ≠ sym := fun h => by subst s; rw [htokLook] at hl; exact ht (Option.some.inj hl).symm
          simp only [beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte]
          exact hrel.tokPrefIff s t tk' hl hg
      tokInfIff := fun s t tk' hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokInfIff sym tok tk htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokInfIff s t tk' hl hg
      tokInyIff := fun s t tk' hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokInyIff sym tok tk htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokInyIff s t tk' hl hg
      precAssocSome := hrel.precAssocSome
      precAssocNone := hrel.precAssocNone
      tokPref := fun s t tk' pid tp pr hl hg hpf hpr' hpget => by
        rw [hsetGet t] at hg; rw [hnotaLook]; rw [hprefGet] at hpget
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          simp only [Option.some.injEq] at hpf; subst pid
          rw [htkPrec] at hpr'; cases Option.some.inj hpr'
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpget; subst pr
          exact ⟨⟨sym, natToPrec p, f, lits⟩, by simp, hvp, rfl, hf, ⟨ts, hts, hnargs⟩, hlitsRel⟩
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          have hsne : s ≠ sym := fun h => by subst s; rw [htokLook] at hl; exact ht (Option.some.inj hl).symm
          simp only [beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte]
          have hpidLt := hrel.prefInRange t tk' pid hg hpf
          simp only [beq_false_of_ne (Nat.ne_of_lt hpidLt), Bool.false_eq_true, ↓reduceIte] at hpget
          exact hrel.tokPref s t tk' pid tp pr hl hg hpf hpr' hpget
      tokInf := fun s t tk' iid tp hl hg hif hpr' => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokInf sym tok tk iid tp htokLook htkGet hif hpr'
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokInf s t tk' iid tp hl hg hif hpr' }

theorem notationsRel_installInfix
    {env : Env} {termMap tokMap : List (String × Nat)}
    {tokens : List SpecTok} {prefixes : List SpecPrefix} {infixes : List SpecInfix}
    {precAssoc : List (Nat × Bool)}
    {f sym : String} {tid tok p : Nat} {rassoc : Bool} {tk : SpecTok}
    (hrel : SpecNotationsRel env termMap tokMap tokens prefixes infixes precAssoc)
    (hf : termMap.lookup f = some tid)
    (htokLook : tokMap.lookup sym = some tok)
    (htkGet : tokens[tok]? = some tk)
    (htkSym : tk.sym = sym)
    (htkInf : tk.inf = none)
    (htkPrec : tk.prec = some p)
    (hpLim : p ≤ precLim) :
    SpecNotationsRel
      { env with infixes := env.infixes ++ [⟨sym, p, f, rassoc⟩] }
      termMap tokMap
      (tokens.set tok { tk with inf := some infixes.length })
      prefixes
      (infixes ++ [⟨tid, rassoc⟩])
      precAssoc := by
  have hlt : tok < tokens.length := (List.getElem?_eq_some_iff.mp htkGet).1
  have hcl : env.consts.lookup sym = some (natToPrec p) :=
    ((hrel.tokPrecSome sym tok tk p htokLook htkGet).mp htkPrec).2
  have hnotInf : env.infix? sym = none := by
    cases h : env.infix? sym with
    | none => rfl
    | some _ =>
        have := (hrel.tokInfIff sym tok tk htokLook htkGet).mpr (by simp [h])
        simp [htkInf] at this
  have hsetGet : ∀ i, (tokens.set tok { tk with inf := some infixes.length })[i]? =
      if i == tok then some { tk with inf := some infixes.length } else tokens[i]? := by
    intro i
    by_cases hi : i = tok
    · subst i; simp [List.getElem?_set_self hlt]
    · simp [List.getElem?_set_ne (Ne.symm hi), beq_false_of_ne hi]
  have hinfLook : ∀ s, ({ env with infixes := env.infixes ++ [⟨sym, p, f, rassoc⟩] } : Env).infix? s =
      if s == sym then some ⟨sym, p, f, rassoc⟩ else env.infix? s := by
    intro s
    unfold Env.infix?
    simp only [List.find?_append]
    by_cases hs : s = sym
    · subst s; simp [show env.infixes.find? (·.tok == sym) = none from hnotInf]
    · cases env.infixes.find? (·.tok == s) <;> simp [beq_false_of_ne hs, beq_false_of_ne (Ne.symm hs)]
  have hinfGet : ∀ i, (infixes ++ [⟨tid, rassoc⟩])[i]? =
      if i == infixes.length then some ⟨tid, rassoc⟩ else infixes[i]? := by
    intro i
    by_cases hi : i = infixes.length
    · subst i; simp
    · by_cases hlt' : i < infixes.length
      · simp [List.getElem?_append_left hlt', beq_false_of_ne hi]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
        simp [beq_false_of_ne hi]
  exact
    { lparen := hrel.lparen
      rparen := hrel.rparen
      isConst := hrel.isConst
      tokMapDom := fun s t hl => by
        rw [hsetGet t]
        by_cases ht : t = tok
        · subst t; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact ⟨{ tk with inf := some infixes.length }, by simp, htkSym⟩
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
          exact hrel.tokMapDom s t hl
      tokMapInj := hrel.tokMapInj
      tokSymMap := fun t tk' hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; exact htkSym ▸ htokLook
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokSymMap t tk' hg
      infixyInConsts := hrel.infixyInConsts
      notaInConsts := hrel.notaInConsts
      infInConsts := fun s hm => by
        rw [hinfLook] at hm
        by_cases hs : s = sym
        · subst s; simp [hcl]
        · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hm
          exact hrel.infInConsts s hm
      prefInRange := fun t tk' pid hg hp => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; exact hrel.prefInRange tok tk pid htkGet hp
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.prefInRange t tk' pid hg hp
      infInRange := fun t tk' iid hg hi => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; simp only [Option.some.injEq] at hi; subst iid; simp
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          have := hrel.infInRange t tk' iid hg hi; simp; omega
      tokPrecSome := fun s t tk' q hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokPrecSome sym tok tk q htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokPrecSome s t tk' q hl hg
      tokPrecNone := fun s t tk' hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokPrecNone sym tok tk htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokPrecNone s t tk' hl hg
      tokPrefIff := fun s t tk' hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokPrefIff sym tok tk htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokPrefIff s t tk' hl hg
      tokInfIff := fun s t tk' hl hg => by
        rw [hsetGet t] at hg; rw [hinfLook]
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s; simp
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          have hsne : s ≠ sym := fun h => by subst s; rw [htokLook] at hl; exact ht (Option.some.inj hl).symm
          simp only [beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte]
          exact hrel.tokInfIff s t tk' hl hg
      tokInyIff := fun s t tk' hl hg => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokInyIff sym tok tk htokLook htkGet
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokInyIff s t tk' hl hg
      precAssocSome := hrel.precAssocSome
      precAssocNone := hrel.precAssocNone
      tokPref := fun s t tk' pid tp pr hl hg hpf hpr' hpget => by
        rw [hsetGet t] at hg
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          exact hrel.tokPref sym tok tk pid tp pr htokLook htkGet hpf hpr' hpget
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          exact hrel.tokPref s t tk' pid tp pr hl hg hpf hpr' hpget
      tokInf := fun s t tk' iid tp hl hg hif hpr' => by
        rw [hsetGet t] at hg; rw [hinfLook]
        by_cases ht : t = tok
        · subst t; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
          subst tk'; have := hrel.tokMapInj s sym tok hl htokLook; subst s
          simp only [Option.some.injEq] at hif; subst iid
          rw [htkPrec] at hpr'; cases Option.some.inj hpr'
          exact ⟨⟨tid, rassoc⟩, ⟨sym, p, f, rassoc⟩, by rw [hinfGet]; simp, by simp, hpLim, rfl, rfl, hf⟩
        · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte] at hg
          have hsne : s ≠ sym := fun h => by subst s; rw [htokLook] at hl; exact ht (Option.some.inj hl).symm
          simp only [beq_false_of_ne hsne, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨inf, op, hget, hfind, hle, hpeq, hr, htf⟩ := hrel.tokInf s t tk' iid tp hl hg hif hpr'
          have hiidLt := hrel.infInRange t tk' iid hg hif
          exact ⟨inf, op, by rw [hinfGet]; simp [beq_false_of_ne (Nat.ne_of_lt hiidLt), hget],
            hfind, hle, hpeq, hr, htf⟩ }

theorem setPrec_fields {env env' : Env} {tok : String} {p : Prec}
    (h : env.setPrec tok p = .ok env') :
    env'.left = env.left ∧ env'.right = env.right ∧
    env'.infixy = env.infixy ∧ env'.notations = env.notations ∧
    env'.infixes = env.infixes ∧ env'.assoc = env.assoc ∧
    env'.terms = env.terms ∧ env'.coercions = env.coercions ∧ env'.sorts = env.sorts := by
  unfold Env.setPrec at h
  split at h
  · cases h
  · cases hl : env.consts.lookup tok with
    | some q =>
        simp only [hl] at h
        split at h
        · cases Except.ok.inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases h
    | none =>
        simp only [hl, Except.ok.injEq] at h; subst env'
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setAssoc_fields {env env' : Env} {p : Prec} {r : Bool}
    (h : env.setAssoc p r = .ok env') :
    env'.left = env.left ∧ env'.right = env.right ∧
    env'.consts = env.consts ∧ env'.infixy = env.infixy ∧
    env'.notations = env.notations ∧ env'.infixes = env.infixes ∧
    env'.terms = env.terms ∧ env'.coercions = env.coercions ∧ env'.sorts = env.sorts := by
  unfold Env.setAssoc at h
  cases hl : env.assoc.lookup p with
  | some q =>
      simp only [hl] at h
      split at h
      · cases Except.ok.inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
  | none =>
      simp only [hl, Except.ok.injEq] at h; subst env'
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Soundness of `stmtSimpleNota`** (`prefix`, `infixl`, `infixr`; `MM0Spec.module` lines 1803–1873). -/
theorem stmtSimpleNota_sound
    {k : SimpleNotaKind} {senv : SpecDeclEnv} {st st' : SpecByteState}
    (href : SpecStateRefines senv st)
    (hbok : st.bytesOk = true)
    (hrun : stmtSimpleNota k st = some st') :
    ∃ senv' stmt stmtToks stmtTree,
      st'.rest.length < st.rest.length ∧
      st'.bytesOk = true ∧
      Derives mm0Stage1Grammar "statement" (k.toToken :: stmtToks) stmtTree ∧
      decodeStmt stmtTree = some stmt ∧
      StepStmt senv stmt senv' none ∧
      SpecStateRefines senv' st' ∧
      (∀ toks, LexesTo st'.rest toks → LexesTo st.rest (stmtToks ++ toks)) := by
  have hbv0 : BytesValid st.rest := href.bytesValid hbok
  unfold stmtSimpleNota at hrun
  cases hid : lexNamedIdent st.rest with
  | none => simp [hid] at hrun
  | some p1 =>
      rcases p1 with ⟨fname, r1⟩
      simp only [hid, bind, Option.bind] at hrun
      cases htf : st.termMap.lookup fname with
      | none => simp [htf] at hrun
      | some tid =>
          simp only [htf] at hrun
          cases hcol : chOuter 0x3A r1 with
          | none => simp [hcol] at hrun
          | some r2 =>
              simp only [hcol] at hrun
              cases hnt : lexNewTok { st with rest := r2 } with
              | none => simp [hnt] at hrun
              | some p2 =>
                  rcases p2 with ⟨tok, st1⟩
                  simp only [hnt] at hrun
                  rcases hkw : lexKw st1.rest with ⟨kw, r3⟩
                  rw [hkw] at hrun
                  dsimp only at hrun
                  by_cases hprecKw : kw = .prec
                  · subst hprecKw
                    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hrun
                    cases hlp : lexPrec r3 with
                    | none => simp [hlp] at hrun
                    | some p3 =>
                        rcases p3 with ⟨p, r4⟩
                        simp only [hlp] at hrun
                        cases hsp : tokSetPrec tok p { st1 with rest := r4 } with
                        | none => simp [hsp] at hrun
                        | some st2 =>
                            simp only [hsp] at hrun
                            cases hsig : st2.termSig tid with
                            | none => simp [hsig] at hrun
                            | some decl =>
                                simp only [hsig] at hrun
                                cases htk2 : st2.tokens[tok]? with
                                | none => simp [htk2] at hrun
                                | some tk =>
                                    simp only [htk2] at hrun
                                    obtain ⟨hlen1, hbv1, hfnameId, hlex1⟩ := lexNamedIdent_spec hid
                                    obtain ⟨hlen2, hbv2, hlex2⟩ :=
                                      chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol
                                    obtain ⟨inner, tokBytes, afterNt, hr2Eq, hnoDol, _, hst1Rest, hlenNt,
                                      hbvNt, hmtNt, hintEq, hne0, hne1, hlexNt⟩ := lexNewTok_spec hnt
                                    obtain ⟨_, hkwSpec⟩ := lexKw_spec hkw
                                    obtain ⟨hlen3, hbv3, hlex3⟩ := hkwSpec (by intro h; cases h)
                                    obtain ⟨hlen4, hbv4, hpRng, pTok, pTree, rp, hpDer, hpDec, hpEq, hlex4⟩ :=
                                      lexPrec_spec hlp
                                    have hbvR1 : BytesValid r1 := hbv1 hbv0
                                    have hbvR2 : BytesValid r2 := hbv2 hbvR1
                                    have ⟨hbvSt1, hmTok⟩ := hbvNt hbvR2
                                    have hbvR3 : BytesValid r3 := hbv3 hbvSt1
                                    have hbvR4 : BytesValid r4 := hbv4 hbvR3
                                    let sym := bytesToRawString tokBytes
                                    have hintR4 : internTok sym { st with rest := r4 } = (tok, { st1 with rest := r4 }) := by
                                      unfold internTok at hintEq ⊢
                                      dsimp only at hintEq ⊢
                                      cases hl' : st.tokMap.lookup sym with
                                      | some t' =>
                                          rw [show st.tokMap.lookup (bytesToRawString tokBytes) = some t' from hl'] at hintEq
                                          simp only [Prod.mk.injEq] at hintEq ⊢
                                          rcases hintEq with ⟨rfl, rfl⟩
                                          exact ⟨rfl, rfl⟩
                                      | none =>
                                          rw [show st.tokMap.lookup (bytesToRawString tokBytes) = none from hl'] at hintEq
                                          simp only [Prod.mk.injEq] at hintEq ⊢
                                          rcases hintEq with ⟨rfl, rfl⟩
                                          exact ⟨rfl, rfl⟩
                                    obtain ⟨env1, hsetPrecOk, hst2Rest, hst2Bok, hst2Sort, hst2Term, hst2Thm,
                                      hst2Ns, hst2Nt, hst2Nth, hst2Del, hst2Coe, hst2Tsig, hst2Thy,
                                      hst2Pref, hst2Inf, hst2Pa, hst2TokLook,
                                      ⟨tk', htk2', htkSym, htkPrec, htkPrefIff, htkInfIff, htkInyIff⟩,
                                      _, hnotRel1⟩ :=
                                      internAndSetPrec_refines (st := { st with rest := r4 }) href.notas
                                        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hpRng hintR4 hne0 hne1 hsp
                                    rw [htk2] at htk2'; cases Option.some.inj htk2'
                                    have hpf1 := setPrec_fields hsetPrecOk
                                    have htfSenv : senv.termIdx.lookup fname = some tid := href.termMapEq ▸ htf
                                    obtain ⟨ts, decl', htsFind, htsig', hlenArgs, _, _⟩ :=
                                      href.terms.2.2.2.2.1 fname tid htfSenv
                                    rw [hst2Tsig] at hsig; rw [hsig] at htsig'; cases Option.some.inj htsig'
                                    let mStr := bytesToRawString (0x24 :: inner ++ [0x24])
                                    have hinfCommon : ∀ (rassoc : Bool) (tokKw lbl : String),
                                        (if decl.arguments.length != 2 || !(p ≤ precLim) || tk.pref.isSome || tk.inf.isSome then none
                                         else do
                                           let iid := st2.infixes.length
                                           let stI : SpecByteState := { st2 with
                                             tokens := st2.tokens.set tok { tk with inf := some iid }
                                             infixes := st2.infixes ++ [⟨tid, rassoc⟩] }
                                           let st3 ← insertPrecAssoc p rassoc stI
                                           let r5 ← chOuter 0x3B st3.rest
                                           some { st3 with rest := r5 }) = some st' →
                                        (mm0Stage1Grammar.prodOf? lbl = some
                                          ⟨lbl, "statement", [.lit tokKw, .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"]⟩) →
                                        (decodeStmt (.node lbl [.leaf "id_tok" fname, .leaf "math_tok" mStr, pTree]) =
                                          some (.infix_ rassoc fname mStr rp)) →
                                        ∃ senv' stmt stmtToks stmtTree,
                                          st'.rest.length < st.rest.length ∧
                                          st'.bytesOk = true ∧
                                          Derives mm0Stage1Grammar "statement" (tokKw :: stmtToks) stmtTree ∧
                                          decodeStmt stmtTree = some stmt ∧
                                          StepStmt senv stmt senv' none ∧
                                          SpecStateRefines senv' st' ∧
                                          (∀ toks, LexesTo st'.rest toks → LexesTo st.rest (stmtToks ++ toks)) := by
                                      intro rassoc tokKw lbl hrunI hprodI hdecI
                                      by_cases hbad : (decl.arguments.length != 2 || !(p ≤ precLim) || tk.pref.isSome || tk.inf.isSome) = true
                                      · simp [hbad] at hrunI
                                      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hrunI
                                        have hnargs2 : ts.args.length = 2 := by
                                          have h1 : (decl.arguments.length != 2) = false := by
                                            cases h : (decl.arguments.length != 2) <;> simp_all
                                          have h2 : decl.arguments.length = 2 := by
                                            simp only [bne_eq_false_iff_eq] at h1; exact h1
                                          omega
                                        have hpLim : p ≤ precLim := by
                                          by_contra hgt; exact hbad (by simp [hgt])
                                        have htkPrefNone : tk.pref = none := by
                                          cases hp' : tk.pref with
                                          | none => rfl
                                          | some _ => exfalso; exact hbad (by simp [hp'])
                                        have htkInfNone : tk.inf = none := by
                                          cases hi' : tk.inf with
                                          | none => rfl
                                          | some _ => exfalso; exact hbad (by simp [hi'])
                                        have hnotNota0 : senv.mathEnv.notation? sym = none := by
                                          cases h : senv.mathEnv.notation? sym with
                                          | none => rfl
                                          | some _ =>
                                              have h1 : (env1.notation? sym).isSome = true := by
                                                unfold Env.notation? at h ⊢; rw [hpf1.2.2.2.1, h]; rfl
                                              have h2 := htkPrefIff.mpr h1
                                              simp [htkPrefNone] at h2
                                        have hnotInf0 : senv.mathEnv.infix? sym = none := by
                                          cases h : senv.mathEnv.infix? sym with
                                          | none => rfl
                                          | some _ =>
                                              have h1 : (env1.infix? sym).isSome = true := by
                                                unfold Env.infix? at h ⊢; rw [hpf1.2.2.2.2.1, h]; rfl
                                              have h2 := htkInfIff.mpr h1
                                              simp [htkInfNone] at h2
                                        have hnpNum : natToPrec p = .num p := natToPrec_of_le_lim (Nat.le_succ_of_le hpLim)
                                        let stI : SpecByteState := { st2 with
                                          tokens := st2.tokens.set tok { tk with inf := some st2.infixes.length }
                                          infixes := st2.infixes ++ [⟨tid, rassoc⟩] }
                                        cases hst3 : insertPrecAssoc p rassoc stI with
                                        | none =>
                                            rw [show insertPrecAssoc p rassoc
                                              { st2 with
                                                tokens := st2.tokens.set tok { tk with inf := some st2.infixes.length }
                                                infixes := st2.infixes ++ [⟨tid, rassoc⟩] } = none from hst3] at hrunI
                                            cases hrunI
                                        | some st3 =>
                                            rw [show insertPrecAssoc p rassoc
                                              { st2 with
                                                tokens := st2.tokens.set tok { tk with inf := some st2.infixes.length }
                                                infixes := st2.infixes ++ [⟨tid, rassoc⟩] } = some st3 from hst3] at hrunI
                                            dsimp only at hrunI
                                            cases hsemi : chOuter 0x3B st3.rest with
                                            | none => rw [hsemi] at hrunI; cases hrunI
                                            | some r5 =>
                                                rw [hsemi] at hrunI; cases Option.some.inj hrunI
                                                obtain ⟨env2, hsaOk, hst3Eq, hnr2⟩ :=
                                                  insertPrecAssoc_refines (st := stI) hnotRel1 (Or.inl hpLim) hst3
                                                have hpf2 := setAssoc_fields hsaOk
                                                set env' : Env := { env2 with infixes := env2.infixes ++ [⟨sym, p, fname, rassoc⟩] }
                                                have haddInfOk : senv.mathEnv.addInfix rassoc fname sym (natToPrec p) = .ok env' := by
                                                  unfold Env.addInfix
                                                  rw [hnpNum] at hsetPrecOk hsaOk ⊢
                                                  simp only [htsFind, hnargs2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                                                    Env.isHead, hnotNota0, hnotInf0, Option.isSome_none, Bool.or_self,
                                                    hsetPrecOk, hsaOk, bind, Except.bind, pure, Except.pure]; rfl
                                                have hnrFin := notationsRel_installInfix (rassoc := rassoc) hnr2 htf hst2TokLook htk2 htkSym
                                                  htkInfNone htkPrec hpLim
                                                have hst3Rest : st3.rest = r4 := by rw [hst3Eq]; exact hst2Rest
                                                rw [hst3Rest] at hsemi
                                                obtain ⟨hlen5, hbv5, hlex5⟩ :=
                                                  chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                                                have hwf' : EnvWF env' := envWF_addInfix href.envWF haddInfOk
                                                rcases hpf1 with ⟨h1l, h1r, _, _, _, _, h1t, h1c, h1s⟩
                                                rcases hpf2 with ⟨h2l, h2r, _, _, _, _, h2t, h2c, h2s⟩
                                                have hlEq : env2.left = senv.mathEnv.left := h2l.trans h1l
                                                have hrEq : env2.right = senv.mathEnv.right := h2r.trans h1r
                                                have htmEq : env2.terms = senv.mathEnv.terms := h2t.trans h1t
                                                have hcoeEq : env2.coercions = senv.mathEnv.coercions := h2c.trans h1c
                                                have hsrtEq : env2.sorts = senv.mathEnv.sorts := h2s.trans h1s
                                                refine ⟨{ senv with mathEnv := env' }, .infix_ rassoc fname mStr rp,
                                                  [fname, ":", mStr, "prec", pTok, ";"],
                                                  .node lbl [.leaf "id_tok" fname, .leaf "math_tok" mStr, pTree],
                                                  ?_, by rw [hst3Eq, hst2Bok]; exact hbok, ?_, hdecI, ?_, ?_, ?_⟩
                                                · dsimp only at hlenNt ⊢; omega
                                                · exact Derives.node
                                                    ⟨lbl, "statement",
                                                      [.lit tokKw, .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"]⟩
                                                    hprodI (tokKw :: [fname, ":", mStr, "prec", pTok, ";"])
                                                    [.leaf "id_tok" fname, .leaf "math_tok" mStr, pTree]
                                                    (.lit tokKw (.tok "id_tok" fname
                                                      (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                      (by simp [mm0Stage1Grammar, inSortUtf8, hfnameId])
                                                      (.lit ":" (.tok "math_tok" mStr
                                                        (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                        (by simpa [mm0Stage1Grammar, inSortUtf8, mStr] using hmTok)
                                                        (.lit "prec" (.nt "prec" hpDer (.lit ";" .nil)))))))
                                                · exact StepStmt.infix_ hmtNt (by rw [hpEq]; exact haddInfOk)
                                                · refine
                                                    { bytesValid := fun _ => hbv5 hbvR4
                                                      sortMapEq := by rw [hst3Eq]; exact hst2Sort.trans href.sortMapEq
                                                      termMapEq := by rw [hst3Eq]; exact hst2Term.trans href.termMapEq
                                                      thmNamesEq := by rw [hst3Eq]; exact hst2Thm.trans href.thmNamesEq
                                                      nsortsEq := by rw [hst3Eq]; exact hst2Ns.trans href.nsortsEq
                                                      ntermsEq := by rw [hst3Eq]; exact hst2Nt.trans href.ntermsEq
                                                      nthmsEq := by rw [hst3Eq]; exact hst2Nth.trans href.nthmsEq
                                                      envWF := hwf'
                                                      sorts := by rw [hst3Eq]; dsimp only [stI]; rw [hst2Ns]; simpa [SortMapRel, env', hsrtEq] using href.sorts
                                                      terms := by rw [hst3Eq]; dsimp only [stI]; rw [hst2Tsig, hst2Nt]; simpa [TermMapRel, Env.term?, env', htmEq] using href.terms
                                                      coe := ?_
                                                      delims := by rw [hst3Eq, hst2Del]; simpa [env', hlEq, hrEq] using href.delims
                                                      notas := by rw [hst3Eq]; dsimp only [stI]; rw [hst2Term]; dsimp only; exact hnrFin }
                                                  have hco := href.coe
                                                  exact
                                                    { coeInRange := by rw [hst3Eq, hst2Coe, hst2Ns]; exact hco.coeInRange
                                                      provInRange := by rw [hst3Eq, hst2Coe, hst2Ns]; exact hco.provInRange
                                                      coeOne := by rw [hst3Eq, hst2Coe]; simpa [env', hcoeEq] using hco.coeOne
                                                      reachesIff := by rw [hst3Eq, hst2Coe]; simpa [env', hcoeEq] using hco.reachesIff
                                                      compForest := by rw [hst3Eq, hst2Coe, hst2Ns]; exact hco.compForest
                                                      compIff := by rw [hst3Eq, hst2Coe, hst2Ns]; simpa [env', hcoeEq] using hco.compIff
                                                      provSome := by
                                                        intro a s1 ps ha
                                                        rw [hst3Eq, hst2Coe]
                                                        simpa [Env.provableReach, env', hsrtEq, hcoeEq] using hco.provSome a s1 ps ha
                                                      provNone := by
                                                        intro a s1 ha
                                                        rw [hst3Eq, hst2Coe]
                                                        simpa [Env.provableReach, env', hsrtEq, hcoeEq] using hco.provNone a s1 ha }
                                                · intro toks ht
                                                  exact hlex1 _ (hlex2 _ (hlexNt _ (hlex3 _ (hlex4 _ (hlex5 toks ht)))))
                                    cases k with
                                    | prefix_ =>
                                        dsimp only at hrun
                                        by_cases hbad : (tk.pref.isSome || tk.inf.isSome || tk.iny) = true
                                        · simp [hbad] at hrun
                                        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrun
                                          have htkPrefNone : tk.pref = none := by
                                            cases hp' : tk.pref with
                                            | none => rfl
                                            | some _ => exfalso; exact hbad (by simp [hp'])
                                          have htkInfNone : tk.inf = none := by
                                            cases hi' : tk.inf with
                                            | none => rfl
                                            | some _ => exfalso; exact hbad (by simp [hi'])
                                          have htkInyFalse : tk.iny = false := by
                                            cases hy' : tk.iny with
                                            | false => rfl
                                            | true => exfalso; exact hbad (by simp [hy'])
                                          have hnotNota0 : senv.mathEnv.notation? sym = none := by
                                            cases h : senv.mathEnv.notation? sym with
                                            | none => rfl
                                            | some _ =>
                                                have h1 : (env1.notation? sym).isSome = true := by
                                                  unfold Env.notation? at h ⊢; rw [hpf1.2.2.2.1, h]; rfl
                                                have h2 := htkPrefIff.mpr h1
                                                simp [htkPrefNone] at h2
                                          have hnotInf0 : senv.mathEnv.infix? sym = none := by
                                            cases h : senv.mathEnv.infix? sym with
                                            | none => rfl
                                            | some _ =>
                                                have h1 : (env1.infix? sym).isSome = true := by
                                                  unfold Env.infix? at h ⊢; rw [hpf1.2.2.2.2.1, h]; rfl
                                                have h2 := htkInfIff.mpr h1
                                                simp [htkInfNone] at h2
                                          have hnotIny0 : senv.mathEnv.infixy.contains sym = false := by
                                            cases h : senv.mathEnv.infixy.contains sym with
                                            | false => rfl
                                            | true =>
                                                have hmem : sym ∈ env1.infixy := by
                                                  rw [hpf1.2.2.1]; exact List.mem_of_elem_eq_true h
                                                have h2 := htkInyIff.mpr hmem
                                                rw [htkInyFalse] at h2; cases h2
                                          have hnewHeadOk : senv.mathEnv.newHead sym = .ok () := by
                                            unfold Env.newHead Env.isHead; rw [hnotNota0, hnotInf0, hnotIny0]; rfl
                                          let stP : SpecByteState := { st2 with
                                            tokens := st2.tokens.set tok { tk with pref := some st2.prefixes.length }
                                            prefixes := st2.prefixes ++ [⟨tid, decl.arguments.length, prefixMakeLits decl.arguments.length p⟩] }
                                          let lits := (List.range ts.args.length).map fun i =>
                                            Lit.var i (if i + 1 == ts.args.length then natToPrec p else .max)
                                          have hstepP : ∃ st3 r5,
                                              (if decl.arguments.length > 0 then insertPrecAssoc p true stP else some stP) = some st3 ∧
                                              chOuter 0x3B st3.rest = some r5 ∧
                                              st' = { st3 with rest := r5 } := by
                                            by_cases hpos : decl.arguments.length > 0
                                            · simp only [hpos, ↓reduceIte] at hrun ⊢
                                              cases hpa : insertPrecAssoc p true stP with
                                              | none =>
                                                  rw [show insertPrecAssoc p true
                                                    { st2 with
                                                      tokens := st2.tokens.set tok { tk with pref := some st2.prefixes.length }
                                                      prefixes := st2.prefixes ++ [⟨tid, decl.arguments.length, prefixMakeLits decl.arguments.length p⟩] } = none from hpa] at hrun
                                                  cases hrun
                                              | some st3 =>
                                                  rw [show insertPrecAssoc p true
                                                    { st2 with
                                                      tokens := st2.tokens.set tok { tk with pref := some st2.prefixes.length }
                                                      prefixes := st2.prefixes ++ [⟨tid, decl.arguments.length, prefixMakeLits decl.arguments.length p⟩] } = some st3 from hpa] at hrun
                                                  dsimp only at hrun
                                                  cases hsemi : chOuter 0x3B st3.rest with
                                                  | none => rw [hsemi] at hrun; cases hrun
                                                  | some r5 => rw [hsemi] at hrun; cases Option.some.inj hrun; exact ⟨st3, r5, rfl, hsemi, rfl⟩
                                            · simp only [hpos, ↓reduceIte] at hrun ⊢
                                              cases hsemi : chOuter 0x3B st2.rest with
                                              | none => rw [hsemi] at hrun; cases hrun
                                              | some r5 => rw [hsemi] at hrun; cases Option.some.inj hrun; exact ⟨stP, r5, rfl, hsemi, rfl⟩
                                          obtain ⟨st3, r5, hst3, hsemi, rfl⟩ := hstepP
                                          rcases hpf1 with ⟨h1l, h1r, _, _, _, _, h1t, h1c, h1s⟩
                                          have hpaStep : ∃ env2,
                                              (if ts.args.length > 0 then env1.setAssoc (natToPrec p) true else Except.ok env1) = .ok env2 ∧
                                              st3 = { stP with precAssoc := st3.precAssoc } ∧
                                              SpecNotationsRel env2 st.termMap st2.tokMap st2.tokens st2.prefixes st2.infixes st3.precAssoc ∧
                                              env2.left = senv.mathEnv.left ∧ env2.right = senv.mathEnv.right ∧
                                              env2.terms = senv.mathEnv.terms ∧ env2.coercions = senv.mathEnv.coercions ∧
                                              env2.sorts = senv.mathEnv.sorts := by
                                            rw [hlenArgs] at hst3
                                            by_cases hpos : ts.args.length > 0
                                            · simp only [hpos, ↓reduceIte] at hst3 ⊢
                                              obtain ⟨env2, hsa, hst3Eq, hnr2⟩ :=
                                                insertPrecAssoc_refines (st := stP) hnotRel1 hpRng hst3
                                              rcases setAssoc_fields hsa with ⟨h2l, h2r, _, _, _, _, h2t, h2c, h2s⟩
                                              exact ⟨env2, hsa, hst3Eq, hnr2,
                                                h2l.trans h1l, h2r.trans h1r, h2t.trans h1t, h2c.trans h1c, h2s.trans h1s⟩
                                            · simp only [hpos, ↓reduceIte, Option.some.injEq] at hst3 ⊢
                                              subst st3
                                              exact ⟨env1, rfl, rfl, hnotRel1, h1l, h1r, h1t, h1c, h1s⟩
                                          obtain ⟨env2, hsaOk, hst3Eq, hnr2, hlEq, hrEq, htmEq, hcoeEq, hsrtEq⟩ := hpaStep
                                          have htsFind2 : env2.term? fname = some ts := by
                                            simp [Env.term?, htmEq]; exact htsFind
                                          set env' : Env := { env2 with notations := env2.notations ++ [⟨sym, natToPrec p, fname, lits⟩] }
                                          have haddPrefOk : senv.mathEnv.addPrefix fname sym (natToPrec p) = .ok env' := by
                                            unfold Env.addPrefix
                                            simp only [htsFind, hnewHeadOk, hsetPrecOk, bind, Except.bind, pure, Except.pure]
                                            by_cases hpos : ts.args.length > 0
                                            · simp only [hpos, ↓reduceIte] at hsaOk ⊢; rw [hsaOk]
                                            · simp only [hpos, ↓reduceIte, Except.ok.injEq] at hsaOk ⊢; subst env2; rfl
                                          have hnrFin := notationsRel_installPrefix hnr2 htf htsFind2 hlenArgs
                                            hst2TokLook htk2 htkSym htkPrefNone htkPrec hpRng
                                            (show SpecLitsRel st2.tokMap (prefixMakeLits decl.arguments.length p) lits from
                                              hlenArgs ▸ prefixMakeLits_rel st2.tokMap ts.args.length p hpRng)
                                          have hst3Rest : st3.rest = r4 := by rw [hst3Eq]; exact hst2Rest
                                          rw [hst3Rest] at hsemi
                                          obtain ⟨hlen5, hbv5, hlex5⟩ :=
                                            chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                                          have hwf' : EnvWF env' := envWF_addPrefix href.envWF haddPrefOk
                                          refine ⟨{ senv with mathEnv := env' }, .prefix_ fname mStr rp,
                                            [fname, ":", mStr, "prec", pTok, ";"],
                                            .node "statement_prefix" [.leaf "id_tok" fname, .leaf "math_tok" mStr, pTree],
                                            ?_, by rw [hst3Eq, hst2Bok]; exact hbok, ?_, ?_, ?_, ?_, ?_⟩
                                          · dsimp only at hlenNt ⊢; omega
                                          · exact Derives.node
                                              ⟨"statement_prefix", "statement",
                                                [.lit "prefix", .tok "id_tok", .lit ":", .tok "math_tok", .lit "prec", .nt "prec", .lit ";"]⟩
                                              (by rw [stage1_prod_eq]; rfl)
                                              ["prefix", fname, ":", mStr, "prec", pTok, ";"]
                                              [.leaf "id_tok" fname, .leaf "math_tok" mStr, pTree]
                                              (.lit "prefix" (.tok "id_tok" fname
                                                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                (by simp [mm0Stage1Grammar, inSortUtf8, hfnameId])
                                                (.lit ":" (.tok "math_tok" mStr
                                                  (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                  (by simpa [mm0Stage1Grammar, inSortUtf8, mStr] using hmTok)
                                                  (.lit "prec" (.nt "prec" hpDer (.lit ";" .nil)))))))
                                          · simp [decodeStmt, decodeLeaf, hpDec]
                                          · exact StepStmt.prefix_ hmtNt (by rw [hpEq]; exact haddPrefOk)
                                          · refine
                                              { bytesValid := fun _ => hbv5 hbvR4
                                                sortMapEq := by rw [hst3Eq]; exact hst2Sort.trans href.sortMapEq
                                                termMapEq := by rw [hst3Eq]; exact hst2Term.trans href.termMapEq
                                                thmNamesEq := by rw [hst3Eq]; exact hst2Thm.trans href.thmNamesEq
                                                nsortsEq := by rw [hst3Eq]; exact hst2Ns.trans href.nsortsEq
                                                ntermsEq := by rw [hst3Eq]; exact hst2Nt.trans href.ntermsEq
                                                nthmsEq := by rw [hst3Eq]; exact hst2Nth.trans href.nthmsEq
                                                envWF := hwf'
                                                sorts := by rw [hst3Eq]; dsimp only [stP]; rw [hst2Ns]; simpa [SortMapRel, env', hsrtEq] using href.sorts
                                                terms := by rw [hst3Eq]; dsimp only [stP]; rw [hst2Tsig, hst2Nt]; simpa [TermMapRel, Env.term?, env', htmEq] using href.terms
                                                coe := ?_
                                                delims := by rw [hst3Eq, hst2Del]; simpa [env', hlEq, hrEq] using href.delims
                                                notas := by rw [hst3Eq]; dsimp only [stP]; rw [hst2Term]; dsimp only; exact hnrFin }
                                            have hco := href.coe
                                            exact
                                              { coeInRange := by rw [hst3Eq, hst2Coe, hst2Ns]; exact hco.coeInRange
                                                provInRange := by rw [hst3Eq, hst2Coe, hst2Ns]; exact hco.provInRange
                                                coeOne := by rw [hst3Eq, hst2Coe]; simpa [env', hcoeEq] using hco.coeOne
                                                reachesIff := by rw [hst3Eq, hst2Coe]; simpa [env', hcoeEq] using hco.reachesIff
                                                compForest := by rw [hst3Eq, hst2Coe, hst2Ns]; exact hco.compForest
                                                compIff := by rw [hst3Eq, hst2Coe, hst2Ns]; simpa [env', hcoeEq] using hco.compIff
                                                provSome := by
                                                  intro a s1 ps ha
                                                  rw [hst3Eq, hst2Coe]
                                                  simpa [Env.provableReach, env', hsrtEq, hcoeEq] using hco.provSome a s1 ps ha
                                                provNone := by
                                                  intro a s1 ha
                                                  rw [hst3Eq, hst2Coe]
                                                  simpa [Env.provableReach, env', hsrtEq, hcoeEq] using hco.provNone a s1 ha }
                                          · intro toks ht
                                            exact hlex1 _ (hlex2 _ (hlexNt _ (hlex3 _ (hlex4 _ (hlex5 toks ht)))))
                                    | infixl_ =>
                                        exact hinfCommon false "infixl" "statement_infixl" hrun
                                          (by rw [stage1_prod_eq]; rfl) (by simp [decodeStmt, decodeLeaf, hpDec])
                                    | infixr_ =>
                                        exact hinfCommon true "infixr" "statement_infixr" hrun
                                          (by rw [stage1_prod_eq]; rfl) (by simp [decodeStmt, decodeLeaf, hpDec])
                  · have hne : (kw != .prec) = true := bne_iff_ne.mpr hprecKw
                    simp [hne] at hrun

/-! ### `stmt.coercion` (`MM0Spec.module` lines 2008–2048) -/

/-- Exact transcription of `stmt.coercion` (`MM0Spec.module` lines 2008–2048). -/
def stmtCoercion (st : SpecByteState) : Option SpecByteState := do
  let (fname, r1) ← lexNamedIdent st.rest
  let tid ← st.termMap.lookup fname
  let r2 ← chOuter 0x3A r1
  let (s1Name, r3) ← lexNamedIdent r2
  let s1 ← st.sortMap.lookup s1Name
  let r4 ← chOuter 0x3E r3
  let (s2Name, r5) ← lexNamedIdent r4
  let s2 ← st.sortMap.lookup s2Name
  let r6 ← chOuter 0x3B r5
  let coe' ← addCoercion st.nsorts st.termSig st.coe tid s1 s2
  some { st with rest := r6, coe := coe' }

/-- **Soundness of `stmtCoercion`** (`MM0Spec.module` lines 2008–2048) against Stage 1
`statement_coercion` and Stage 2 `StepStmt.coercion`, composing Section 3b's `coeStateRel_addCoercion`. -/
theorem stmtCoercion_sound
    {senv : SpecDeclEnv} {st st' : SpecByteState}
    (href : SpecStateRefines senv st)
    (hbok : st.bytesOk = true)
    (hrun : stmtCoercion st = some st') :
    ∃ senv' stmt stmtToks stmtTree,
      st'.rest.length < st.rest.length ∧
      st'.bytesOk = true ∧
      Derives mm0Stage1Grammar "statement" ("coercion" :: stmtToks) stmtTree ∧
      decodeStmt stmtTree = some stmt ∧
      StepStmt senv stmt senv' none ∧
      SpecStateRefines senv' st' ∧
      (∀ toks, LexesTo st'.rest toks → LexesTo st.rest (stmtToks ++ toks)) := by
  have hbv0 : BytesValid st.rest := href.bytesValid hbok
  unfold stmtCoercion at hrun
  cases hid1 : lexNamedIdent st.rest with
  | none => simp [hid1] at hrun
  | some p1 =>
      rcases p1 with ⟨fname, r1⟩
      simp only [hid1, bind, Option.bind] at hrun
      cases htf : st.termMap.lookup fname with
      | none => simp [htf] at hrun
      | some tid =>
          simp only [htf] at hrun
          cases hcol : chOuter 0x3A r1 with
          | none => simp [hcol] at hrun
          | some r2 =>
              simp only [hcol] at hrun
              cases hid2 : lexNamedIdent r2 with
              | none => simp [hid2] at hrun
              | some p2 =>
                  rcases p2 with ⟨a, r3⟩
                  simp only [hid2] at hrun
                  cases hs1 : st.sortMap.lookup a with
                  | none => simp [hs1] at hrun
                  | some s1 =>
                      simp only [hs1] at hrun
                      cases hgt : chOuter 0x3E r3 with
                      | none => simp [hgt] at hrun
                      | some r4 =>
                          simp only [hgt] at hrun
                          cases hid3 : lexNamedIdent r4 with
                          | none => simp [hid3] at hrun
                          | some p3 =>
                              rcases p3 with ⟨b, r5⟩
                              simp only [hid3] at hrun
                              cases hs2 : st.sortMap.lookup b with
                              | none => simp [hs2] at hrun
                              | some s2 =>
                                  simp only [hs2] at hrun
                                  cases hsemi : chOuter 0x3B r5 with
                                  | none => simp [hsemi] at hrun
                                  | some r6 =>
                                      simp only [hsemi] at hrun
                                      cases hcoeAdd : addCoercion st.nsorts st.termSig st.coe tid s1 s2 with
                                      | none => simp [hcoeAdd] at hrun
                                      | some coe' =>
                                          simp only [hcoeAdd, Option.some.injEq] at hrun
                                          subst st'
                                          obtain ⟨hlen1, hbv1, hfId, hlex1⟩ := lexNamedIdent_spec hid1
                                          obtain ⟨hlen2, hbv2, hlex2⟩ :=
                                            chOuter_spec (by decide : isSingleDelimByte 0x3A = true) hcol
                                          obtain ⟨hlen3, hbv3, haId, hlex3⟩ := lexNamedIdent_spec hid2
                                          obtain ⟨hlen4, hbv4, hlex4⟩ :=
                                            chOuter_spec (by decide : isSingleDelimByte 0x3E = true) hgt
                                          obtain ⟨hlen5, hbv5, hbId, hlex5⟩ := lexNamedIdent_spec hid3
                                          obtain ⟨hlen6, hbv6, hlex6⟩ :=
                                            chOuter_spec (by decide : isSingleDelimByte 0x3B = true) hsemi
                                          have ⟨haddOk, hcoeRel'⟩ :=
                                            coeStateRel_addCoercion href.envWF href.sorts href.terms href.coe
                                              (href.termMapEq ▸ htf) (href.sortMapEq ▸ hs1) (href.sortMapEq ▸ hs2)
                                              hcoeAdd
                                          set env' : Env := { senv.mathEnv with coercions := senv.mathEnv.coercions ++ [⟨fname, a, b⟩] }
                                          refine ⟨{ senv with mathEnv := env' }, .coercion fname a b,
                                            [fname, ":", a, ">", b, ";"],
                                            .node "statement_coercion" [.leaf "id_tok" fname, .leaf "id_tok" a, .leaf "id_tok" b],
                                            by dsimp only; omega, hbok, ?_, ?_, ?_, ?_, ?_⟩
                                          · exact Derives.node
                                              ⟨"statement_coercion", "statement",
                                                [.lit "coercion", .tok "id_tok", .lit ":", .tok "id_tok", .lit ">", .tok "id_tok", .lit ";"]⟩
                                              (by rw [stage1_prod_eq]; rfl)
                                              ["coercion", fname, ":", a, ">", b, ";"]
                                              [.leaf "id_tok" fname, .leaf "id_tok" a, .leaf "id_tok" b]
                                              (.lit "coercion" (.tok "id_tok" fname
                                                (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                (by simp [mm0Stage1Grammar, inSortUtf8, hfId])
                                                (.lit ":" (.tok "id_tok" a
                                                  (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                  (by simp [mm0Stage1Grammar, inSortUtf8, haId])
                                                  (.lit ">" (.tok "id_tok" b
                                                    (by simp [mm0Stage1Grammar, specCorrespondence_tokenSorts_eq])
                                                    (by simp [mm0Stage1Grammar, inSortUtf8, hbId])
                                                    (.lit ";" .nil)))))))
                                          · simp [decodeStmt, decodeLeaf]
                                          · exact StepStmt.coercion haddOk
                                          · exact
                                              { bytesValid := fun _ => hbv6 (hbv5 (hbv4 (hbv3 (hbv2 (hbv1 hbv0)))))
                                                sortMapEq := href.sortMapEq
                                                termMapEq := href.termMapEq
                                                thmNamesEq := href.thmNamesEq
                                                nsortsEq := href.nsortsEq
                                                ntermsEq := href.ntermsEq
                                                nthmsEq := href.nthmsEq
                                                envWF := envWF_addCoercion href.envWF haddOk
                                                sorts := href.sorts
                                                terms := href.terms
                                                coe := hcoeRel'
                                                delims := href.delims
                                                notas := notationsRel_of_env_eq href.notas rfl rfl rfl rfl rfl rfl }
                                          · intro toks ht
                                            exact hlex1 _ (hlex2 _ (hlex3 _ (hlex4 _ (hlex5 _ (hlex6 toks ht)))))


end Mettapedia.Languages.MM0.SpecParserSoundness

end
