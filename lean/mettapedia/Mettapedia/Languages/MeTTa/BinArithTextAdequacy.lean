module

public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Ring
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Kernels
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Portions
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Digits
public import Mettapedia.Tools.KernelReflexivity
import all Init.Data.Repr

/-!
# General Mathematical Adequacy of `BinArithText.module`

This module proves soundness, totality, and uniqueness (determinism) for every judgment of
`BinArithText.module` over all canonical binary naturals (`ℕ`), canonical signed integers (`ℤ`),
optional signed integers (`Option ℤ`), 8-bit bytes (`UInt8`), and flat byte text (`List UInt8`),
directly bridging to the GSLT derivation relation `DerivesWith (reconstructed text)` loaded from
`BinArithText.module`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Languages.MeTTa.BinArithTextAdequacy

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open ParametricDecode (Declarations)
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Loading `BinArithText.module` directly from source -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
set_option maxHeartbeats 2000000 in
#joined_theory "../../../../../metta/gslt/module/definitions/ho/BinArithText.module" ArithText
end

#assembled_block ArithText

/-- The sort formers declared in `BinArithText.module`. -/
def families : List ParametricDecode.Family := read_page% ArithText.block

abbrev H : Sorts := ParametricDecode.heads families

/-- The constructors, judgments, and inference rules of `BinArithText.module`. -/
def text : Declarations H := read_page% ArithText.block

theorem block_eq : ParametricDeclarations.assembledBlock [] ArithText.module = .ok ArithText.block := by
  kernel_reflexivity

theorem page_eq : ParametricDeclarations.extendR ⟨[], {}⟩ ArithText.block = .ok ⟨families, text⟩ := by
  kernel_reflexivity

/-- **Source-of-truth theorem:** `families` and `text` are the exact declarations parsed from
`BinArithText.module`. -/
theorem language_eq : ArithText.language = .ok ⟨families, text⟩ :=
  ParametricDeclarations.language_of_block block_eq page_eq

theorem distinct : (families.map (·.head.name)).Nodup := by decide +kernel

/-- The places of the sort formers of `BinArithText.module`. -/
def formers : FormerPlaces H := .heads distinct

/-- The constructors of `BinArithText.module` extended with framework splices. -/
abbrev Terms : Schemes H Constructor := FamilyFormation.WrittenOut.Terms text.constructors

/-- The declared judgments and framework claims of `BinArithText.module`. -/
abbrev Judged : Schemes H Relation := JudgmentsWithProofs.table (declared text.judgments) (claims H)

/-- Numbers for the sorts, constructors, and judgments of `BinArithText.module`. -/
abbrev numbers : Numbers H (.ofList text.constructors) Judged (nothing H) :=
  provedNumbers formers text.constructors text.judgments

/-- The code of an inference reading of `BinArithText.module`. -/
abbrev codeOfReading (r : Reading text) : InferenceCode :=
  codeProved (d := text) (js := text.judgments) (is := text.rules) formers r

/-- Whether every premise of an inference reading is a judgment or claim. -/
def isClaimReading (r : Reading text) : Bool :=
  r.body.1.all fun
    | .claim _ => true
    | _ => false

/-- Code and all-claims flag of an inference reading. -/
def readingEntry (r : Reading text) : InferenceCode × Bool :=
  (codeOfReading r, isClaimReading r)

/-- All 190 inference codes of `BinArithText.module`, evaluated once. -/
def codes : List InferenceCode := evaluated% ((found text).map codeOfReading)

/-- The 190 inference codes partitioned into 7 logical groups for modular verification. -/
def group1Codes : List InferenceCode := evaluated% (codes.take 21)
def group2Codes : List InferenceCode := evaluated% ((codes.drop 21).take 23)
def group3Codes : List InferenceCode := evaluated% ((codes.drop 44).take 33)
def group4Codes : List InferenceCode := evaluated% ((codes.drop 77).take 37)
def group5Codes : List InferenceCode := evaluated% ((codes.drop 114).take 26)
def group6Codes : List InferenceCode := evaluated% ((codes.drop 140).take 27)
def group7Codes : List InferenceCode := evaluated% ((codes.drop 167).take 23)

theorem counts :
    families.length = 8 ∧
    text.constructors.length = 18 ∧
    text.judgments.length = 43 ∧
    text.rules.length = 190 ∧
    codes.length = 190 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> kernel_reflexivity

theorem codes_eq_groups :
    codes = group1Codes ++ (group2Codes ++ (group3Codes ++ (group4Codes ++
      (group5Codes ++ (group6Codes ++ group7Codes))))) := by
  kernel_reflexivity

/-- Portion check for verifying `codes` and `isClaimReading` against `text` in the Lean kernel. -/
def portion (k : Nat) : Bool :=
  codedFrom readingEntry (0 + k * 10) (((codes.map (·, true)).drop (k * 10)).take 10)

kernel_checks portions : portion below 19

theorem text_read : (readings text).isOk = true ∧ (found text).map readingEntry = codes.map (·, true) :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 10 19 (by decide +kernel) portions)

/-- **Every inference of `BinArithText.module` is accepted by the GSLT reader, and `codes` are its
exact coded inferences.** -/
theorem text_coded : (readings text).isOk = true ∧ (found text).map codeOfReading = codes := by
  refine ⟨text_read.1, ?_⟩
  have h := congrArg (List.map Prod.fst) text_read.2
  rw [List.map_map, List.map_map] at h
  exact h.trans (List.map_id _)

/-- **Every premise of every inference in `BinArithText.module` is a judgment or claim.** -/
theorem ofClaims_text : OfClaims (inferences text) := by
  refine (ofClaims_iff (readings_found text_coded.1)).mpr fun r mem p pmem => ?_
  have hmem := List.mem_map_of_mem (f := readingEntry) mem
  rw [text_read.2] at hmem
  obtain ⟨_, _, heq⟩ := List.mem_map.mp hmem
  have hall : isClaimReading r = true := (congrArg Prod.snd heq).symm
  have hp := List.all_eq_true.mp hall p pmem
  cases p with
  | claim q => exact ⟨q, rfl⟩
  | _ => cases hp

theorem plain_codes : ∀ c ∈ codes, c.isPlain = true := by decide +kernel

theorem here (t : Tree) : t.substituteMany (SignatureIndexedABT.Scheme.supplied 0 []) = t :=
  SignatureIndexedABT.Term.substituteMany_ids t

/-! ## Sorts, constructors, and judgments of `BinArithText.module` -/

theorem bool_arity : H "Bool" = some 0 := by decide +kernel
theorem bit_arity : H "Bit" = some 0 := by decide +kernel
theorem digits_arity : H "Digits" = some 0 := by decide +kernel
theorem cmp_arity : H "Cmp" = some 0 := by decide +kernel
theorem z_arity : H "Z" = some 0 := by decide +kernel
theorem zOpt_arity : H "ZOpt" = some 0 := by decide +kernel
theorem byte_arity : H "Byte" = some 0 := by decide +kernel
theorem text_arity : H "Text" = some 0 := by decide +kernel

section Syntax
variable {U : Type}

abbrev boolTy : Ty H U := .con "Bool" [] bool_arity
abbrev bitTy : Ty H U := .con "Bit" [] bit_arity
abbrev digitsTy : Ty H U := .con "Digits" [] digits_arity
abbrev cmpTy : Ty H U := .con "Cmp" [] cmp_arity
abbrev zTy : Ty H U := .con "Z" [] z_arity
abbrev zOptTy : Ty H U := .con "ZOpt" [] zOpt_arity
abbrev byteTy : Ty H U := .con "Byte" [] byte_arity
abbrev textTy : Ty H U := .con "Text" [] text_arity

variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

/-- The judgments and claims of `BinArithText.module` in context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Terms Judged U) F Γ

/-! ### Term constructors -/

def ttTerm : T F Γ boolTy := .op (.inl ⟨.declared ⟨.inl (0 : Fin 18), noSorts⟩, rfl⟩) .nil
def ffTerm : T F Γ boolTy := .op (.inl ⟨.declared ⟨.inl (1 : Fin 18), noSorts⟩, rfl⟩) .nil

def boolTerm : Bool → T F Γ boolTy
  | true => ttTerm
  | false => ffTerm

def offTerm : T F Γ bitTy := .op (.inl ⟨.declared ⟨.inl (2 : Fin 18), noSorts⟩, rfl⟩) .nil
def onTerm : T F Γ bitTy := .op (.inl ⟨.declared ⟨.inl (3 : Fin 18), noSorts⟩, rfl⟩) .nil

def bitTerm : Bool → T F Γ bitTy
  | false => offTerm
  | true => onTerm

def zeroTerm : T F Γ digitsTy := .op (.inl ⟨.declared ⟨.inl (4 : Fin 18), noSorts⟩, rfl⟩) .nil
def evenTerm (n : T F Γ digitsTy) : T F Γ digitsTy :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 18), noSorts⟩, rfl⟩) (.cons n .nil)
def oddTerm (n : T F Γ digitsTy) : T F Γ digitsTy :=
  .op (.inl ⟨.declared ⟨.inl (6 : Fin 18), noSorts⟩, rfl⟩) (.cons n .nil)

def cLtTerm : T F Γ cmpTy := .op (.inl ⟨.declared ⟨.inl (7 : Fin 18), noSorts⟩, rfl⟩) .nil
def cEqTerm : T F Γ cmpTy := .op (.inl ⟨.declared ⟨.inl (8 : Fin 18), noSorts⟩, rfl⟩) .nil
def cGtTerm : T F Γ cmpTy := .op (.inl ⟨.declared ⟨.inl (9 : Fin 18), noSorts⟩, rfl⟩) .nil

def cmpTerm : Ordering → T F Γ cmpTy
  | .lt => cLtTerm
  | .eq => cEqTerm
  | .gt => cGtTerm

def zZeroTerm : T F Γ zTy := .op (.inl ⟨.declared ⟨.inl (10 : Fin 18), noSorts⟩, rfl⟩) .nil
def zPosTerm (d : T F Γ digitsTy) : T F Γ zTy :=
  .op (.inl ⟨.declared ⟨.inl (11 : Fin 18), noSorts⟩, rfl⟩) (.cons d .nil)
def zNegTerm (d : T F Γ digitsTy) : T F Γ zTy :=
  .op (.inl ⟨.declared ⟨.inl (12 : Fin 18), noSorts⟩, rfl⟩) (.cons d .nil)

def zNoneTerm : T F Γ zOptTy := .op (.inl ⟨.declared ⟨.inl (13 : Fin 18), noSorts⟩, rfl⟩) .nil
def zSomeTerm (z : T F Γ zTy) : T F Γ zOptTy :=
  .op (.inl ⟨.declared ⟨.inl (14 : Fin 18), noSorts⟩, rfl⟩) (.cons z .nil)

def byteTerm (b7 b6 b5 b4 b3 b2 b1 b0 : T F Γ bitTy) : T F Γ byteTy :=
  .op (.inl ⟨.declared ⟨.inl (15 : Fin 18), noSorts⟩, rfl⟩)
    (.cons b7 (.cons b6 (.cons b5 (.cons b4 (.cons b3 (.cons b2 (.cons b1 (.cons b0 .nil))))))))

def tNilTerm : T F Γ textTy := .op (.inl ⟨.declared ⟨.inl (16 : Fin 18), noSorts⟩, rfl⟩) .nil
def tConsTerm (c : T F Γ byteTy) (rest : T F Γ textTy) : T F Γ textTy :=
  .op (.inl ⟨.declared ⟨.inl (17 : Fin 18), noSorts⟩, rfl⟩) (.cons c (.cons rest .nil))

/-! ### Canonical encoders -/

/-- Render `Digits L` into a `BinArithText` term of sort `Digits`. -/
def renderDigits {L : Type} (f : L → T F Γ digitsTy) : Digits L → T F Γ digitsTy
  | .other l => f l
  | .zero => zeroTerm
  | .even n => evenTerm (renderDigits f n)
  | .odd n => oddTerm (renderDigits f n)

/-- Canonical LSB-first binary numeral for `n : ℕ` (no leading `Even Zero`). -/
def numeral (n : Nat) : T F Γ digitsTy := renderDigits Empty.elim (Digits.number n : Digits Empty)

theorem numeral_zero : (numeral 0 : T F Γ digitsTy) = zeroTerm := by
  simp [numeral, Digits.number_zero, renderDigits]

theorem numeral_odd (n : Nat) : (numeral (2 * n + 1) : T F Γ digitsTy) = oddTerm (numeral n) := by
  simp [numeral, Digits.number_odd, renderDigits]

theorem numeral_even {n : Nat} (hn : n ≠ 0) : (numeral (2 * n) : T F Γ digitsTy) = evenTerm (numeral n) := by
  simp [numeral, Digits.number_even hn, renderDigits]

theorem numeral_one : (numeral 1 : T F Γ digitsTy) = oddTerm zeroTerm := by
  simpa [numeral_zero] using numeral_odd (F := F) (Γ := Γ) 0

/-- Canonical signed integer encoding `ℤ → T F Γ zTy`. -/
def encodeZ : Int → T F Γ zTy
  | .ofNat 0 => zZeroTerm
  | .ofNat (n + 1) => zPosTerm (numeral (n + 1))
  | .negSucc n => zNegTerm (numeral (n + 1))

theorem encodeZ_zero : (encodeZ 0 : T F Γ zTy) = zZeroTerm := rfl

theorem encodeZ_natCast_pos {n : Nat} (hn : n ≠ 0) :
    (encodeZ (n : Int) : T F Γ zTy) = zPosTerm (numeral n) := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ k => rfl

theorem encodeZ_neg_natCast_pos {n : Nat} (hn : n ≠ 0) :
    (encodeZ (-(n : Int)) : T F Γ zTy) = zNegTerm (numeral n) := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ k => rfl

/-- Canonical optional signed integer encoding `Option ℤ → T F Γ zOptTy`. -/
def encodeZOpt : Option Int → T F Γ zOptTy
  | none => zNoneTerm
  | some z => zSomeTerm (encodeZ z)

/-- Canonical 8-bit byte encoding `UInt8 → T F Γ byteTy` (MSB-first `b7 .. b0`). -/
def encodeByte (u : UInt8) : T F Γ byteTy :=
  byteTerm
    (bitTerm (u.toNat.testBit 7))
    (bitTerm (u.toNat.testBit 6))
    (bitTerm (u.toNat.testBit 5))
    (bitTerm (u.toNat.testBit 4))
    (bitTerm (u.toNat.testBit 3))
    (bitTerm (u.toNat.testBit 2))
    (bitTerm (u.toNat.testBit 1))
    (bitTerm (u.toNat.testBit 0))

/-- Canonical flat-byte text encoding `List UInt8 → T F Γ textTy`. -/
def encodeText : List UInt8 → T F Γ textTy
  | [] => tNilTerm
  | u :: rest => tConsTerm (encodeByte u) (encodeText rest)

/-! ### Constructor injectivity and disjointness -/

theorem boolTerm_injective : Function.Injective (boolTerm : Bool → T F Γ boolTy)
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => nomatch h
  | false, true, h => nomatch h

theorem bitTerm_injective : Function.Injective (bitTerm : Bool → T F Γ bitTy)
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => nomatch h
  | false, true, h => nomatch h

theorem cmpTerm_injective : Function.Injective (cmpTerm : Ordering → T F Γ cmpTy)
  | .lt, .lt, _ => rfl
  | .eq, .eq, _ => rfl
  | .gt, .gt, _ => rfl
  | .lt, .eq, h | .lt, .gt, h | .eq, .lt, h | .eq, .gt, h | .gt, .lt, h | .gt, .eq, h => nomatch h

theorem evenTerm_injective : Function.Injective (evenTerm : T F Γ digitsTy → T F Γ digitsTy) := fun _ _ h => by
  cases h; rfl

theorem oddTerm_injective : Function.Injective (oddTerm : T F Γ digitsTy → T F Γ digitsTy) := fun _ _ h => by
  cases h; rfl

theorem zero_ne_even (a : T F Γ digitsTy) : zeroTerm ≠ evenTerm a := fun h => by cases h
theorem zero_ne_odd (a : T F Γ digitsTy) : zeroTerm ≠ oddTerm a := fun h => by cases h
theorem even_ne_odd (a b : T F Γ digitsTy) : evenTerm a ≠ oddTerm b := fun h => by cases h

theorem zPosTerm_injective : Function.Injective (zPosTerm : T F Γ digitsTy → T F Γ zTy) := fun _ _ h => by
  cases h; rfl

theorem zNegTerm_injective : Function.Injective (zNegTerm : T F Γ digitsTy → T F Γ zTy) := fun _ _ h => by
  cases h; rfl

theorem zZero_ne_zPos (d : T F Γ digitsTy) : zZeroTerm ≠ zPosTerm d := fun h => by cases h
theorem zZero_ne_zNeg (d : T F Γ digitsTy) : zZeroTerm ≠ zNegTerm d := fun h => by cases h
theorem zPos_ne_zNeg (a b : T F Γ digitsTy) : zPosTerm a ≠ zNegTerm b := fun h => by cases h

theorem zSomeTerm_injective : Function.Injective (zSomeTerm : T F Γ zTy → T F Γ zOptTy) := fun _ _ h => by
  cases h; rfl

theorem zNone_ne_zSome (z : T F Γ zTy) : zNoneTerm ≠ zSomeTerm z := fun h => by cases h

theorem byteTerm_inj {b7 b6 b5 b4 b3 b2 b1 b0 c7 c6 c5 c4 c3 c2 c1 c0 : T F Γ bitTy}
    (h : byteTerm b7 b6 b5 b4 b3 b2 b1 b0 = byteTerm c7 c6 c5 c4 c3 c2 c1 c0) :
    b7 = c7 ∧ b6 = c6 ∧ b5 = c5 ∧ b4 = c4 ∧ b3 = c3 ∧ b2 = c2 ∧ b1 = c1 ∧ b0 = c0 := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tConsTerm_inj {c1 c2 : T F Γ byteTy} {r1 r2 : T F Γ textTy}
    (h : tConsTerm c1 r1 = tConsTerm c2 r2) : c1 = c2 ∧ r1 = r2 := by
  cases h
  exact ⟨rfl, rfl⟩

theorem tNil_ne_tCons (c : T F Γ byteTy) (r : T F Γ textTy) : tNilTerm ≠ tConsTerm c r := fun h => by cases h

/-! ### Canonical inversion lemmas for encoders -/

theorem numeral_eq_zero_iff {n : Nat} : (numeral n : T F Γ digitsTy) = zeroTerm ↔ n = 0 := by
  constructor
  · intro h
    induction n using Digits.cases_digits with
    | zero => rfl
    | even k hk _ => rw [numeral_even hk] at h; exact absurd h.symm (zero_ne_even _)
    | odd k _ => rw [numeral_odd] at h; exact absurd h.symm (zero_ne_odd _)
  · rintro rfl; exact numeral_zero

theorem numeral_eq_even_iff {n : Nat} {a : T F Γ digitsTy} :
    (numeral n : T F Γ digitsTy) = evenTerm a ↔ ∃ k, k ≠ 0 ∧ n = 2 * k ∧ a = numeral k := by
  constructor
  · intro h
    induction n using Digits.cases_digits with
    | zero => rw [numeral_zero] at h; exact absurd h (zero_ne_even _)
    | even k hk _ =>
        rw [numeral_even hk] at h
        exact ⟨k, hk, rfl, (evenTerm_injective h).symm⟩
    | odd k _ => rw [numeral_odd] at h; exact absurd h.symm (even_ne_odd _ _)
  · rintro ⟨k, hk, rfl, rfl⟩; exact numeral_even hk

theorem numeral_eq_odd_iff {n : Nat} {a : T F Γ digitsTy} :
    (numeral n : T F Γ digitsTy) = oddTerm a ↔ ∃ k, n = 2 * k + 1 ∧ a = numeral k := by
  constructor
  · intro h
    induction n using Digits.cases_digits with
    | zero => rw [numeral_zero] at h; exact absurd h (zero_ne_odd _)
    | even k hk _ => rw [numeral_even hk] at h; exact absurd h (even_ne_odd _ _)
    | odd k _ =>
        rw [numeral_odd] at h
        exact ⟨k, rfl, (oddTerm_injective h).symm⟩
  · rintro ⟨k, rfl, rfl⟩; exact numeral_odd k

theorem numeral_injective : Function.Injective (numeral : Nat → T F Γ digitsTy) := by
  intro m
  induction m using Digits.cases_digits with
  | zero =>
      intro n h
      rw [numeral_zero] at h
      exact (numeral_eq_zero_iff.mp h.symm).symm
  | even m hm ih =>
      intro n h
      rw [numeral_even hm] at h
      obtain ⟨k, _, rfl, heq⟩ := numeral_eq_even_iff.mp h.symm
      rw [ih heq]
  | odd m ih =>
      intro n h
      rw [numeral_odd] at h
      obtain ⟨k, rfl, heq⟩ := numeral_eq_odd_iff.mp h.symm
      rw [ih heq]

theorem encodeZ_eq_zZero_iff {z : Int} : (encodeZ z : T F Γ zTy) = zZeroTerm ↔ z = 0 := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => simp [encodeZ]
      | succ k =>
          simp only [encodeZ, Int.ofNat_eq_natCast]
          exact ⟨fun h => absurd h.symm (zZero_ne_zPos _), fun h => by omega⟩
  | negSucc k =>
      simp only [encodeZ, Int.negSucc_eq]
      exact ⟨fun h => absurd h.symm (zZero_ne_zNeg _), fun h => by omega⟩

theorem encodeZ_eq_zPos_iff {z : Int} {d : T F Γ digitsTy} :
    (encodeZ z : T F Γ zTy) = zPosTerm d ↔ ∃ n : Nat, n ≠ 0 ∧ z = (n : Int) ∧ d = numeral n := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          constructor
          · intro h; exact absurd h (zZero_ne_zPos _)
          · rintro ⟨k, hk, h0, _⟩; simp only [Int.ofNat_eq_natCast] at h0; omega
      | succ k =>
          constructor
          · intro h; exact ⟨k + 1, Nat.succ_ne_zero k, rfl, (zPosTerm_injective h).symm⟩
          · rintro ⟨m, _, hEq, rfl⟩
            simp only [Int.ofNat_eq_natCast] at hEq
            have : m = k + 1 := by omega
            subst this; rfl
  | negSucc k =>
      constructor
      · intro h; exact absurd h.symm (zPos_ne_zNeg _ _)
      · rintro ⟨m, _, hEq, _⟩; simp only [Int.negSucc_eq] at hEq; omega

theorem encodeZ_eq_zNeg_iff {z : Int} {d : T F Γ digitsTy} :
    (encodeZ z : T F Γ zTy) = zNegTerm d ↔ ∃ n : Nat, n ≠ 0 ∧ z = -(n : Int) ∧ d = numeral n := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          constructor
          · intro h; exact absurd h (zZero_ne_zNeg _)
          · rintro ⟨k, hk, h0, _⟩; simp only [Int.ofNat_eq_natCast] at h0; omega
      | succ k =>
          constructor
          · intro h; exact absurd h (zPos_ne_zNeg _ _)
          · rintro ⟨m, _, hEq, _⟩; simp only [Int.ofNat_eq_natCast] at hEq; omega
  | negSucc k =>
      constructor
      · intro h; exact ⟨k + 1, Nat.succ_ne_zero k, rfl, (zNegTerm_injective h).symm⟩
      · rintro ⟨m, _, hEq, rfl⟩
        simp only [Int.negSucc_eq] at hEq
        have : m = k + 1 := by omega
        subst this; rfl

theorem encodeZ_injective : Function.Injective (encodeZ : Int → T F Γ zTy) := by
  intro x y h
  cases x with
  | ofNat m =>
      cases m with
      | zero => exact (encodeZ_eq_zZero_iff.mp h.symm).symm
      | succ k =>
          obtain ⟨n, _, rfl, hd⟩ := encodeZ_eq_zPos_iff.mp h.symm
          have := numeral_injective hd
          simp only [Int.ofNat_eq_natCast]; omega
  | negSucc k =>
      obtain ⟨n, _, rfl, hd⟩ := encodeZ_eq_zNeg_iff.mp h.symm
      have := numeral_injective hd
      simp only [Int.negSucc_eq]; omega

theorem encodeZOpt_injective : Function.Injective (encodeZOpt : Option Int → T F Γ zOptTy) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd h (zNone_ne_zSome _)
  · exact absurd h.symm (zNone_ne_zSome _)
  · exact congrArg some (encodeZ_injective (zSomeTerm_injective h))

/-- Pack 8 MSB-first bits into a `UInt8`. -/
def bitsToUInt8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : UInt8 :=
  UInt8.ofNat
    (b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 +
     b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 + b0.toNat)

theorem bitsToUInt8_testBit (u : UInt8) :
    bitsToUInt8
      (u.toNat.testBit 7) (u.toNat.testBit 6) (u.toNat.testBit 5) (u.toNat.testBit 4)
      (u.toNat.testBit 3) (u.toNat.testBit 2) (u.toNat.testBit 1) (u.toNat.testBit 0) = u := by
  have hu : u.toNat < 256 := u.toBitVec.isLt
  apply UInt8.toNat_inj.mp
  unfold bitsToUInt8
  rw [UInt8.toNat_ofNat']
  have hval :
      (u.toNat.testBit 7).toNat * 128 + (u.toNat.testBit 6).toNat * 64 +
      (u.toNat.testBit 5).toNat * 32 + (u.toNat.testBit 4).toNat * 16 +
      (u.toNat.testBit 3).toNat * 8 + (u.toNat.testBit 2).toNat * 4 +
      (u.toNat.testBit 1).toNat * 2 + (u.toNat.testBit 0).toNat = u.toNat := by
    have htb (k : Nat) : (u.toNat.testBit k).toNat = (u.toNat / 2 ^ k) % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : (u.toNat / 2 ^ k) % 2 = 1
      · simp [h]
      · simp [h]; omega
    simp only [htb]
    omega
  rw [hval, Nat.mod_eq_of_lt hu]

theorem encodeByte_injective : Function.Injective (encodeByte : UInt8 → T F Γ byteTy) := by
  intro u v h
  obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩ := byteTerm_inj h
  rw [← bitsToUInt8_testBit u, ← bitsToUInt8_testBit v,
      bitTerm_injective h7, bitTerm_injective h6, bitTerm_injective h5, bitTerm_injective h4,
      bitTerm_injective h3, bitTerm_injective h2, bitTerm_injective h1, bitTerm_injective h0]

theorem encodeText_eq_tNil_iff {s : List UInt8} : (encodeText s : T F Γ textTy) = tNilTerm ↔ s = [] := by
  cases s with
  | nil => simp [encodeText]
  | cons u us => simp [encodeText, (tNil_ne_tCons _ _).symm]

theorem encodeText_eq_tCons_iff {s : List UInt8} {c : T F Γ byteTy} {r : T F Γ textTy} :
    (encodeText s : T F Γ textTy) = tConsTerm c r ↔
      ∃ u us, s = u :: us ∧ c = encodeByte u ∧ r = encodeText us := by
  cases s with
  | nil =>
      constructor
      · intro h; exact absurd h (tNil_ne_tCons _ _)
      · rintro ⟨_, _, h, _⟩; cases h
  | cons u us =>
      constructor
      · intro h
        obtain ⟨hc, hr⟩ := tConsTerm_inj h
        exact ⟨u, us, rfl, hc.symm, hr.symm⟩
      · rintro ⟨u', us', hEq, rfl, rfl⟩
        cases hEq
        rfl

theorem encodeText_injective : Function.Injective (encodeText : List UInt8 → T F Γ textTy) := by
  intro s₁
  induction s₁ with
  | nil =>
      intro s₂ h
      exact (encodeText_eq_tNil_iff.mp h.symm).symm
  | cons u us ih =>
      intro s₂ h
      obtain ⟨v, vs, rfl, hc, hr⟩ := encodeText_eq_tCons_iff.mp h.symm
      rw [encodeByte_injective hc, ih hr]

/-! ### Judgment constructors (all 43 declared judgments + apartness claim) -/

def followingJ (a b : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (0 : Fin 43), noSorts⟩, .cons a (.cons b .nil)⟩
def previousJ (a b : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (1 : Fin 43), noSorts⟩, .cons a (.cons b .nil)⟩
def doubledJ (a b : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (2 : Fin 43), noSorts⟩, .cons a (.cons b .nil)⟩
def followsJ (i : T F Γ bitTy) (a b : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (3 : Fin 43), noSorts⟩, .cons i (.cons a (.cons b .nil))⟩
def sumJ (a b c : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (4 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def cmpTieJ (r1 r2 r3 : T F Γ cmpTy) : J F Γ :=
  ⟨⟨.inl (5 : Fin 43), noSorts⟩, .cons r1 (.cons r2 (.cons r3 .nil))⟩
def cmpDigitsJ (a b : T F Γ digitsTy) (r : T F Γ cmpTy) : J F Γ :=
  ⟨⟨.inl (6 : Fin 43), noSorts⟩, .cons a (.cons b (.cons r .nil))⟩
def cmpIsLtJ (r : T F Γ cmpTy) (b : T F Γ boolTy) : J F Γ :=
  ⟨⟨.inl (7 : Fin 43), noSorts⟩, .cons r (.cons b .nil)⟩
def differenceJ (a b c : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (8 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def productJ (a b c : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (9 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def reducedJ (a b : T F Γ digitsTy) (bit : T F Γ bitTy) (out : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (10 : Fin 43), noSorts⟩, .cons a (.cons b (.cons bit (.cons out .nil)))⟩
def reducedStepJ (r : T F Γ cmpTy) (a b : T F Γ digitsTy) (bit : T F Γ bitTy) (out : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (11 : Fin 43), noSorts⟩, .cons r (.cons a (.cons b (.cons bit (.cons out .nil))))⟩
def divModDigitsJ (a b q r : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (12 : Fin 43), noSorts⟩, .cons a (.cons b (.cons q (.cons r .nil)))⟩
def digitwiseJ (i j k : T F Γ bitTy) (a b c : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (13 : Fin 43), noSorts⟩, .cons i (.cons j (.cons k (.cons a (.cons b (.cons c .nil)))))⟩
def shiftLDigitsJ (a k r : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (14 : Fin 43), noSorts⟩, .cons a (.cons k (.cons r .nil))⟩
def shiftLPosJ (a k r : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (15 : Fin 43), noSorts⟩, .cons a (.cons k (.cons r .nil))⟩
def shiftRDigitsJ (a k r : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (16 : Fin 43), noSorts⟩, .cons a (.cons k (.cons r .nil))⟩
def bitLenDigitsJ (a n : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (17 : Fin 43), noSorts⟩, .cons a (.cons n .nil)⟩
def mkPosJ (d : T F Γ digitsTy) (z : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (18 : Fin 43), noSorts⟩, .cons d (.cons z .nil)⟩
def mkNegJ (d : T F Γ digitsTy) (z : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (19 : Fin 43), noSorts⟩, .cons d (.cons z .nil)⟩
def zNegateJ (a b : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (20 : Fin 43), noSorts⟩, .cons a (.cons b .nil)⟩
def zAddDiffJ (r : T F Γ cmpTy) (a b : T F Γ digitsTy) (out : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (21 : Fin 43), noSorts⟩, .cons r (.cons a (.cons b (.cons out .nil)))⟩
def modFlipPosJ (r y : T F Γ digitsTy) (out : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (22 : Fin 43), noSorts⟩, .cons r (.cons y (.cons out .nil))⟩
def modFlipNegJ (r y : T F Γ digitsTy) (out : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (23 : Fin 43), noSorts⟩, .cons r (.cons y (.cons out .nil))⟩
def exactPosJ (q r : T F Γ digitsTy) (out : T F Γ zOptTy) : J F Γ :=
  ⟨⟨.inl (24 : Fin 43), noSorts⟩, .cons q (.cons r (.cons out .nil))⟩
def exactNegJ (q r : T F Γ digitsTy) (out : T F Γ zOptTy) : J F Γ :=
  ⟨⟨.inl (25 : Fin 43), noSorts⟩, .cons q (.cons r (.cons out .nil))⟩
def zAddJ (a b c : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (26 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def zSubJ (a b c : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (27 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def zMulJ (a b c : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (28 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def zLessJ (a b : T F Γ zTy) (out : T F Γ boolTy) : J F Γ :=
  ⟨⟨.inl (29 : Fin 43), noSorts⟩, .cons a (.cons b (.cons out .nil))⟩
def zDifferentJ (a b : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (30 : Fin 43), noSorts⟩, .cons a (.cons b .nil)⟩
def zModJ (a b : T F Γ zTy) (out : T F Γ zOptTy) : J F Γ :=
  ⟨⟨.inl (31 : Fin 43), noSorts⟩, .cons a (.cons b (.cons out .nil))⟩
def zExactDivJ (a b : T F Γ zTy) (out : T F Γ zOptTy) : J F Γ :=
  ⟨⟨.inl (32 : Fin 43), noSorts⟩, .cons a (.cons b (.cons out .nil))⟩
def zAndJ (a b c : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (33 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def zOrJ (a b c : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (34 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def zXorJ (a b c : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (35 : Fin 43), noSorts⟩, .cons a (.cons b (.cons c .nil))⟩
def zShiftLJ (a b : T F Γ zTy) (out : T F Γ zOptTy) : J F Γ :=
  ⟨⟨.inl (36 : Fin 43), noSorts⟩, .cons a (.cons b (.cons out .nil))⟩
def zShiftRJ (a b : T F Γ zTy) (out : T F Γ zOptTy) : J F Γ :=
  ⟨⟨.inl (37 : Fin 43), noSorts⟩, .cons a (.cons b (.cons out .nil))⟩
def zBitLenJ (a out : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (38 : Fin 43), noSorts⟩, .cons a (.cons out .nil)⟩
def textLenDigitsJ (t : T F Γ textTy) (n : T F Γ digitsTy) : J F Γ :=
  ⟨⟨.inl (39 : Fin 43), noSorts⟩, .cons t (.cons n .nil)⟩
def textAppendJ (a b r : T F Γ textTy) : J F Γ :=
  ⟨⟨.inl (40 : Fin 43), noSorts⟩, .cons a (.cons b (.cons r .nil))⟩
def textDifferentJ (a b : T F Γ textTy) : J F Γ :=
  ⟨⟨.inl (41 : Fin 43), noSorts⟩, .cons a (.cons b .nil)⟩
def textLenJ (t : T F Γ textTy) (z : T F Γ zTy) : J F Γ :=
  ⟨⟨.inl (42 : Fin 43), noSorts⟩, .cons t (.cons z .nil)⟩

/-- The apartness claim `[s] l /= r`. -/
def apartJ {s : Ty H U} (l r : T F Γ s) : J F Γ :=
  ⟨⟨.inr .apart, fun _ => s⟩, .cons l (.cons r .nil)⟩

end Syntax

/-! ## Canonical Tree Decoders and Exact Round-Trip Theorems -/

section Decoders

/-- Decode a canonical `Bool` tree (`tt` / `ff`). -/
def decodeBoolTree : Tree → Option Bool
  | .node (.operation 0 []) .nil => some true
  | .node (.operation 1 []) .nil => some false
  | _ => none

/-- Decode a canonical `Bit` tree (`Off` / `On`). -/
def decodeBitTree : Tree → Option Bool
  | .node (.operation 2 []) .nil => some false
  | .node (.operation 3 []) .nil => some true
  | _ => none

/-- Decode a canonical `Digits` tree into `ℕ`, rejecting non-canonical leading `Even Zero`. -/
def decodeDigitsTree : Tree → Option Nat
  | .node (.operation 4 []) .nil => some 0
  | .node (.operation 5 []) (.cons 0 t .nil) =>
      match decodeDigitsTree t with
      | some (k + 1) => some (2 * (k + 1))
      | _ => none
  | .node (.operation 6 []) (.cons 0 t .nil) =>
      (decodeDigitsTree t).map fun k => 2 * k + 1
  | _ => none

/-- Decode a canonical `Cmp` tree (`cLt` / `cEq` / `cGt`). -/
def decodeCmpTree : Tree → Option Ordering
  | .node (.operation 7 []) .nil => some .lt
  | .node (.operation 8 []) .nil => some .eq
  | .node (.operation 9 []) .nil => some .gt
  | _ => none

/-- Decode a canonical `Z` tree into `ℤ`, rejecting `zPos Zero`, `zNeg Zero`, and non-canonical digits. -/
def decodeZTree : Tree → Option Int
  | .node (.operation 10 []) .nil => some 0
  | .node (.operation 11 []) (.cons 0 t .nil) =>
      match decodeDigitsTree t with
      | some (k + 1) => some (k + 1 : Int)
      | _ => none
  | .node (.operation 12 []) (.cons 0 t .nil) =>
      match decodeDigitsTree t with
      | some (k + 1) => some (-(k + 1 : Int))
      | _ => none
  | _ => none

/-- Decode a canonical `ZOpt` tree into `Option ℤ`. -/
def decodeZOptTree : Tree → Option (Option Int)
  | .node (.operation 13 []) .nil => some none
  | .node (.operation 14 []) (.cons 0 t .nil) => (decodeZTree t).map some
  | _ => none

/-- Decode a `Byte` tree into `UInt8`. -/
def decodeByteTree : Tree → Option UInt8
  | .node (.operation 15 [])
      (.cons 0 t7 (.cons 0 t6 (.cons 0 t5 (.cons 0 t4
        (.cons 0 t3 (.cons 0 t2 (.cons 0 t1 (.cons 0 t0 .nil)))))))) => do
      let b7 ← decodeBitTree t7
      let b6 ← decodeBitTree t6
      let b5 ← decodeBitTree t5
      let b4 ← decodeBitTree t4
      let b3 ← decodeBitTree t3
      let b2 ← decodeBitTree t2
      let b1 ← decodeBitTree t1
      let b0 ← decodeBitTree t0
      pure (bitsToUInt8 b7 b6 b5 b4 b3 b2 b1 b0)
  | _ => none

/-- Decode a `Text` tree into `List UInt8`. -/
def decodeTextTree : Tree → Option (List UInt8)
  | .node (.operation 16 []) .nil => some []
  | .node (.operation 17 []) (.cons 0 c (.cons 0 rest .nil)) => do
      let u ← decodeByteTree c
      let us ← decodeTextTree rest
      pure (u :: us)
  | _ => none

variable {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
  {Γ : List (Ty H V)}

theorem decodeBoolTree_encode (b : Bool) :
    decodeBoolTree ((coding numbers X M).tree (boolTerm b : T B Γ boolTy)) = some b := by
  cases b <;> rfl

theorem decodeBoolTree_eq_some_iff (t : T B Γ boolTy) (b : Bool) :
    decodeBoolTree ((coding numbers X M).tree t) = some b ↔ t = boolTerm b := by
  constructor
  · intro h
    refine (coding numbers X M).tree_injective ?_
    unfold decodeBoolTree at h
    split at h
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next => cases h
  · rintro rfl; exact decodeBoolTree_encode X M b

theorem decodeBitTree_encode (b : Bool) :
    decodeBitTree ((coding numbers X M).tree (bitTerm b : T B Γ bitTy)) = some b := by
  cases b <;> rfl

theorem decodeBitTree_eq_some_iff (t : T B Γ bitTy) (b : Bool) :
    decodeBitTree ((coding numbers X M).tree t) = some b ↔ t = bitTerm b := by
  constructor
  · intro h
    refine (coding numbers X M).tree_injective ?_
    unfold decodeBitTree at h
    split at h
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next => cases h
  · rintro rfl; exact decodeBitTree_encode X M b

theorem decodeCmpTree_encode (o : Ordering) :
    decodeCmpTree ((coding numbers X M).tree (cmpTerm o : T B Γ cmpTy)) = some o := by
  cases o <;> rfl

theorem decodeCmpTree_eq_some_iff (t : T B Γ cmpTy) (o : Ordering) :
    decodeCmpTree ((coding numbers X M).tree t) = some o ↔ t = cmpTerm o := by
  constructor
  · intro h
    refine (coding numbers X M).tree_injective ?_
    unfold decodeCmpTree at h
    split at h
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next => cases h
  · rintro rfl; exact decodeCmpTree_encode X M o

theorem decodeDigitsTree_encode (n : Nat) :
    decodeDigitsTree ((coding numbers X M).tree (numeral n : T B Γ digitsTy)) = some n := by
  induction n using Digits.cases_digits with
  | zero => rw [numeral_zero]; rfl
  | even k hk ih =>
      rw [numeral_even hk]
      change (match decodeDigitsTree ((coding numbers X M).tree (numeral k : T B Γ digitsTy)) with
        | some (m + 1) => some (2 * (m + 1)) | _ => none) = some (2 * k)
      rw [ih]
      cases k with
      | zero => exact (hk rfl).elim
      | succ m => rfl
  | odd k ih =>
      rw [numeral_odd]
      change (decodeDigitsTree ((coding numbers X M).tree (numeral k : T B Γ digitsTy))).map
        (fun m => 2 * m + 1) = some (2 * k + 1)
      rw [ih]; rfl

theorem decodeDigitsTree_eq_some_tree {tr : Tree} {n : Nat} (h : decodeDigitsTree tr = some n) :
    tr = (coding numbers X M).tree (numeral n : T B Γ digitsTy) := by
  induction h_sz : sizeOf tr using Nat.strong_induction_on generalizing tr n with
  | _ sz ih =>
      unfold decodeDigitsTree at h
      split at h
      · obtain rfl := Option.some.inj h
        rw [numeral_zero]; rfl
      · rename_i t
        cases ht : decodeDigitsTree t with
        | none => rw [ht] at h; cases h
        | some k =>
            cases k with
            | zero => rw [ht] at h; cases h
            | succ m =>
                rw [ht] at h
                obtain rfl := Option.some.inj h
                have hlt : sizeOf t < sz := by
                  subst h_sz
                  rw [SignatureIndexedABT.Term.node.sizeOf_spec,
                      SignatureIndexedABT.Fields.cons.sizeOf_spec]
                  omega
                have hteq := ih (sizeOf t) hlt ht rfl
                rw [numeral_even (Nat.succ_ne_zero m)]
                change SignatureIndexedABT.Term.node (.operation 5 []) (.cons 0 t .nil) =
                  SignatureIndexedABT.Term.node (.operation 5 [])
                    (.cons 0 ((coding numbers X M).tree (numeral (m + 1) : T B Γ digitsTy)) .nil)
                rw [hteq]
      · rename_i t
        obtain ⟨k, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hlt : sizeOf t < sz := by
          subst h_sz
          rw [SignatureIndexedABT.Term.node.sizeOf_spec,
              SignatureIndexedABT.Fields.cons.sizeOf_spec]
          omega
        have hteq := ih (sizeOf t) hlt ht rfl
        rw [numeral_odd]
        change SignatureIndexedABT.Term.node (.operation 6 []) (.cons 0 t .nil) =
          SignatureIndexedABT.Term.node (.operation 6 [])
            (.cons 0 ((coding numbers X M).tree (numeral k : T B Γ digitsTy)) .nil)
        rw [hteq]
      · cases h

/-- Exact canonical round-trip for `Digits`: a term decodes to `n` iff it is `numeral n`. -/
theorem decodeDigitsTree_eq_some_iff (t : T B Γ digitsTy) (n : Nat) :
    decodeDigitsTree ((coding numbers X M).tree t) = some n ↔ t = numeral n :=
  ⟨fun h => (coding numbers X M).tree_injective (decodeDigitsTree_eq_some_tree X M h),
   fun h => h ▸ decodeDigitsTree_encode X M n⟩

/-- Non-canonical `Even Zero` is rejected by `decodeDigitsTree`. -/
theorem decodeDigitsTree_even_zero :
    decodeDigitsTree ((coding numbers X M).tree (evenTerm zeroTerm : T B Γ digitsTy)) = none := rfl

theorem decodeZTree_encode (z : Int) :
    decodeZTree ((coding numbers X M).tree (encodeZ z : T B Γ zTy)) = some z := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
          change (match decodeDigitsTree ((coding numbers X M).tree (numeral (k + 1) : T B Γ digitsTy)) with
            | some (m + 1) => some (m + 1 : Int) | _ => none) = some (Int.ofNat (k + 1))
          rw [decodeDigitsTree_encode]
          rfl
  | negSucc k =>
      change (match decodeDigitsTree ((coding numbers X M).tree (numeral (k + 1) : T B Γ digitsTy)) with
        | some (m + 1) => some (-(m + 1 : Int)) | _ => none) = some (Int.negSucc k)
      rw [decodeDigitsTree_encode]
      rfl

theorem decodeZTree_eq_some_tree {tr : Tree} {z : Int} (h : decodeZTree tr = some z) :
    tr = (coding numbers X M).tree (encodeZ z : T B Γ zTy) := by
  unfold decodeZTree at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · rename_i t
    cases ht : decodeDigitsTree t with
    | none => rw [ht] at h; cases h
    | some k =>
        cases k with
        | zero => rw [ht] at h; cases h
        | succ m =>
            rw [ht] at h
            obtain rfl := Option.some.inj h
            have hteq := decodeDigitsTree_eq_some_tree (Γ := Γ) X M ht
            change SignatureIndexedABT.Term.node (.operation 11 []) (.cons 0 t .nil) =
              SignatureIndexedABT.Term.node (.operation 11 [])
                (.cons 0 ((coding numbers X M).tree (numeral (m + 1) : T B Γ digitsTy)) .nil)
            rw [hteq]
  · rename_i t
    cases ht : decodeDigitsTree t with
    | none => rw [ht] at h; cases h
    | some k =>
        cases k with
        | zero => rw [ht] at h; cases h
        | succ m =>
            rw [ht] at h
            obtain rfl := Option.some.inj h
            have hteq := decodeDigitsTree_eq_some_tree (Γ := Γ) X M ht
            change SignatureIndexedABT.Term.node (.operation 12 []) (.cons 0 t .nil) =
              SignatureIndexedABT.Term.node (.operation 12 [])
                (.cons 0 ((coding numbers X M).tree (numeral (m + 1) : T B Γ digitsTy)) .nil)
            rw [hteq]
  · cases h

/-- Exact canonical round-trip for `Z`: a term decodes to `z` iff it is `encodeZ z`. -/
theorem decodeZTree_eq_some_iff (t : T B Γ zTy) (z : Int) :
    decodeZTree ((coding numbers X M).tree t) = some z ↔ t = encodeZ z :=
  ⟨fun h => (coding numbers X M).tree_injective (decodeZTree_eq_some_tree X M h),
   fun h => h ▸ decodeZTree_encode X M z⟩

/-- Non-canonical `zPos Zero` and `zNeg Zero` are rejected by `decodeZTree`. -/
theorem decodeZTree_noncanonical :
    decodeZTree ((coding numbers X M).tree (zPosTerm zeroTerm : T B Γ zTy)) = none ∧
    decodeZTree ((coding numbers X M).tree (zNegTerm zeroTerm : T B Γ zTy)) = none :=
  ⟨rfl, rfl⟩

theorem decodeZOptTree_encode (o : Option Int) :
    decodeZOptTree ((coding numbers X M).tree (encodeZOpt o : T B Γ zOptTy)) = some o := by
  cases o with
  | none => rfl
  | some z =>
      change (decodeZTree ((coding numbers X M).tree (encodeZ z : T B Γ zTy))).map some = some (some z)
      rw [decodeZTree_encode]; rfl

/-- Exact canonical round-trip for `ZOpt`. -/
theorem decodeZOptTree_eq_some_iff (t : T B Γ zOptTy) (o : Option Int) :
    decodeZOptTree ((coding numbers X M).tree t) = some o ↔ t = encodeZOpt o := by
  constructor
  · intro h
    refine (coding numbers X M).tree_injective ?_
    unfold decodeZOptTree at h
    split at h
    next heq => rw [heq, ← Option.some.inj h]; rfl
    next tr heq =>
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      have hteq := decodeZTree_eq_some_tree (Γ := Γ) X M hz
      rw [heq, hteq]; rfl
    next => cases h
  · rintro rfl; exact decodeZOptTree_encode X M o

theorem decodeByteTree_encode (u : UInt8) :
    decodeByteTree ((coding numbers X M).tree (encodeByte u : T B Γ byteTy)) = some u := by
  unfold encodeByte decodeByteTree
  change (do
    let b7 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 7) : T B Γ bitTy))
    let b6 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 6) : T B Γ bitTy))
    let b5 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 5) : T B Γ bitTy))
    let b4 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 4) : T B Γ bitTy))
    let b3 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 3) : T B Γ bitTy))
    let b2 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 2) : T B Γ bitTy))
    let b1 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 1) : T B Γ bitTy))
    let b0 ← decodeBitTree ((coding numbers X M).tree (bitTerm (u.toNat.testBit 0) : T B Γ bitTy))
    pure (bitsToUInt8 b7 b6 b5 b4 b3 b2 b1 b0)) = some u
  simp only [decodeBitTree_encode, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact congrArg some (bitsToUInt8_testBit u)

theorem bitsToUInt8_testBit_of_bits (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) :
    let u := bitsToUInt8 b7 b6 b5 b4 b3 b2 b1 b0
    u.toNat.testBit 7 = b7 ∧ u.toNat.testBit 6 = b6 ∧ u.toNat.testBit 5 = b5 ∧
    u.toNat.testBit 4 = b4 ∧ u.toNat.testBit 3 = b3 ∧ u.toNat.testBit 2 = b2 ∧
    u.toNat.testBit 1 = b1 ∧ u.toNat.testBit 0 = b0 := by
  have hb (b : Bool) : b.toNat < 2 := by cases b <;> decide
  have h7 := hb b7; have h6 := hb b6; have h5 := hb b5; have h4 := hb b4
  have h3 := hb b3; have h2 := hb b2; have h1 := hb b1; have h0 := hb b0
  have hu : (bitsToUInt8 b7 b6 b5 b4 b3 b2 b1 b0).toNat =
      b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 +
      b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 + b0.toNat := by
    unfold bitsToUInt8
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have htb (k : Nat) (b : Bool)
      (h : ((bitsToUInt8 b7 b6 b5 b4 b3 b2 b1 b0).toNat / 2 ^ k) % 2 = b.toNat) :
      (bitsToUInt8 b7 b6 b5 b4 b3 b2 b1 b0).toNat.testBit k = b := by
    rw [Nat.testBit_eq_decide_div_mod_eq, h]
    cases b <;> decide
  exact ⟨htb 7 b7 (by rw [hu]; omega), htb 6 b6 (by rw [hu]; omega),
         htb 5 b5 (by rw [hu]; omega), htb 4 b4 (by rw [hu]; omega),
         htb 3 b3 (by rw [hu]; omega), htb 2 b2 (by rw [hu]; omega),
         htb 1 b1 (by rw [hu]; omega), htb 0 b0 (by rw [hu]; omega)⟩

theorem decodeBitTree_eq_some_tree {tr : Tree} {b : Bool} (h : decodeBitTree tr = some b) :
    tr = (coding numbers X M).tree (bitTerm b : T B Γ bitTy) := by
  unfold decodeBitTree at h
  split at h
  next => rw [← Option.some.inj h]; rfl
  next => rw [← Option.some.inj h]; rfl
  next => cases h

theorem decodeByteTree_eq_some_tree {tr : Tree} {u : UInt8} (h : decodeByteTree tr = some u) :
    tr = (coding numbers X M).tree (encodeByte u : T B Γ byteTy) := by
  unfold decodeByteTree at h
  split at h
  · rename_i t7 t6 t5 t4 t3 t2 t1 t0
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b7, h7, b6, h6, b5, h5, b4, h4, b3, h3, b2, h2, b1, h1, b0, h0, rfl⟩ := h
    have ⟨e7, e6, e5, e4, e3, e2, e1, e0⟩ := bitsToUInt8_testBit_of_bits b7 b6 b5 b4 b3 b2 b1 b0
    have k7 := decodeBitTree_eq_some_tree (Γ := Γ) X M h7
    have k6 := decodeBitTree_eq_some_tree (Γ := Γ) X M h6
    have k5 := decodeBitTree_eq_some_tree (Γ := Γ) X M h5
    have k4 := decodeBitTree_eq_some_tree (Γ := Γ) X M h4
    have k3 := decodeBitTree_eq_some_tree (Γ := Γ) X M h3
    have k2 := decodeBitTree_eq_some_tree (Γ := Γ) X M h2
    have k1 := decodeBitTree_eq_some_tree (Γ := Γ) X M h1
    have k0 := decodeBitTree_eq_some_tree (Γ := Γ) X M h0
    unfold encodeByte
    rw [e7, e6, e5, e4, e3, e2, e1, e0]
    change SignatureIndexedABT.Term.node (.operation 15 [])
        (.cons 0 t7 (.cons 0 t6 (.cons 0 t5 (.cons 0 t4
          (.cons 0 t3 (.cons 0 t2 (.cons 0 t1 (.cons 0 t0 .nil)))))))) =
      SignatureIndexedABT.Term.node (.operation 15 [])
        (.cons 0 ((coding numbers X M).tree (bitTerm b7 : T B Γ bitTy))
        (.cons 0 ((coding numbers X M).tree (bitTerm b6 : T B Γ bitTy))
        (.cons 0 ((coding numbers X M).tree (bitTerm b5 : T B Γ bitTy))
        (.cons 0 ((coding numbers X M).tree (bitTerm b4 : T B Γ bitTy))
        (.cons 0 ((coding numbers X M).tree (bitTerm b3 : T B Γ bitTy))
        (.cons 0 ((coding numbers X M).tree (bitTerm b2 : T B Γ bitTy))
        (.cons 0 ((coding numbers X M).tree (bitTerm b1 : T B Γ bitTy))
        (.cons 0 ((coding numbers X M).tree (bitTerm b0 : T B Γ bitTy)) .nil))))))))
    rw [k7, k6, k5, k4, k3, k2, k1, k0]
  · cases h

/-- Exact canonical round-trip for `Byte ↔ UInt8`. -/
theorem decodeByteTree_eq_some_iff (t : T B Γ byteTy) (u : UInt8) :
    decodeByteTree ((coding numbers X M).tree t) = some u ↔ t = encodeByte u :=
  ⟨fun h => (coding numbers X M).tree_injective (decodeByteTree_eq_some_tree X M h),
   fun h => h ▸ decodeByteTree_encode X M u⟩

theorem decodeTextTree_encode (s : List UInt8) :
    decodeTextTree ((coding numbers X M).tree (encodeText s : T B Γ textTy)) = some s := by
  induction s with
  | nil => rfl
  | cons u us ih =>
      change (do
        let v ← decodeByteTree ((coding numbers X M).tree (encodeByte u : T B Γ byteTy))
        let vs ← decodeTextTree ((coding numbers X M).tree (encodeText us : T B Γ textTy))
        pure (v :: vs)) = some (u :: us)
      rw [decodeByteTree_encode, ih]
      rfl

theorem decodeTextTree_eq_some_tree {tr : Tree} {s : List UInt8} (h : decodeTextTree tr = some s) :
    tr = (coding numbers X M).tree (encodeText s : T B Γ textTy) := by
  induction h_sz : sizeOf tr using Nat.strong_induction_on generalizing tr s with
  | _ sz ih =>
      unfold decodeTextTree at h
      split at h
      · obtain rfl := Option.some.inj h; rfl
      · rename_i c rest
        simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨u, hu, us, hus, rfl⟩ := h
        have hlt : sizeOf rest < sz := by
          subst h_sz
          rw [SignatureIndexedABT.Term.node.sizeOf_spec,
              SignatureIndexedABT.Fields.cons.sizeOf_spec,
              SignatureIndexedABT.Fields.cons.sizeOf_spec]
          omega
        have hc := decodeByteTree_eq_some_tree (Γ := Γ) X M hu
        have hr := ih (sizeOf rest) hlt hus rfl
        change SignatureIndexedABT.Term.node (.operation 17 []) (.cons 0 c (.cons 0 rest .nil)) =
          SignatureIndexedABT.Term.node (.operation 17 [])
            (.cons 0 ((coding numbers X M).tree (encodeByte u : T B Γ byteTy))
            (.cons 0 ((coding numbers X M).tree (encodeText us : T B Γ textTy)) .nil))
        rw [hc, hr]
      · cases h

/-- Exact canonical round-trip for `Text ↔ List UInt8`. -/
theorem decodeTextTree_eq_some_iff (t : T B Γ textTy) (s : List UInt8) :
    decodeTextTree ((coding numbers X M).tree t) = some s ↔ t = encodeText s :=
  ⟨fun h => (coding numbers X M).tree_injective (decodeTextTree_eq_some_tree X M h),
   fun h => h ▸ decodeTextTree_encode X M s⟩

end Decoders

/-! ## Pure Arithmetic & Two's-Complement Lemmas -/

/-- The 3-bit truth-table bitwise operation on `ℕ` computed by `digitwise(i, j, k, a, b)`. -/
def digitwiseOp (i j k : Bool) (m n : Nat) : Nat :=
  (Operation.digitwise i j k).apply m n

theorem digitwiseOp_and (m n : Nat) : digitwiseOp false false true m n = m &&& n := by
  apply Nat.eq_of_testBit_eq
  intro idx
  rw [digitwiseOp, Operation.apply, Nat.testBit_bitwise (by decide), Nat.testBit_and]
  cases m.testBit idx <;> cases n.testBit idx <;> rfl

theorem digitwiseOp_or (m n : Nat) : digitwiseOp true true true m n = m ||| n := by
  apply Nat.eq_of_testBit_eq
  intro idx
  rw [digitwiseOp, Operation.apply, Nat.testBit_bitwise (by decide), Nat.testBit_or]
  cases m.testBit idx <;> cases n.testBit idx <;> rfl

theorem digitwiseOp_xor (m n : Nat) : digitwiseOp true true false m n = m ^^^ n := by
  apply Nat.eq_of_testBit_eq
  intro idx
  rw [digitwiseOp, Operation.apply, Nat.testBit_bitwise (by decide), Nat.testBit_xor]
  cases m.testBit idx <;> cases n.testBit idx <;> rfl

theorem digitwiseOp_ldiff_left (m n : Nat) : digitwiseOp false true false m n = Nat.ldiff m n := by
  apply Nat.eq_of_testBit_eq
  intro idx
  rw [digitwiseOp, Operation.apply, Nat.testBit_bitwise (by decide), Nat.testBit_ldiff]
  cases m.testBit idx <;> cases n.testBit idx <;> rfl

theorem digitwiseOp_ldiff_right (m n : Nat) : digitwiseOp true false false m n = Nat.ldiff n m := by
  apply Nat.eq_of_testBit_eq
  intro idx
  rw [digitwiseOp, Operation.apply, Nat.testBit_bitwise (by decide), Nat.testBit_ldiff]
  cases m.testBit idx <;> cases n.testBit idx <;> rfl

theorem compare_even_even (a b : Nat) : compare (2 * a) (2 * b) = compare a b := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have : 2 * a < 2 * b := by omega
    simp [h1, this]
  · by_cases h2 : a = b
    · subst h2; simp
    · have : ¬(2 * a < 2 * b) ∧ ¬(2 * a = 2 * b) := by omega
      simp [h1, h2, this.1, this.2]

theorem compare_odd_odd (a b : Nat) : compare (2 * a + 1) (2 * b + 1) = compare a b := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have : 2 * a + 1 < 2 * b + 1 := by omega
    simp [h1, this]
  · by_cases h2 : a = b
    · subst h2; simp
    · have : ¬(2 * a + 1 < 2 * b + 1) := by omega
      simp [h1, h2, this]

theorem compare_even_odd (a b : Nat) : compare (2 * a) (2 * b + 1) = (compare a b).then .lt := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have : 2 * a < 2 * b + 1 := by omega
    simp [h1, this, Ordering.then]
  · by_cases h2 : a = b
    · subst h2; simp [Ordering.then]
    · have : ¬(2 * a < 2 * b + 1) ∧ ¬(2 * a = 2 * b + 1) := by omega
      simp [h1, h2, this.1, this.2, Ordering.then]

theorem compare_odd_even (a b : Nat) : compare (2 * a + 1) (2 * b) = (compare a b).then .gt := by
  simp only [Ord.compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have : 2 * a + 1 < 2 * b := by omega
    simp [h1, this, Ordering.then]
  · by_cases h2 : a = b
    · subst h2; simp [Ordering.then]
    · have : ¬(2 * a + 1 < 2 * b) ∧ ¬(2 * a + 1 = 2 * b) := by omega
      simp [h1, h2, this.1, this.2, Ordering.then]

theorem nat_size_two_mul {k : Nat} (hk : k ≠ 0) : (2 * k).size = k.size + 1 := by
  rw [show 2 * k = Nat.bit false k by simp [Nat.bit_val]]
  exact Nat.size_bit (by simp [Nat.bit_val]; omega)

theorem nat_size_two_mul_add_one (k : Nat) : (2 * k + 1).size = k.size + 1 := by
  rw [show 2 * k + 1 = Nat.bit true k by simp [Nat.bit_val]]
  exact Nat.size_bit (by simp [Nat.bit_val])

theorem nat_size_eq_log2 (n : Nat) : n.size = if n = 0 then 0 else n.log2 + 1 := by
  induction n using Digits.cases_digits with
  | zero => simp
  | even k hk ih =>
      have h2k : 2 * k ≠ 0 := by omega
      rw [nat_size_two_mul hk, ih, ite_eq_right hk, ite_eq_right h2k, Nat.log2_two_mul hk]
  | odd k ih =>
      have h2k1 : 2 * k + 1 ≠ 0 := by omega
      rw [nat_size_two_mul_add_one k, ih, ite_eq_right h2k1]
      rcases eq_or_ne k 0 with rfl | hk
      · decide
      · rw [ite_eq_right hk, log2_odd hk]

theorem divMod_step_even {k n : Nat} (hn : n ≠ 0) :
    (2 * k) / n = 2 * (k / n) + (decide (n ≤ 2 * (k % n))).toNat ∧
    (2 * k) % n = if 2 * (k % n) < n then 2 * (k % n) else 2 * (k % n) - n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hmod : k % n < n := Nat.mod_lt k hpos
  have hdecomp : 2 * k = n * (2 * (k / n)) + 2 * (k % n) := by
    have := Nat.div_add_mod k n; nlinarith
  by_cases h : 2 * (k % n) < n
  · have hnot : ¬(n ≤ 2 * (k % n)) := by omega
    simp only [hnot, decide_false, Bool.toNat_false, Nat.add_zero, ite_eq_left h]
    exact ⟨by rw [hdecomp, Nat.mul_add_div hpos, Nat.div_eq_of_lt h, Nat.add_zero],
           by rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
  · have hle : n ≤ 2 * (k % n) := by omega
    have hlt : 2 * (k % n) - n < n := by omega
    have hsub : n + (2 * (k % n) - n) = 2 * (k % n) := by omega
    have hdecomp2 : 2 * k = n * (2 * (k / n) + 1) + (2 * (k % n) - n) := by
      have := Nat.div_add_mod k n; nlinarith
    simp only [hle, decide_true, Bool.toNat_true, ite_eq_right h]
    exact ⟨by rw [hdecomp2, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero],
           by rw [hdecomp2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

theorem divMod_step_odd {k n : Nat} (hn : n ≠ 0) :
    (2 * k + 1) / n = 2 * (k / n) + (decide (n ≤ 2 * (k % n) + 1)).toNat ∧
    (2 * k + 1) % n = if 2 * (k % n) + 1 < n then 2 * (k % n) + 1 else 2 * (k % n) + 1 - n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hmod : k % n < n := Nat.mod_lt k hpos
  by_cases h : 2 * (k % n) + 1 < n
  · have hnot : ¬(n ≤ 2 * (k % n) + 1) := by omega
    have hdecomp : 2 * k + 1 = n * (2 * (k / n)) + (2 * (k % n) + 1) := by
      have := Nat.div_add_mod k n; nlinarith
    simp only [hnot, decide_false, Bool.toNat_false, Nat.add_zero, ite_eq_left h]
    exact ⟨by rw [hdecomp, Nat.mul_add_div hpos, Nat.div_eq_of_lt h, Nat.add_zero],
           by rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
  · have hle : n ≤ 2 * (k % n) + 1 := by omega
    have hlt : 2 * (k % n) + 1 - n < n := by omega
    have hsub : n + (2 * (k % n) + 1 - n) = 2 * (k % n) + 1 := by omega
    have hdecomp2 : 2 * k + 1 = n * (2 * (k / n) + 1) + (2 * (k % n) + 1 - n) := by
      have := Nat.div_add_mod k n; nlinarith
    simp only [hle, decide_true, Bool.toNat_true, ite_eq_right h]
    exact ⟨by rw [hdecomp2, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero],
           by rw [hdecomp2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

theorem fmod_neg_pos {a b : Nat} (hb : b ≠ 0) :
    Int.fmod (-(a : Int)) (b : Int) = if a % b = 0 then 0 else ((b - a % b : Nat) : Int) := by
  have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have hcast : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
    exact_mod_cast (Nat.div_add_mod a b).symm
  rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]
  by_cases h0 : a % b = 0
  · simp only [h0, ite_true]
    have hdiv : -(a : Int) = (b : Int) * (-((a / b : Nat) : Int)) + 0 := by
      rw [h0] at hcast; simp only [Nat.cast_zero, add_zero] at hcast; rw [hcast]; ring
    rw [hdiv, Int.mul_add_emod_self_left]; rfl
  · simp only [h0, ite_false]
    have hsub : ((b - a % b : Nat) : Int) = (b : Int) - ((a % b : Nat) : Int) := by omega
    have hdecomp : -(a : Int) = (b : Int) * (-((a / b : Nat) : Int) - 1) + ((b - a % b : Nat) : Int) := by
      rw [hcast, hsub]; ring
    rw [hdecomp, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem fmod_pos_neg {a b : Nat} (hb : b ≠ 0) :
    Int.fmod (a : Int) (-(b : Int)) = if a % b = 0 then 0 else -((b - a % b : Nat) : Int) := by
  have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have hem : (a : Int) % (-(b : Int)) = ((a % b : Nat) : Int) := by
    rw [Int.emod_neg]; rfl
  rw [Int.fmod_eq_emod]
  have hneg : ¬((0 : Int) ≤ -(b : Int)) := by omega
  simp only [hneg, false_or, Int.dvd_iff_emod_eq_zero, hem]
  by_cases h0 : a % b = 0
  · simp [h0]
  · have h0' : ((a % b : Nat) : Int) ≠ 0 := by omega
    simp only [h0', ite_false, h0]
    omega

theorem fmod_neg_neg {a b : Nat} (hb : b ≠ 0) :
    Int.fmod (-(a : Int)) (-(b : Int)) = -((a % b : Nat) : Int) := by
  have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have hem : (-(a : Int)) % (-(b : Int)) = if a % b = 0 then 0 else ((b - a % b : Nat) : Int) := by
    rw [Int.emod_neg, ← Int.fmod_eq_emod_of_nonneg _ (by omega)]
    exact fmod_neg_pos hb
  rw [Int.fmod_eq_emod]
  have hneg : ¬((0 : Int) ≤ -(b : Int)) := by omega
  simp only [hneg, false_or, Int.dvd_iff_emod_eq_zero, hem]
  by_cases h0 : a % b = 0
  · simp [h0]
  · have hne : ((b - a % b : Nat) : Int) ≠ 0 := by omega
    simp only [h0, ite_false, hne]
    omega

theorem int_shiftRight_eq_fdiv (x : Int) (k : Nat) :
    x >>> (k : Int) = Int.fdiv x ((2 : Int) ^ k) := by
  rw [Int.shiftRight_natCast_right, Int.shiftRight_eq_div_pow, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
  push_cast
  rfl

theorem neg_natCast_eq_negSucc {m : Nat} (hm : m ≠ 0) : (-(m : Int)) = Int.negSucc (m - 1) := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ k => rfl

theorem int_dvd_nat_iff {a b : Nat} : (b : Int) ∣ (a : Int) ↔ a % b = 0 := by
  rw [Int.dvd_iff_emod_eq_zero]
  norm_cast

theorem int_ediv_pos_pos {a b : Nat} : (a : Int) / (b : Int) = ((a / b : Nat) : Int) := by
  exact_mod_cast (rfl : (a / b : Int) = (a / b : Int))

theorem int_ediv_neg_neg {a b : Nat} (h0 : a % b = 0) :
    (-(a : Int)) / (-(b : Int)) = ((a / b : Nat) : Int) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hcast : (a : Int) = (b : Int) * ((a / b : Nat) : Int) := by
      have := Nat.div_add_mod a b; rw [h0, Nat.add_zero] at this; exact_mod_cast this.symm
    have hmul : -(a : Int) = (-(b : Int)) * ((a / b : Nat) : Int) := by linarith
    rw [hmul, Int.mul_ediv_cancel_left _ (by omega)]

theorem int_ediv_pos_neg {a b : Nat} (h0 : a % b = 0) :
    (a : Int) / (-(b : Int)) = -((a / b : Nat) : Int) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hcast : (a : Int) = (b : Int) * ((a / b : Nat) : Int) := by
      have := Nat.div_add_mod a b; rw [h0, Nat.add_zero] at this; exact_mod_cast this.symm
    have hmul : (a : Int) = (-(b : Int)) * (-((a / b : Nat) : Int)) := by linarith
    rw [hmul, Int.mul_ediv_cancel_left _ (by omega)]

theorem int_ediv_neg_pos {a b : Nat} (h0 : a % b = 0) :
    (-(a : Int)) / (b : Int) = -((a / b : Nat) : Int) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hcast : (a : Int) = (b : Int) * ((a / b : Nat) : Int) := by
      have := Nat.div_add_mod a b; rw [h0, Nat.add_zero] at this; exact_mod_cast this.symm
    have hmul : -(a : Int) = (b : Int) * (-((a / b : Nat) : Int)) := by linarith
    rw [hmul, Int.mul_ediv_cancel_left _ (by omega)]

/-! ## Pure `Tree`-Level Canonical Terms & Semantic Soundness (`ValidSeq`) -/

section TreeModel

abbrev ttT : Tree := .node (.operation 0 []) .nil
abbrev ffT : Tree := .node (.operation 1 []) .nil
def boolT : Bool → Tree | true => ttT | false => ffT

abbrev offT : Tree := .node (.operation 2 []) .nil
abbrev onT : Tree := .node (.operation 3 []) .nil
def bitT : Bool → Tree | false => offT | true => onT

abbrev zeroT : Tree := .node (.operation 4 []) .nil
abbrev evenT (t : Tree) : Tree := .node (.operation 5 []) (.cons 0 t .nil)
abbrev oddT (t : Tree) : Tree := .node (.operation 6 []) (.cons 0 t .nil)

def renderDigitsT : Digits Empty → Tree
  | .other e => e.elim
  | .zero => zeroT
  | .even n => evenT (renderDigitsT n)
  | .odd n => oddT (renderDigitsT n)

def numeralT (n : Nat) : Tree := renderDigitsT (Digits.number n : Digits Empty)

abbrev cLtT : Tree := .node (.operation 7 []) .nil
abbrev cEqT : Tree := .node (.operation 8 []) .nil
abbrev cGtT : Tree := .node (.operation 9 []) .nil
def cmpT : Ordering → Tree | .lt => cLtT | .eq => cEqT | .gt => cGtT

abbrev zZeroT : Tree := .node (.operation 10 []) .nil
abbrev zPosT (d : Tree) : Tree := .node (.operation 11 []) (.cons 0 d .nil)
abbrev zNegT (d : Tree) : Tree := .node (.operation 12 []) (.cons 0 d .nil)

def encodeZT : Int → Tree
  | .ofNat 0 => zZeroT
  | .ofNat (n + 1) => zPosT (numeralT (n + 1))
  | .negSucc n => zNegT (numeralT (n + 1))

abbrev zNoneT : Tree := .node (.operation 13 []) .nil
abbrev zSomeT (z : Tree) : Tree := .node (.operation 14 []) (.cons 0 z .nil)

def encodeZOptT : Option Int → Tree
  | none => zNoneT
  | some z => zSomeT (encodeZT z)

abbrev byteT (b7 b6 b5 b4 b3 b2 b1 b0 : Tree) : Tree :=
  .node (.operation 15 [])
    (.cons 0 b7 (.cons 0 b6 (.cons 0 b5 (.cons 0 b4
      (.cons 0 b3 (.cons 0 b2 (.cons 0 b1 (.cons 0 b0 .nil))))))))

def encodeByteT (u : UInt8) : Tree :=
  byteT (bitT (u.toNat.testBit 7)) (bitT (u.toNat.testBit 6))
        (bitT (u.toNat.testBit 5)) (bitT (u.toNat.testBit 4))
        (bitT (u.toNat.testBit 3)) (bitT (u.toNat.testBit 2))
        (bitT (u.toNat.testBit 1)) (bitT (u.toNat.testBit 0))

abbrev tNilT : Tree := .node (.operation 16 []) .nil
abbrev tConsT (c rest : Tree) : Tree := .node (.operation 17 []) (.cons 0 c (.cons 0 rest .nil))

def encodeTextT : List UInt8 → Tree
  | [] => tNilT
  | u :: rest => tConsT (encodeByteT u) (encodeTextT rest)

theorem numeralT_zero : numeralT 0 = zeroT := by simp [numeralT, Digits.number_zero, renderDigitsT]
theorem numeralT_odd (n : Nat) : numeralT (2 * n + 1) = oddT (numeralT n) := by
  simp [numeralT, Digits.number_odd, renderDigitsT]
theorem numeralT_even {n : Nat} (hn : n ≠ 0) : numeralT (2 * n) = evenT (numeralT n) := by
  simp [numeralT, Digits.number_even hn, renderDigitsT]
theorem numeralT_one : numeralT 1 = oddT zeroT := by simpa [numeralT_zero] using numeralT_odd 0

theorem encodeZT_zero : encodeZT 0 = zZeroT := rfl
theorem encodeZT_natCast_pos {n : Nat} (hn : n ≠ 0) : encodeZT (n : Int) = zPosT (numeralT n) := by
  cases n with | zero => exact (hn rfl).elim | succ _ => rfl
theorem encodeZT_neg_natCast_pos {n : Nat} (hn : n ≠ 0) : encodeZT (-(n : Int)) = zNegT (numeralT n) := by
  cases n with | zero => exact (hn rfl).elim | succ _ => rfl

theorem bitT_eq_offT_iff {b : Bool} : bitT b = offT ↔ b = false := by cases b <;> decide
theorem bitT_eq_onT_iff {b : Bool} : bitT b = onT ↔ b = true := by cases b <;> decide
theorem cmpT_eq_lt_iff {o : Ordering} : cmpT o = cLtT ↔ o = .lt := by cases o <;> decide
theorem cmpT_eq_eq_iff {o : Ordering} : cmpT o = cEqT ↔ o = .eq := by cases o <;> decide
theorem cmpT_eq_gt_iff {o : Ordering} : cmpT o = cGtT ↔ o = .gt := by cases o <;> decide

theorem numeralT_eq_zeroT_iff {n : Nat} : numeralT n = zeroT ↔ n = 0 := by
  constructor
  · intro h
    induction n using Digits.cases_digits with
    | zero => rfl
    | even k hk _ => rw [numeralT_even hk] at h; cases h
    | odd k _ => rw [numeralT_odd] at h; cases h
  · rintro rfl; exact numeralT_zero

theorem numeralT_eq_evenT_iff {n : Nat} {a : Tree} :
    numeralT n = evenT a ↔ ∃ k, k ≠ 0 ∧ n = 2 * k ∧ a = numeralT k := by
  constructor
  · intro h
    induction n using Digits.cases_digits with
    | zero => rw [numeralT_zero] at h; cases h
    | even k hk _ => rw [numeralT_even hk] at h; cases h; exact ⟨k, hk, rfl, rfl⟩
    | odd k _ => rw [numeralT_odd] at h; cases h
  · rintro ⟨k, hk, rfl, rfl⟩; exact numeralT_even hk

theorem numeralT_eq_oddT_iff {n : Nat} {a : Tree} :
    numeralT n = oddT a ↔ ∃ k, n = 2 * k + 1 ∧ a = numeralT k := by
  constructor
  · intro h
    induction n using Digits.cases_digits with
    | zero => rw [numeralT_zero] at h; cases h
    | even k hk _ => rw [numeralT_even hk] at h; cases h
    | odd k _ => rw [numeralT_odd] at h; cases h; exact ⟨k, rfl, rfl⟩
  · rintro ⟨k, rfl, rfl⟩; exact numeralT_odd k

theorem encodeZT_eq_zZeroT_iff {z : Int} : encodeZT z = zZeroT ↔ z = 0 := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => simp [encodeZT]
      | succ k =>
          simp only [encodeZT, Int.ofNat_eq_natCast]
          constructor
          · intro h; cases h
          · intro h; omega
  | negSucc k =>
      simp only [encodeZT, Int.negSucc_eq]
      constructor
      · intro h; cases h
      · intro h; omega

theorem encodeZT_eq_zPosT_iff {z : Int} {d : Tree} :
    encodeZT z = zPosT d ↔ ∃ n : Nat, n ≠ 0 ∧ z = (n : Int) ∧ d = numeralT n := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          constructor
          · intro h; cases h
          · rintro ⟨_, hk, h0, _⟩; simp only [Int.ofNat_eq_natCast] at h0; omega
      | succ k =>
          constructor
          · intro h; cases h; exact ⟨k + 1, Nat.succ_ne_zero k, rfl, rfl⟩
          · rintro ⟨m, _, hEq, rfl⟩
            simp only [Int.ofNat_eq_natCast] at hEq
            have : m = k + 1 := by omega
            subst this; rfl
  | negSucc k =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, hEq, _⟩; simp only [Int.negSucc_eq] at hEq; omega

theorem encodeZT_eq_zNegT_iff {z : Int} {d : Tree} :
    encodeZT z = zNegT d ↔ ∃ n : Nat, n ≠ 0 ∧ z = -(n : Int) ∧ d = numeralT n := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          constructor
          · intro h; cases h
          · rintro ⟨_, hk, h0, _⟩; simp only [Int.ofNat_eq_natCast] at h0; omega
      | succ k =>
          constructor
          · intro h; cases h
          · rintro ⟨_, _, hEq, _⟩; simp only [Int.ofNat_eq_natCast] at hEq; omega
  | negSucc k =>
      constructor
      · intro h; cases h; exact ⟨k + 1, Nat.succ_ne_zero k, rfl, rfl⟩
      · rintro ⟨m, _, hEq, rfl⟩
        simp only [Int.negSucc_eq] at hEq
        have : m = k + 1 := by omega
        subst this; rfl

theorem encodeTextT_eq_tNilT_iff {s : List UInt8} : encodeTextT s = tNilT ↔ s = [] := by
  cases s with
  | nil => simp [encodeTextT]
  | cons _ _ =>
      constructor
      · intro h; cases h
      · intro h; cases h

theorem encodeTextT_eq_tConsT_iff {s : List UInt8} {c r : Tree} :
    encodeTextT s = tConsT c r ↔ ∃ u us, s = u :: us ∧ c = encodeByteT u ∧ r = encodeTextT us := by
  cases s with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, h, _⟩; cases h
  | cons u us =>
      constructor
      · intro h; cases h; exact ⟨u, us, rfl, rfl, rfl⟩
      · rintro ⟨_, _, h, rfl, rfl⟩; cases h; rfl

/-! ### Agreement between typed term coding and pure `Tree` encoders -/

section TreeCoding
variable {V : Type} {B : Frame (Constructor.signature Terms V)} (X : Places V) (M : Places B.Names)
  {Γ : List (Ty H V)}

theorem tree_boolTerm (b : Bool) : (coding numbers X M).tree (boolTerm b : T B Γ boolTy) = boolT b := by
  cases b <;> rfl

theorem tree_bitTerm (b : Bool) : (coding numbers X M).tree (bitTerm b : T B Γ bitTy) = bitT b := by
  cases b <;> rfl

theorem tree_cmpTerm (o : Ordering) : (coding numbers X M).tree (cmpTerm o : T B Γ cmpTy) = cmpT o := by
  cases o <;> rfl

theorem tree_numeral (n : Nat) : (coding numbers X M).tree (numeral n : T B Γ digitsTy) = numeralT n := by
  induction n using Digits.cases_digits with
  | zero => rw [numeral_zero, numeralT_zero]; rfl
  | even k hk ih =>
      rw [numeral_even hk, numeralT_even hk]
      exact congrArg evenT ih
  | odd k ih =>
      rw [numeral_odd, numeralT_odd]
      exact congrArg oddT ih

theorem tree_encodeZ (z : Int) : (coding numbers X M).tree (encodeZ z : T B Γ zTy) = encodeZT z := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ k => exact congrArg zPosT (tree_numeral X M (k + 1))
  | negSucc k => exact congrArg zNegT (tree_numeral X M (k + 1))

theorem tree_encodeZOpt (o : Option Int) : (coding numbers X M).tree (encodeZOpt o : T B Γ zOptTy) = encodeZOptT o := by
  cases o with
  | none => rfl
  | some z => exact congrArg zSomeT (tree_encodeZ X M z)

theorem tree_encodeByte (u : UInt8) : (coding numbers X M).tree (encodeByte u : T B Γ byteTy) = encodeByteT u := by
  unfold encodeByte encodeByteT
  change byteT
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 7) : T B Γ bitTy))
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 6) : T B Γ bitTy))
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 5) : T B Γ bitTy))
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 4) : T B Γ bitTy))
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 3) : T B Γ bitTy))
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 2) : T B Γ bitTy))
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 1) : T B Γ bitTy))
    ((coding numbers X M).tree (bitTerm (u.toNat.testBit 0) : T B Γ bitTy)) = _
  simp only [tree_bitTerm]

theorem tree_encodeText (s : List UInt8) : (coding numbers X M).tree (encodeText s : T B Γ textTy) = encodeTextT s := by
  induction s with
  | nil => rfl
  | cons u us ih =>
      change tConsT ((coding numbers X M).tree (encodeByte u : T B Γ byteTy))
        ((coding numbers X M).tree (encodeText us : T B Γ textTy)) = tConsT (encodeByteT u) (encodeTextT us)
      rw [tree_encodeByte, ih]

end TreeCoding

/-! ### Exact mathematical semantics on `Tree` (`HoldsTree`, `ValidSeq`) -/

/-- Whether a judgment tree is one of the 43 declared `BinArithText` judgments or an apartness claim (`46`). -/
def RelevantTree : Tree → Prop
  | .node (.judgment i _) _ => i < 43 ∨ i = 46
  | _ => False

/-- Per-judgment semantic specification for the 43 declared judgments, dispatched via balanced
binary branching so kernel reduction is O(log 43) with zero flat matcher blowup. -/
def HoldsDecl (i : Nat) (args : Fields HeadCode) : Prop :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i = 0 then match args with | .cons 0 a (.cons 0 b .nil) => ∀ m, a = numeralT m → b = numeralT (m + 1) | _ => True
        else if i = 1 then match args with | .cons 0 a (.cons 0 b .nil) => ∀ m, a = numeralT m → m ≠ 0 ∧ b = numeralT (m - 1) | _ => True
        else if i = 2 then match args with | .cons 0 a (.cons 0 b .nil) => ∀ m, a = numeralT m → b = numeralT (2 * m) | _ => True
        else if i = 3 then match args with | .cons 0 b0 (.cons 0 a (.cons 0 b .nil)) => ∀ bi m, b0 = bitT bi → a = numeralT m → b = numeralT (2 * m + bi.toNat) | _ => True
        else match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ m n, a = numeralT m → b = numeralT n → c = numeralT (m + n) | _ => True
      else
        if i = 5 then match args with | .cons 0 r1 (.cons 0 r2 (.cons 0 r3 .nil)) => ∀ o1 o2, r1 = cmpT o1 → r2 = cmpT o2 → r3 = cmpT (o1.then o2) | _ => True
        else if i = 6 then match args with | .cons 0 a (.cons 0 b (.cons 0 r .nil)) => ∀ m n, a = numeralT m → b = numeralT n → r = cmpT (compare m n) | _ => True
        else if i = 7 then match args with | .cons 0 r (.cons 0 b .nil) => ∀ o, r = cmpT o → b = boolT (o == .lt) | _ => True
        else if i = 8 then match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ m n, a = numeralT m → b = numeralT n → n ≤ m ∧ c = numeralT (m - n) | _ => True
        else if i = 9 then match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ m n, a = numeralT m → b = numeralT n → c = numeralT (m * n) | _ => True
        else match args with | .cons 0 a (.cons 0 b (.cons 0 bit (.cons 0 out .nil))) => ∀ m n, a = numeralT m → b = numeralT n → bit = bitT (decide (n ≤ m)) ∧ out = numeralT (if m < n then m else m - n) | _ => True
    else
      if i < 16 then
        if i = 11 then match args with | .cons 0 r (.cons 0 a (.cons 0 b (.cons 0 bit (.cons 0 out .nil)))) => ∀ m n, r = cmpT (compare m n) → a = numeralT m → b = numeralT n → bit = bitT (decide (n ≤ m)) ∧ out = numeralT (if m < n then m else m - n) | _ => True
        else if i = 12 then match args with | .cons 0 a (.cons 0 b (.cons 0 q (.cons 0 r .nil))) => ∀ m n, a = numeralT m → b = numeralT n → n ≠ 0 → q = numeralT (m / n) ∧ r = numeralT (m % n) | _ => True
        else if i = 13 then match args with | .cons 0 bi (.cons 0 bj (.cons 0 bk (.cons 0 a (.cons 0 b (.cons 0 c .nil))))) => ∀ x y z m n, bi = bitT x → bj = bitT y → bk = bitT z → a = numeralT m → b = numeralT n → c = numeralT (digitwiseOp x y z m n) | _ => True
        else if i = 14 then match args with | .cons 0 a (.cons 0 k (.cons 0 r .nil)) => ∀ m n, a = numeralT m → k = numeralT n → r = numeralT (m <<< n) | _ => True
        else match args with | .cons 0 a (.cons 0 k (.cons 0 r .nil)) => ∀ m n, m ≠ 0 → a = numeralT m → k = numeralT n → r = numeralT (m <<< n) | _ => True
      else
        if i = 16 then match args with | .cons 0 a (.cons 0 k (.cons 0 r .nil)) => ∀ m n, a = numeralT m → k = numeralT n → r = numeralT (m >>> n) | _ => True
        else if i = 17 then match args with | .cons 0 a (.cons 0 n .nil) => ∀ m, a = numeralT m → n = numeralT m.size | _ => True
        else if i = 18 then match args with | .cons 0 d (.cons 0 z .nil) => ∀ m, d = numeralT m → z = encodeZT (m : Int) | _ => True
        else if i = 19 then match args with | .cons 0 d (.cons 0 z .nil) => ∀ m, d = numeralT m → z = encodeZT (-(m : Int)) | _ => True
        else if i = 20 then match args with | .cons 0 a (.cons 0 b .nil) => ∀ x, a = encodeZT x → b = encodeZT (-x) | _ => True
        else match args with | .cons 0 r (.cons 0 a (.cons 0 b (.cons 0 out .nil))) => ∀ m n, r = cmpT (compare m n) → a = numeralT m → b = numeralT n → out = encodeZT ((m : Int) - (n : Int)) | _ => True
  else
    if i < 33 then
      if i < 27 then
        if i = 22 then match args with | .cons 0 r (.cons 0 y (.cons 0 out .nil)) => ∀ m n, m < n → r = numeralT m → y = numeralT n → out = encodeZT (if m = 0 then 0 else ((n - m : Nat) : Int)) | _ => True
        else if i = 23 then match args with | .cons 0 r (.cons 0 y (.cons 0 out .nil)) => ∀ m n, m < n → r = numeralT m → y = numeralT n → out = encodeZT (if m = 0 then 0 else -((n - m : Nat) : Int)) | _ => True
        else if i = 24 then match args with | .cons 0 q (.cons 0 r (.cons 0 out .nil)) => ∀ m n, q = numeralT m → r = numeralT n → out = encodeZOptT (if n = 0 then some (m : Int) else none) | _ => True
        else if i = 25 then match args with | .cons 0 q (.cons 0 r (.cons 0 out .nil)) => ∀ m n, q = numeralT m → r = numeralT n → out = encodeZOptT (if n = 0 then some (-(m : Int)) else none) | _ => True
        else match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → c = encodeZT (x + y) | _ => True
      else
        if i = 27 then match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → c = encodeZT (x - y) | _ => True
        else if i = 28 then match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → c = encodeZT (x * y) | _ => True
        else if i = 29 then match args with | .cons 0 a (.cons 0 b (.cons 0 out .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → out = boolT (decide (x < y)) | _ => True
        else if i = 30 then match args with | .cons 0 a (.cons 0 b .nil) => a ≠ b | _ => True
        else if i = 31 then match args with | .cons 0 a (.cons 0 b (.cons 0 out .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → out = encodeZOptT (if y = 0 then none else some (Int.fmod x y)) | _ => True
        else match args with | .cons 0 a (.cons 0 b (.cons 0 out .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → out = encodeZOptT (if y ≠ 0 ∧ y ∣ x then some (x / y) else none) | _ => True
    else
      if i < 38 then
        if i = 33 then match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → c = encodeZT (Int.land x y) | _ => True
        else if i = 34 then match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → c = encodeZT (Int.lor x y) | _ => True
        else if i = 35 then match args with | .cons 0 a (.cons 0 b (.cons 0 c .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → c = encodeZT (Int.xor x y) | _ => True
        else if i = 36 then match args with | .cons 0 a (.cons 0 b (.cons 0 out .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → out = encodeZOptT (if y < 0 then none else some (x <<< y)) | _ => True
        else match args with | .cons 0 a (.cons 0 b (.cons 0 out .nil)) => ∀ x y, a = encodeZT x → b = encodeZT y → out = encodeZOptT (if y < 0 then none else some (x >>> y)) | _ => True
      else
        if i = 38 then match args with | .cons 0 a (.cons 0 out .nil) => ∀ x, a = encodeZT x → out = encodeZT (x.natAbs.size : Int) | _ => True
        else if i = 39 then match args with | .cons 0 t (.cons 0 n .nil) => ∀ s, t = encodeTextT s → n = numeralT s.length | _ => True
        else if i = 40 then match args with | .cons 0 a (.cons 0 b (.cons 0 r .nil)) => ∀ s₁ s₂, a = encodeTextT s₁ → b = encodeTextT s₂ → r = encodeTextT (s₁ ++ s₂) | _ => True
        else if i = 41 then match args with | .cons 0 a (.cons 0 b .nil) => a ≠ b | _ => True
        else match args with | .cons 0 t (.cons 0 z .nil) => ∀ s, t = encodeTextT s → z = encodeZT (s.length : Int) | _ => True

/-- Exact mathematical specification for every judgment of `BinArithText.module`, stated on `Tree`. -/
def HoldsTree : Tree → Prop
  | .node (.judgment i sorts) args =>
      if i = 46 then
        match args with | .cons 0 l (.cons 0 r .nil) => l ≠ r | _ => True
      else if i < 43 then
        match sorts with | [] => HoldsDecl i args | _ => True
      else True
  | _ => True

/-- Coded-sequent validity: under hypotheses without `BinArithText` judgments or apartness, `HoldsTree` holds. -/
def ValidSeq (q : SequentCode) : Prop :=
  (∀ h ∈ q.hypotheses, ¬ RelevantTree h) → HoldsTree q.conclusion

theorem holdsTree_of_not_relevant {t : Tree} (h : ¬ RelevantTree t) : HoldsTree t := by
  cases t with
  | idx _ => trivial
  | node head args =>
      cases head with
      | judgment i sorts =>
          have h46 : i ≠ 46 := fun he => h (Or.inr he)
          have h43 : ¬(i < 43) := fun hl => h (Or.inl hl)
          simp only [HoldsTree, ite_eq_right h46, ite_eq_right h43]
      | _ => trivial

theorem validSeq_assumed (Γ : List SortCode) (hs : List Tree) (t : Tree) (hmem : t ∈ hs) :
    ValidSeq ⟨Γ, hs, t⟩ := fun hclean => holdsTree_of_not_relevant (hclean t hmem)

/-- For any plain inference rule, `c.Keeps ValidSeq` reduces directly to `HoldsTree` on pure trees. -/
theorem keeps_validSeq_of_plain {c : InferenceCode} (hplain : c.isPlain = true)
    (h : ∀ (sorts : List SortCode) (values : List Tree),
      (∀ a ∈ c.premises, HoldsTree (instanceOf sorts values 0 a.judgment)) →
      HoldsTree (instanceOf sorts values 0 c.conclusion)) :
    c.Keeps ValidSeq := by
  intro sorts values Γ hs hprem hclean
  apply h sorts values
  intro a ha
  have hba := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hplain).2 a ha
  obtain ⟨hbind, hhyp⟩ := Bool.and_eq_true_iff.mp hba
  have hb0 : a.binders = [] := List.isEmpty_iff.mp hbind
  have hh0 : a.hypotheses = [] := List.isEmpty_iff.mp hhyp
  have hseq := hprem a ha
  unfold PremiseCode.sequent at hseq
  rw [hb0, hh0] at hseq
  simp only [List.length_nil, List.map_nil, List.nil_append] at hseq
  have hlift : hs.map (·.lift 0 0) = hs :=
    (List.map_congr_left fun t _ => SignatureIndexedABT.Scheme.lift_nothing t).trans (List.map_id _)
  rw [hlift] at hseq
  exact hseq hclean

theorem keeps_list_of_plain {cs : List InferenceCode} (hplain : ∀ c ∈ cs, c.isPlain = true)
    (h : ∀ c ∈ cs, ∀ (sorts : List SortCode) (values : List Tree),
      (∀ a ∈ c.premises, HoldsTree (instanceOf sorts values 0 a.judgment)) →
      HoldsTree (instanceOf sorts values 0 c.conclusion)) :
    ∀ c ∈ cs, c.Keeps ValidSeq :=
  fun c hc => keeps_validSeq_of_plain (hplain c hc) (h c hc)

macro "expand_keeps" grp:ident : tactic => `(tactic| (
  refine keeps_list_of_plain (by decide +kernel) ?_
  simp only [$grp:ident, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_implies, instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll,
    SortCode.subst, List.map_nil, List.map_cons, here, Nat.reduceAdd]
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]))

/-! ### Soundness of all 190 rules in 7 modular groups -/

theorem valid_group1 : ∀ c ∈ group1Codes, c.Keeps ValidSeq := by
  expand_keeps group1Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 FollowingZero
    intro _ _ m hm; obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm; exact numeralT_one.symm
  · -- 1 FollowingEven
    intro _ _ m hm; obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm; rw [hk]; exact (numeralT_odd k).symm
  · -- 2 FollowingOdd
    intro _ _ hp m hm
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    rw [hp k hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, numeralT_even (Nat.succ_ne_zero k)]
  · -- 3 PreviousOne
    intro _ _ m hm
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hk.symm
    exact ⟨by omega, numeralT_zero.symm⟩
  · -- 4 PreviousOddEven
    intro _ _ m hm
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, hj, rfl, hj'⟩ := numeralT_eq_evenT_iff.mp hk.symm
    refine ⟨by omega, ?_⟩
    rw [hj', show 2 * (2 * j) + 1 - 1 = 2 * (2 * j) by omega, numeralT_even (by omega), numeralT_even hj]
  · -- 5 PreviousOddOdd
    intro _ _ m hm
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, rfl, hj'⟩ := numeralT_eq_oddT_iff.mp hk.symm
    refine ⟨by omega, ?_⟩
    rw [hj', show 2 * (2 * j + 1) + 1 - 1 = 2 * (2 * j + 1) by omega, numeralT_even (by omega), numeralT_odd j]
  · -- 6 PreviousEven
    intro _ _ hp m hm
    obtain ⟨k, hk, rfl, hk'⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨_, hprev⟩ := hp k hk'
    refine ⟨by omega, ?_⟩
    rw [hprev, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, numeralT_odd (k - 1)]
  · -- 7 DoubledZero
    intro _ _ m hm; obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm; exact numeralT_zero.symm
  · -- 8 DoubledEven
    intro _ _ m hm
    obtain ⟨k, hk, rfl, hk'⟩ := numeralT_eq_evenT_iff.mp hm.symm
    rw [hk', numeralT_even (by omega), numeralT_even hk]
  · -- 9 DoubledOdd
    intro _ _ m hm
    obtain ⟨k, rfl, hk'⟩ := numeralT_eq_oddT_iff.mp hm.symm
    rw [hk', numeralT_even (by omega), numeralT_odd k]
  · -- 10 FollowsOn
    intro _ _ bi m hbi hm
    obtain rfl := bitT_eq_onT_iff.mp hbi.symm
    rw [hm, Bool.toNat_true, numeralT_odd]
  · -- 11 FollowsOffZero
    intro _ _ bi m hbi hm
    obtain rfl := bitT_eq_offT_iff.mp hbi.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    exact numeralT_zero.symm
  · -- 12 FollowsOffEven
    intro _ _ bi m hbi hm
    obtain rfl := bitT_eq_offT_iff.mp hbi.symm
    obtain ⟨k, hk, rfl, hk'⟩ := numeralT_eq_evenT_iff.mp hm.symm
    rw [hk', Bool.toNat_false, Nat.add_zero, numeralT_even (by omega), numeralT_even hk]
  · -- 13 FollowsOffOdd
    intro _ _ bi m hbi hm
    obtain rfl := bitT_eq_offT_iff.mp hbi.symm
    obtain ⟨k, rfl, hk'⟩ := numeralT_eq_oddT_iff.mp hm.symm
    rw [hk', Bool.toNat_false, Nat.add_zero, numeralT_even (by omega), numeralT_odd k]
  · -- 14 SumZeroAny
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    simpa using hn
  · -- 15 SumEvenZero
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    simpa using hm
  · -- 16 SumOddZero
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    simpa using hm
  · -- 17 SumEvenEven
    intro _ _ hp m n hm hn
    obtain ⟨k, hk, rfl, hk'⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, hj, rfl, hj'⟩ := numeralT_eq_evenT_iff.mp hn.symm
    rw [hp k j hk' hj', show 2 * k + 2 * j = 2 * (k + j) by omega, numeralT_even (by omega : k + j ≠ 0)]
  · -- 18 SumEvenOdd
    intro _ _ hp m n hm hn
    obtain ⟨k, _, rfl, hk'⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, rfl, hj'⟩ := numeralT_eq_oddT_iff.mp hn.symm
    rw [hp k j hk' hj', show 2 * k + (2 * j + 1) = 2 * (k + j) + 1 by omega, numeralT_odd (k + j)]
  · -- 19 SumOddEven
    intro _ _ hp m n hm hn
    obtain ⟨k, rfl, hk'⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, _, rfl, hj'⟩ := numeralT_eq_evenT_iff.mp hn.symm
    rw [hp k j hk' hj', show 2 * k + 1 + 2 * j = 2 * (k + j) + 1 by omega, numeralT_odd (k + j)]
  · -- 20 SumOddOdd
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, rfl, hk'⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, rfl, hj'⟩ := numeralT_eq_oddT_iff.mp hn.symm
    rw [hp2 (k + j) (hp1 k j hk' hj'), show 2 * k + 1 + (2 * j + 1) = 2 * (k + j + 1) by omega,
        numeralT_even (Nat.succ_ne_zero (k + j))]

theorem valid_group2 : ∀ c ∈ group2Codes, c.Keeps ValidSeq := by
  expand_keeps group2Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 21 CmpTieEq
    intro _ _ o1 o2 h1 h2; obtain rfl := cmpT_eq_eq_iff.mp h1.symm; simpa [Ordering.then] using h2
  · -- 22 CmpTieLt
    intro _ _ o1 o2 h1 _; obtain rfl := cmpT_eq_lt_iff.mp h1.symm; rfl
  · -- 23 CmpTieGt
    intro _ _ o1 o2 h1 _; obtain rfl := cmpT_eq_gt_iff.mp h1.symm; rfl
  · -- 24 CmpZeroZero
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    rfl
  · -- 25 CmpZeroEven
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hn.symm
    have : compare 0 (2 * k) = .lt := by simp [Ord.compare, compareOfLessAndEq]; omega
    rw [this]; rfl
  · -- 26 CmpZeroOdd
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hn.symm
    have : compare 0 (2 * k + 1) = .lt := by simp [Ord.compare, compareOfLessAndEq]
    rw [this]; rfl
  · -- 27 CmpEvenZero
    intro _ _ m n hm hn
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    have : compare (2 * k) 0 = .gt := by simp [Ord.compare, compareOfLessAndEq]; omega
    rw [this]; rfl
  · -- 28 CmpOddZero
    intro _ _ m n hm hn
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    have : compare (2 * k + 1) 0 = .gt := by simp [Ord.compare, compareOfLessAndEq]
    rw [this]; rfl
  · -- 29 CmpEvenEven
    intro _ _ hp m n hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, _, rfl, hj⟩ := numeralT_eq_evenT_iff.mp hn.symm
    rw [compare_even_even]; exact hp k j hk hj
  · -- 30 CmpOddOdd
    intro _ _ hp m n hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, rfl, hj⟩ := numeralT_eq_oddT_iff.mp hn.symm
    rw [compare_odd_odd]; exact hp k j hk hj
  · -- 31 CmpEvenOdd
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, rfl, hj⟩ := numeralT_eq_oddT_iff.mp hn.symm
    rw [compare_even_odd]; exact hp2 (compare k j) .lt (hp1 k j hk hj) rfl
  · -- 32 CmpOddEven
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, _, rfl, hj⟩ := numeralT_eq_evenT_iff.mp hn.symm
    rw [compare_odd_even]; exact hp2 (compare k j) .gt (hp1 k j hk hj) rfl
  · -- 33 CmpIsLtYes
    intro _ _ o ho; obtain rfl := cmpT_eq_lt_iff.mp ho.symm; rfl
  · -- 34 CmpIsLtEq
    intro _ _ o ho; obtain rfl := cmpT_eq_eq_iff.mp ho.symm; rfl
  · -- 35 CmpIsLtGt
    intro _ _ o ho; obtain rfl := cmpT_eq_gt_iff.mp ho.symm; rfl
  · -- 36 DiffZero
    intro _ _ m n hm hn; obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm; exact ⟨Nat.zero_le m, hm⟩
  · -- 37 DiffEvenEven
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, _, rfl, hj⟩ := numeralT_eq_evenT_iff.mp hn.symm
    obtain ⟨hle, hc⟩ := hp1 k j hk hj
    refine ⟨by omega, ?_⟩
    rw [hp2 (k - j) hc]; congr 1; omega
  · -- 38 DiffOddOdd
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, rfl, hj⟩ := numeralT_eq_oddT_iff.mp hn.symm
    obtain ⟨hle, hc⟩ := hp1 k j hk hj
    refine ⟨by omega, ?_⟩
    rw [hp2 (k - j) hc]; congr 1; omega
  · -- 39 DiffOddEven
    intro _ _ hp m n hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, _, rfl, hj⟩ := numeralT_eq_evenT_iff.mp hn.symm
    obtain ⟨hle, hc⟩ := hp k j hk hj
    refine ⟨by omega, ?_⟩
    rw [hc, show 2 * k + 1 - 2 * j = 2 * (k - j) + 1 by omega, numeralT_odd (k - j)]
  · -- 40 DiffEvenOdd
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, hk0, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, rfl, hj⟩ := numeralT_eq_oddT_iff.mp hn.symm
    obtain ⟨_, hd⟩ := hp1 k hk
    obtain ⟨hle, hc⟩ := hp2 (k - 1) j hd hj
    refine ⟨by omega, ?_⟩
    rw [hc, show 2 * k - (2 * j + 1) = 2 * (k - 1 - j) + 1 by omega, numeralT_odd (k - 1 - j)]
  · -- 41 ProdZero
    intro _ _ m n hm _; obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm; simpa using numeralT_zero.symm
  · -- 42 ProdEven
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    rw [hp2 (k * n) (hp1 k n hk hn)]; congr 1; ring
  · -- 43 ProdOdd
    intro _ _ ⟨hp1, hp2, hp3⟩ m n hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    rw [hp3 (2 * (k * n)) n (hp2 (k * n) (hp1 k n hk hn)) hn]; congr 1; ring

theorem valid_group3 : ∀ c ∈ group3Codes, c.Keeps ValidSeq := by
  expand_keeps group3Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 44 ReducedDispatch
    intro _ _ ⟨hp1, hp2⟩ m n hm hn; exact hp2 m n (hp1 m n hm hn) hm hn
  · -- 45 ReducedLt
    intro _ _ m n hr hm _
    have hlt : m < n := by
      have hc := cmpT_eq_lt_iff.mp hr.symm
      simp only [Ord.compare, compareOfLessAndEq] at hc
      split at hc <;> first | assumption | (split at hc <;> cases hc)
    have hnot : ¬(n ≤ m) := by omega
    simp only [hnot, decide_false, ite_eq_left hlt]; exact ⟨rfl, hm⟩
  · -- 46 ReducedEq
    intro _ _ m n hr _ _
    have heq : m = n := by
      have hc := cmpT_eq_eq_iff.mp hr.symm
      simp only [Ord.compare, compareOfLessAndEq] at hc
      split at hc
      · cases hc
      · split at hc <;> first | assumption | cases hc
    subst heq
    simp only [le_refl, decide_true, Nat.lt_irrefl, ite_false, Nat.sub_self]
    exact ⟨rfl, numeralT_zero.symm⟩
  · -- 47 ReducedGt
    intro _ _ hp m n hr hm hn
    have hgt : n < m := by
      have hc := cmpT_eq_gt_iff.mp hr.symm
      simp only [Ord.compare, compareOfLessAndEq] at hc
      split at hc
      · cases hc
      · split at hc
        · cases hc
        · omega
    have hle : n ≤ m := by omega
    have hnot : ¬(m < n) := by omega
    simp only [hle, decide_true, ite_eq_right hnot]
    exact ⟨rfl, (hp m n hm hn).2⟩
  · -- 48 DivModZero
    intro _ _ m n hm _ _
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    simp only [Nat.zero_div, Nat.zero_mod]
    exact ⟨numeralT_zero.symm, numeralT_zero.symm⟩
  · -- 49 DivModEven
    intro _ _ ⟨hp1, hp2, hp3, hp4⟩ m n hm hn hn0
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨hq, hr⟩ := hp1 k n hk hn hn0
    have hs := hp2 (k % n) hr
    obtain ⟨hi, ht⟩ := hp3 (2 * (k % n)) n hs hn
    have hp := hp4 (decide (n ≤ 2 * (k % n))) (k / n) hi hq
    obtain ⟨hdiv, hmod⟩ := divMod_step_even (k := k) hn0
    exact ⟨hp.trans (congrArg numeralT hdiv.symm), ht.trans (congrArg numeralT hmod.symm)⟩
  · -- 50 DivModOdd
    intro _ _ ⟨hp1, hp2, hp3⟩ m n hm hn hn0
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨hq, hr⟩ := hp1 k n hk hn hn0
    have hodd := (congrArg oddT hr).trans (numeralT_odd (k % n)).symm
    obtain ⟨hi, ht⟩ := hp2 (2 * (k % n) + 1) n hodd hn
    have hp := hp3 (decide (n ≤ 2 * (k % n) + 1)) (k / n) hi hq
    obtain ⟨hdiv, hmod⟩ := divMod_step_odd (k := k) hn0
    exact ⟨hp.trans (congrArg numeralT hdiv.symm), ht.trans (congrArg numeralT hmod.symm)⟩
  · -- 51 DwZeroAnyOn
    intro _ _ bi bj bk m n hbi _ _ hm hn
    obtain rfl := bitT_eq_onT_iff.mp hbi.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    rw [digitwiseOp, digitwise_zero]; simpa using hn
  · -- 52 DwZeroAnyOff
    intro _ _ bi bj bk m n hbi _ _ hm _
    obtain rfl := bitT_eq_offT_iff.mp hbi.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    rw [digitwiseOp, digitwise_zero]; exact numeralT_zero.symm
  · -- 53 DwEvenZeroOn
    intro _ _ bi bj bk m n _ hbj _ hm hn
    obtain rfl := bitT_eq_onT_iff.mp hbj.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    rw [digitwiseOp, digitwise_at_zero]; simpa using hm
  · -- 54 DwOddZeroOn
    intro _ _ bi bj bk m n _ hbj _ hm hn
    obtain rfl := bitT_eq_onT_iff.mp hbj.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    rw [digitwiseOp, digitwise_at_zero]; simpa using hm
  · -- 55 DwEvenZeroOff
    intro _ _ bi bj bk m n _ hbj _ _ hn
    obtain rfl := bitT_eq_offT_iff.mp hbj.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    rw [digitwiseOp, digitwise_at_zero]; exact numeralT_zero.symm
  · -- 56 DwOddZeroOff
    intro _ _ bi bj bk m n _ hbj _ _ hn
    obtain rfl := bitT_eq_offT_iff.mp hbj.symm
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    rw [digitwiseOp, digitwise_at_zero]; exact numeralT_zero.symm
  · -- 57 DwEvenEven
    intro _ _ ⟨hp1, hp2⟩ bi bj bk m n hbi hbj hbk hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, _, rfl, hj⟩ := numeralT_eq_evenT_iff.mp hn.symm
    have hc := hp1 bi bj bk k j hbi hbj hbk hk hj
    rw [hp2 false _ rfl hc]
    have hd := digitwise_digits bi bj bk false false k j
    simpa [digitwiseOp] using congrArg numeralT hd.symm
  · -- 58 DwEvenOdd
    intro _ _ ⟨hp1, hp2⟩ bi bj bk m n hbi hbj hbk hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨j, rfl, hj⟩ := numeralT_eq_oddT_iff.mp hn.symm
    have hc := hp1 bi bj bk k j hbi hbj hbk hk hj
    rw [hp2 bi _ hbi hc]
    have hd := digitwise_digits bi bj bk false true k j
    simpa [digitwiseOp] using congrArg numeralT hd.symm
  · -- 59 DwOddEven
    intro _ _ ⟨hp1, hp2⟩ bi bj bk m n hbi hbj hbk hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, _, rfl, hj⟩ := numeralT_eq_evenT_iff.mp hn.symm
    have hc := hp1 bi bj bk k j hbi hbj hbk hk hj
    rw [hp2 bj _ hbj hc]
    have hd := digitwise_digits bi bj bk true false k j
    simpa [digitwiseOp] using congrArg numeralT hd.symm
  · -- 60 DwOddOdd
    intro _ _ ⟨hp1, hp2⟩ bi bj bk m n hbi hbj hbk hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨j, rfl, hj⟩ := numeralT_eq_oddT_iff.mp hn.symm
    have hc := hp1 bi bj bk k j hbi hbj hbk hk hj
    rw [hp2 bk _ hbk hc]
    have hd := digitwise_digits bi bj bk true true k j
    simpa [digitwiseOp] using congrArg numeralT hd.symm
  · -- 61 ShiftLZero
    intro _ _ m n hm _
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    simp only [Nat.zero_shiftLeft]; exact numeralT_zero.symm
  · -- 62 ShiftLEven
    intro _ _ hp m n hm hn
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hm.symm
    exact hp (2 * k) n (by omega) hm hn
  · -- 63 ShiftLOdd
    intro _ _ hp m n hm hn
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hm.symm
    exact hp (2 * k + 1) n (by omega) hm hn
  · -- 64 ShiftLPosZero
    intro _ _ m n _ hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    simpa using hm
  · -- 65 ShiftLPosEven
    intro _ _ ⟨hp1, hp2⟩ m n hm0 hm hn
    obtain ⟨hn0, hk1⟩ := hp1 n hn
    have hev := (congrArg evenT hm).trans (numeralT_even hm0).symm
    rw [hp2 (2 * m) (n - 1) (by omega) hev hk1]
    congr 1
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    cases n with
    | zero => exact (hn0 rfl).elim
    | succ j => simp [Nat.pow_succ]; ring
  · -- 66 ShiftLPosOdd
    intro _ _ ⟨hp1, hp2⟩ m n hm0 hm hn
    obtain ⟨hn0, hk1⟩ := hp1 n hn
    have hev := (congrArg evenT hm).trans (numeralT_even hm0).symm
    rw [hp2 (2 * m) (n - 1) (by omega) hev hk1]
    congr 1
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    cases n with
    | zero => exact (hn0 rfl).elim
    | succ j => simp [Nat.pow_succ]; ring
  · -- 67 ShrZero
    intro _ _ m n hm _
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    simp only [Nat.zero_shiftRight]; exact numeralT_zero.symm
  · -- 68 ShrEvenZero
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    simpa using hm
  · -- 69 ShrOddZero
    intro _ _ m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    simpa using hm
  · -- 70 ShrEvenEven
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨hn0, hk1⟩ := hp1 n hn
    rw [hp2 k (n - 1) hk hk1]
    congr 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    cases n with
    | zero => exact (hn0 rfl).elim
    | succ j => exact (half_behind k j false).symm
  · -- 71 ShrEvenOdd
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, _, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    obtain ⟨hn0, hk1⟩ := hp1 n hn
    rw [hp2 k (n - 1) hk hk1]
    congr 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    cases n with
    | zero => exact (hn0 rfl).elim
    | succ j => exact (half_behind k j false).symm
  · -- 72 ShrOddEven
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨hn0, hk1⟩ := hp1 n hn
    rw [hp2 k (n - 1) hk hk1]
    congr 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    cases n with
    | zero => exact (hn0 rfl).elim
    | succ j => exact (half_behind k j true).symm
  · -- 73 ShrOddOdd
    intro _ _ ⟨hp1, hp2⟩ m n hm hn
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    obtain ⟨hn0, hk1⟩ := hp1 n hn
    rw [hp2 k (n - 1) hk hk1]
    congr 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    cases n with
    | zero => exact (hn0 rfl).elim
    | succ j => exact (half_behind k j true).symm
  · -- 74 BitLenZero
    intro _ _ m hm
    obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm
    exact numeralT_zero.symm
  · -- 75 BitLenEven
    intro _ _ ⟨hp1, hp2⟩ m hm
    obtain ⟨k, hk0, rfl, hk⟩ := numeralT_eq_evenT_iff.mp hm.symm
    rw [hp2 k.size (hp1 k hk), nat_size_two_mul hk0]
  · -- 76 BitLenOdd
    intro _ _ ⟨hp1, hp2⟩ m hm
    obtain ⟨k, rfl, hk⟩ := numeralT_eq_oddT_iff.mp hm.symm
    rw [hp2 k.size (hp1 k hk), nat_size_two_mul_add_one k]

theorem valid_group4 : ∀ c ∈ group4Codes, c.Keeps ValidSeq := by
  expand_keeps group4Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 77 MkPosZero
    intro _ _ m hm; obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm; rfl
  · -- 78 MkPosEven
    intro _ _ m hm
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hm.symm
    rw [encodeZT_natCast_pos (by omega), hm]
  · -- 79 MkPosOdd
    intro _ _ m hm
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hm.symm
    rw [encodeZT_natCast_pos (by omega), hm]
  · -- 80 MkNegZero
    intro _ _ m hm; obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm; rfl
  · -- 81 MkNegEven
    intro _ _ m hm
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hm.symm
    rw [encodeZT_neg_natCast_pos (by omega), hm]
  · -- 82 MkNegOdd
    intro _ _ m hm
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hm.symm
    rw [encodeZT_neg_natCast_pos (by omega), hm]
  · -- 83 ZNegateZero
    intro _ _ x hx; obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm; rfl
  · -- 84 ZNegatePos
    intro _ _ x hx
    obtain ⟨n, hn, rfl, hd⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    rw [hd, encodeZT_neg_natCast_pos hn]
  · -- 85 ZNegateNeg
    intro _ _ x hx
    obtain ⟨n, hn, rfl, hd⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    rw [hd, neg_neg, encodeZT_natCast_pos hn]
  · -- 86 ZAddDiffEq
    intro _ _ m n hr _ _
    have heq : m = n := by
      have hc := cmpT_eq_eq_iff.mp hr.symm
      simp only [Ord.compare, compareOfLessAndEq] at hc
      split at hc
      · cases hc
      · split at hc <;> first | assumption | cases hc
    subst heq; simp [encodeZT_zero]
  · -- 87 ZAddDiffGt
    intro _ _ hp m n hr hm hn
    have hgt : n < m := by
      have hc := cmpT_eq_gt_iff.mp hr.symm
      simp only [Ord.compare, compareOfLessAndEq] at hc
      split at hc
      · cases hc
      · split at hc
        · cases hc
        · omega
    rw [(hp m n hm hn).2, show (m : Int) - (n : Int) = ((m - n : Nat) : Int) by omega,
        encodeZT_natCast_pos (by omega)]
  · -- 88 ZAddDiffLt
    intro _ _ hp m n hr hm hn
    have hlt : m < n := by
      have hc := cmpT_eq_lt_iff.mp hr.symm
      simp only [Ord.compare, compareOfLessAndEq] at hc
      split at hc <;> first | assumption | (split at hc <;> cases hc)
    rw [(hp n m hn hm).2, show (m : Int) - (n : Int) = -((n - m : Nat) : Int) by omega,
        encodeZT_neg_natCast_pos (by omega)]
  · -- 89 ZAddZeroAny
    intro _ _ x y hx hy; obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm; simpa using hy
  · -- 90 ZAddPosZero
    intro _ _ x y hx hy; obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; simpa using hx
  · -- 91 ZAddNegZero
    intro _ _ x y hx hy; obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; simpa using hx
  · -- 92 ZAddPosPos
    intro _ _ hp x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp m n hm hn, show (m : Int) + (n : Int) = ((m + n : Nat) : Int) by omega,
        encodeZT_natCast_pos (by omega)]
  · -- 93 ZAddNegNeg
    intro _ _ hp x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp m n hm hn, show -(m : Int) + -(n : Int) = -((m + n : Nat) : Int) by omega,
        encodeZT_neg_natCast_pos (by omega)]
  · -- 94 ZAddPosNeg
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    simpa [sub_eq_add_neg] using hp2 m n (hp1 m n hm hn) hm hn
  · -- 95 ZAddNegPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have h := hp2 n m (hp1 n m hn hm) hn hm
    rwa [show (n : Int) - (m : Int) = -(m : Int) + (n : Int) by omega] at h
  · -- 96 ZSub
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    simpa [sub_eq_add_neg] using hp2 x (-y) hx (hp1 y hy)
  · -- 97 ZMulZeroAny
    intro _ _ x y hx _; obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm; simp [encodeZT_zero]
  · -- 98 ZMulPosZero
    intro _ _ x y _ hy; obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; simp [encodeZT_zero]
  · -- 99 ZMulNegZero
    intro _ _ x y _ hy; obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; simp [encodeZT_zero]
  · -- 100 ZMulPosPos
    intro _ _ hp x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp m n hm hn, ← Int.natCast_mul, encodeZT_natCast_pos (Nat.mul_ne_zero hm0 hn0)]
  · -- 101 ZMulNegNeg
    intro _ _ hp x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp m n hm hn, neg_mul_neg, ← Int.natCast_mul, encodeZT_natCast_pos (Nat.mul_ne_zero hm0 hn0)]
  · -- 102 ZMulPosNeg
    intro _ _ hp x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp m n hm hn, mul_neg, ← Int.natCast_mul, encodeZT_neg_natCast_pos (Nat.mul_ne_zero hm0 hn0)]
  · -- 103 ZMulNegPos
    intro _ _ hp x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp m n hm hn, neg_mul, ← Int.natCast_mul, encodeZT_neg_natCast_pos (Nat.mul_ne_zero hm0 hn0)]
  · -- 104 ZLessZeroZero
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; rfl
  · -- 105 ZLessZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [decide_eq_true (by omega : (0 : Int) < (n : Int))]; rfl
  · -- 106 ZLessZeroNeg
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [decide_eq_false (by omega : ¬((0 : Int) < -(n : Int)))]; rfl
  · -- 107 ZLessPosZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    rw [decide_eq_false (by omega : ¬((m : Int) < 0))]; rfl
  · -- 108 ZLessPosNeg
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [decide_eq_false (by omega : ¬((m : Int) < -(n : Int)))]; rfl
  · -- 109 ZLessNegZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    rw [decide_eq_true (by omega : -(m : Int) < 0)]; rfl
  · -- 110 ZLessNegPos
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [decide_eq_true (by omega : -(m : Int) < (n : Int))]; rfl
  · -- 111 ZLessPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp2 (compare m n) (hp1 m n hm hn)]
    congr 1
    by_cases h : m < n
    · have hc : compare m n = .lt := by simp [Ord.compare, compareOfLessAndEq, h]
      have h' : (m : Int) < (n : Int) := by omega
      simp [hc, h']
    · have h' : ¬((m : Int) < (n : Int)) := by omega
      have hc : (compare m n == .lt) = false := by
        simp only [Ord.compare, compareOfLessAndEq, h, ite_false]
        split <;> rfl
      simp [hc, h']
  · -- 112 ZLessNegNeg
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp2 (compare n m) (hp1 n m hn hm)]
    congr 1
    by_cases h : n < m
    · have hc : compare n m = .lt := by simp [Ord.compare, compareOfLessAndEq, h]
      have h' : -(m : Int) < -(n : Int) := by omega
      simp [hc, h']
    · have h' : ¬(-(m : Int) < -(n : Int)) := by omega
      have hc : (compare n m == .lt) = false := by
        simp only [Ord.compare, compareOfLessAndEq, h, ite_false]
        split <;> rfl
      simp [hc, h']
  · -- 113 ZDiff
    intro _ _ hp; exact hp

theorem valid_group5 : ∀ c ∈ group5Codes, c.Keeps ValidSeq := by
  expand_keeps group5Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 114 ModFlipPosZero
    intro _ _ m _ _ hm _; obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm; rfl
  · -- 115 ModFlipPosEven
    intro _ _ hp m n hlt hm hn
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hm.symm
    have hne : 2 * k ≠ 0 := by omega
    rw [ite_eq_right hne, (hp n (2 * k) hn hm).2, encodeZT_natCast_pos (by omega)]
  · -- 116 ModFlipPosOdd
    intro _ _ hp m n hlt hm hn
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hm.symm
    have hne : 2 * k + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, (hp n (2 * k + 1) hn hm).2, encodeZT_natCast_pos (by omega)]
  · -- 117 ModFlipNegZero
    intro _ _ m _ _ hm _; obtain rfl := numeralT_eq_zeroT_iff.mp hm.symm; rfl
  · -- 118 ModFlipNegEven
    intro _ _ hp m n hlt hm hn
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hm.symm
    have hne : 2 * k ≠ 0 := by omega
    rw [ite_eq_right hne, (hp n (2 * k) hn hm).2, encodeZT_neg_natCast_pos (by omega)]
  · -- 119 ModFlipNegOdd
    intro _ _ hp m n hlt hm hn
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hm.symm
    have hne : 2 * k + 1 ≠ 0 := by omega
    rw [ite_eq_right hne, (hp n (2 * k + 1) hn hm).2, encodeZT_neg_natCast_pos (by omega)]
  · -- 120 ZModByZero
    intro _ _ x y _ hy; obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; rfl
  · -- 121 ZModZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [ite_eq_right (by omega : (n : Int) ≠ 0), Int.zero_fmod]; rfl
  · -- 122 ZModZeroNeg
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [ite_eq_right (by omega : -(n : Int) ≠ 0), Int.zero_fmod]; rfl
  · -- 123 ZModPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hne : (n : Int) ≠ 0 := by omega
    rw [ite_eq_right hne, encodeZOptT]
    have hfm : Int.fmod (m : Int) (n : Int) = ((m % n : Nat) : Int) := by
      rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]; rfl
    rw [hfm, hp2 (m % n) (hp1 m n hm hn hn0).2]
  · -- 124 ZModNegPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hne : (n : Int) ≠ 0 := by omega
    rw [ite_eq_right hne, encodeZOptT, fmod_neg_pos hn0,
        hp2 (m % n) n (Nat.mod_lt m (Nat.pos_of_ne_zero hn0)) (hp1 m n hm hn hn0).2 hn]
  · -- 125 ZModPosNeg
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    have hne : -(n : Int) ≠ 0 := by omega
    rw [ite_eq_right hne, encodeZOptT, fmod_pos_neg hn0,
        hp2 (m % n) n (Nat.mod_lt m (Nat.pos_of_ne_zero hn0)) (hp1 m n hm hn hn0).2 hn]
  · -- 126 ZModNegNeg
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    have hne : -(n : Int) ≠ 0 := by omega
    rw [ite_eq_right hne, encodeZOptT, fmod_neg_neg hn0, hp2 (m % n) (hp1 m n hm hn hn0).2]
  · -- 127 ExactPosZero
    intro _ _ hp m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    simp only [ite_true, encodeZOptT, hp m hm]
  · -- 128 ExactPosEven
    intro _ _ m n _ hn
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hn.symm
    have hne : 2 * k ≠ 0 := by omega
    rw [ite_eq_right hne]; rfl
  · -- 129 ExactPosOdd
    intro _ _ m n _ hn
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hn.symm
    have hne : 2 * k + 1 ≠ 0 := by omega
    rw [ite_eq_right hne]; rfl
  · -- 130 ExactNegZero
    intro _ _ hp m n hm hn
    obtain rfl := numeralT_eq_zeroT_iff.mp hn.symm
    simp only [ite_true, encodeZOptT, hp m hm]
  · -- 131 ExactNegEven
    intro _ _ m n _ hn
    obtain ⟨k, hk, rfl, _⟩ := numeralT_eq_evenT_iff.mp hn.symm
    have hne : 2 * k ≠ 0 := by omega
    rw [ite_eq_right hne]; rfl
  · -- 132 ExactNegOdd
    intro _ _ m n _ hn
    obtain ⟨k, rfl, _⟩ := numeralT_eq_oddT_iff.mp hn.symm
    have hne : 2 * k + 1 ≠ 0 := by omega
    rw [ite_eq_right hne]; rfl
  · -- 133 ZDivByZero
    intro _ _ x y _ hy; obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; simp [encodeZOptT]
  · -- 134 ZDivZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hcond : (n : Int) ≠ 0 ∧ (n : Int) ∣ (0 : Int) := ⟨by omega, dvd_zero _⟩
    rw [ite_eq_left hcond, Int.zero_ediv]; rfl
  · -- 135 ZDivZeroNeg
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    have hcond : -(n : Int) ≠ 0 ∧ -(n : Int) ∣ (0 : Int) := ⟨by omega, dvd_zero _⟩
    rw [ite_eq_left hcond, Int.zero_ediv]; rfl
  · -- 136 ZDivPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    obtain ⟨hq, hr⟩ := hp1 m n hm hn hn0
    rw [hp2 (m / n) (m % n) hq hr]
    by_cases h0 : m % n = 0
    · have hcond : (n : Int) ≠ 0 ∧ (n : Int) ∣ (m : Int) := ⟨by omega, int_dvd_nat_iff.mpr h0⟩
      rw [ite_eq_left h0, ite_eq_left hcond, int_ediv_pos_pos]
    · have hcond : ¬((n : Int) ≠ 0 ∧ (n : Int) ∣ (m : Int)) := fun h => h0 (int_dvd_nat_iff.mp h.2)
      rw [ite_eq_right h0, ite_eq_right hcond]
  · -- 137 ZDivNegNeg
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    obtain ⟨hq, hr⟩ := hp1 m n hm hn hn0
    rw [hp2 (m / n) (m % n) hq hr]
    by_cases h0 : m % n = 0
    · have hdvd : (-(n : Int)) ∣ (-(m : Int)) := Int.neg_dvd.mpr (Int.dvd_neg.mpr (int_dvd_nat_iff.mpr h0))
      have hcond : -(n : Int) ≠ 0 ∧ (-(n : Int)) ∣ (-(m : Int)) := ⟨by omega, hdvd⟩
      rw [ite_eq_left h0, ite_eq_left hcond, int_ediv_neg_neg h0]
    · have hcond : ¬(-(n : Int) ≠ 0 ∧ (-(n : Int)) ∣ (-(m : Int))) := fun h =>
        h0 (int_dvd_nat_iff.mp (Int.dvd_neg.mp (Int.neg_dvd.mp h.2)))
      rw [ite_eq_right h0, ite_eq_right hcond]
  · -- 138 ZDivPosNeg
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    obtain ⟨hq, hr⟩ := hp1 m n hm hn hn0
    rw [hp2 (m / n) (m % n) hq hr]
    by_cases h0 : m % n = 0
    · have hdvd : (-(n : Int)) ∣ (m : Int) := Int.neg_dvd.mpr (int_dvd_nat_iff.mpr h0)
      have hcond : -(n : Int) ≠ 0 ∧ (-(n : Int)) ∣ (m : Int) := ⟨by omega, hdvd⟩
      rw [ite_eq_left h0, ite_eq_left hcond, int_ediv_pos_neg h0]
    · have hcond : ¬(-(n : Int) ≠ 0 ∧ (-(n : Int)) ∣ (m : Int)) := fun h =>
        h0 (int_dvd_nat_iff.mp (Int.neg_dvd.mp h.2))
      rw [ite_eq_right h0, ite_eq_right hcond]
  · -- 139 ZDivNegPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    obtain ⟨hq, hr⟩ := hp1 m n hm hn hn0
    rw [hp2 (m / n) (m % n) hq hr]
    by_cases h0 : m % n = 0
    · have hdvd : (n : Int) ∣ (-(m : Int)) := Int.dvd_neg.mpr (int_dvd_nat_iff.mpr h0)
      have hcond : (n : Int) ≠ 0 ∧ (n : Int) ∣ (-(m : Int)) := ⟨by omega, hdvd⟩
      rw [ite_eq_left h0, ite_eq_left hcond, int_ediv_neg_pos h0]
    · have hcond : ¬((n : Int) ≠ 0 ∧ (n : Int) ∣ (-(m : Int))) := fun h =>
        h0 (int_dvd_nat_iff.mp (Int.dvd_neg.mp h.2))
      rw [ite_eq_right h0, ite_eq_right hcond]

theorem valid_group6 : ∀ c ∈ group6Codes, c.Keeps ValidSeq := by
  expand_keeps group6Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 140 ZAndZeroZero
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; rfl
  · -- 141 ZAndZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, _, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    simp [Int.land, encodeZT_zero]
  · -- 142 ZAndZeroNeg
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [neg_natCast_eq_negSucc hn0]; simp [Int.land, Nat.ldiff, encodeZT_zero]
  · -- 143 ZAndPosZero
    intro _ _ x y hx hy
    obtain ⟨m, _, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    simp [Int.land, encodeZT_zero]
  · -- 144 ZAndNegZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    rw [neg_natCast_eq_negSucc hm0]; simp [Int.land, Nat.ldiff, encodeZT_zero]
  · -- 145 ZAndPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp2 _ (hp1 false false true m n rfl rfl rfl hm hn), digitwiseOp_and]; rfl
  · -- 146 ZAndNegPos
    intro _ _ ⟨hp1, hp2, hp3⟩ x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp3 _ (hp2 true false false (m - 1) n rfl rfl rfl (hp1 m hm).2 hn),
        digitwiseOp_ldiff_right, neg_natCast_eq_negSucc hm0]; rfl
  · -- 147 ZAndPosNeg
    intro _ _ ⟨hp1, hp2, hp3⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp3 _ (hp2 false true false m (n - 1) rfl rfl rfl hm (hp1 n hn).2),
        digitwiseOp_ldiff_left, neg_natCast_eq_negSucc hn0]; rfl
  · -- 148 ZAndNegNeg
    intro _ _ ⟨hp1, hp2, hp3, hp4⟩ x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp4 _ (hp3 true true true (m - 1) (n - 1) rfl rfl rfl (hp1 m hm).2 (hp2 n hn).2),
        digitwiseOp_or, neg_natCast_eq_negSucc hm0, neg_natCast_eq_negSucc hn0]; rfl
  · -- 149 ZOrZeroZero
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; rfl
  · -- 150 ZOrZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hd⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hd]; simp [Int.lor, encodeZT_natCast_pos hn0]
  · -- 151 ZOrZeroNeg
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hd⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hd, neg_natCast_eq_negSucc hn0]
    have hd' : Nat.ldiff (n - 1) 0 = n - 1 := by
      rw [← digitwiseOp_ldiff_left, digitwiseOp, digitwise_at_zero]; rfl
    simp only [Int.lor, hd', encodeZT, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
  · -- 152 ZOrPosZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    rw [hd]; simp [Int.lor, encodeZT_natCast_pos hm0]
  · -- 153 ZOrNegZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    rw [hd, neg_natCast_eq_negSucc hm0]
    have hd' : Nat.ldiff (m - 1) 0 = m - 1 := by
      rw [← digitwiseOp_ldiff_left, digitwiseOp, digitwise_at_zero]; rfl
    simp only [Int.lor, hd', encodeZT, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
  · -- 154 ZOrPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp2 _ (hp1 true true true m n rfl rfl rfl hm hn), digitwiseOp_or]; rfl
  · -- 155 ZOrNegPos
    intro _ _ ⟨hp1, hp2, hp3⟩ x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp3 _ (hp2 false true false (m - 1) n rfl rfl rfl (hp1 m hm).2 hn),
        digitwiseOp_ldiff_left, neg_natCast_eq_negSucc hm0]; rfl
  · -- 156 ZOrPosNeg
    intro _ _ ⟨hp1, hp2, hp3⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp3 _ (hp2 true false false m (n - 1) rfl rfl rfl hm (hp1 n hn).2),
        digitwiseOp_ldiff_right, neg_natCast_eq_negSucc hn0]; rfl
  · -- 157 ZOrNegNeg
    intro _ _ ⟨hp1, hp2, hp3, hp4⟩ x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp4 _ (hp3 false false true (m - 1) (n - 1) rfl rfl rfl (hp1 m hm).2 (hp2 n hn).2),
        digitwiseOp_and, neg_natCast_eq_negSucc hm0, neg_natCast_eq_negSucc hn0]; rfl
  · -- 158 ZXorZeroZero
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; rfl
  · -- 159 ZXorZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hd⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hd]; simp [Int.xor, encodeZT_natCast_pos hn0]
  · -- 160 ZXorZeroNeg
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hd⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hd, neg_natCast_eq_negSucc hn0]
    simp only [Int.xor, Nat.zero_xor, encodeZT, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
  · -- 161 ZXorPosZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    rw [hd]; simp [Int.xor, encodeZT_natCast_pos hm0]
  · -- 162 ZXorNegZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    rw [hd, neg_natCast_eq_negSucc hm0]
    simp only [Int.xor, Nat.xor_zero, encodeZT, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
  · -- 163 ZXorPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp2 _ (hp1 true true false m n rfl rfl rfl hm hn), digitwiseOp_xor]; rfl
  · -- 164 ZXorNegPos
    intro _ _ ⟨hp1, hp2, hp3⟩ x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, _, rfl, hn⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    rw [hp3 _ (hp2 true true false (m - 1) n rfl rfl rfl (hp1 m hm).2 hn),
        digitwiseOp_xor, neg_natCast_eq_negSucc hm0]; rfl
  · -- 165 ZXorPosNeg
    intro _ _ ⟨hp1, hp2, hp3⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp3 _ (hp2 true true false m (n - 1) rfl rfl rfl hm (hp1 n hn).2),
        digitwiseOp_xor, neg_natCast_eq_negSucc hn0]; rfl
  · -- 166 ZXorNegNeg
    intro _ _ ⟨hp1, hp2, hp3, hp4⟩ x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨n, hn0, rfl, hn⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    rw [hp4 _ (hp3 true true false (m - 1) (n - 1) rfl rfl rfl (hp1 m hm).2 (hp2 n hn).2),
        digitwiseOp_xor, neg_natCast_eq_negSucc hm0, neg_natCast_eq_negSucc hn0]; rfl

theorem valid_group7 : ∀ c ∈ group7Codes, c.Keeps ValidSeq := by
  expand_keeps group7Codes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 167 ZShlNegCount
    intro _ _ x y _ hy
    obtain ⟨k, hk, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    have hlt : -(k : Int) < 0 := by omega
    rw [ite_eq_left hlt]; rfl
  · -- 168 ZShlZeroZero
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; rfl
  · -- 169 ZShlZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨k, _, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hnot : ¬((k : Int) < 0) := by omega
    rw [ite_eq_right hnot, Int.zero_shiftLeft']; rfl
  · -- 170 ZShlPosZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    have hsh : (m : Int) <<< (0 : Int) = (m : Int) := by rw [show (0 : Int) = (0 : Nat) from rfl, Int.shiftLeft_natCast]; simp
    rw [hd, ite_eq_right (by omega : ¬((0 : Int) < 0)), hsh, encodeZOptT, encodeZT_natCast_pos hm0]
  · -- 171 ZShlPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨k, _, rfl, hk⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hnot : ¬((k : Int) < 0) := by omega
    rw [ite_eq_right hnot, Int.shiftLeft_natCast, encodeZOptT, hp2 _ (hp1 m k hm hk)]
  · -- 172 ZShlNegZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    have hsh : (-(m : Int)) <<< (0 : Int) = -(m : Int) := by
      rw [show (0 : Int) = (0 : Nat) from rfl, Int.shiftLeft_eq_mul_pow]; simp
    rw [hd, ite_eq_right (by omega : ¬((0 : Int) < 0)), hsh, encodeZOptT, encodeZT_neg_natCast_pos hm0]
  · -- 173 ZShlNegPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨k, _, rfl, hk⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hnot : ¬((k : Int) < 0) := by omega
    have hsh : (-(m : Int)) <<< (k : Int) = -((m <<< k : Nat) : Int) := by
      rw [Int.shiftLeft_eq_mul_pow, Nat.shiftLeft_eq]; push_cast; ring
    rw [ite_eq_right hnot, hsh, encodeZOptT, hp2 _ (hp1 m k hm hk)]
  · -- 174 ZShrNegCount
    intro _ _ x y _ hy
    obtain ⟨k, hk, rfl, _⟩ := encodeZT_eq_zNegT_iff.mp hy.symm
    have hlt : -(k : Int) < 0 := by omega
    rw [ite_eq_left hlt]; rfl
  · -- 175 ZShrZeroZero
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm; rfl
  · -- 176 ZShrZeroPos
    intro _ _ x y hx hy
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm
    obtain ⟨k, _, rfl, _⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hnot : ¬((k : Int) < 0) := by omega
    rw [ite_eq_right hnot, Int.zero_shiftRight']; rfl
  · -- 177 ZShrPosZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    have hsh : (m : Int) >>> (0 : Int) = (m : Int) := by
      rw [show (0 : Int) = (0 : Nat) from rfl, Int.shiftRight_natCast]; simp
    rw [hd, ite_eq_right (by omega : ¬((0 : Int) < 0)), hsh, encodeZOptT, encodeZT_natCast_pos hm0]
  · -- 178 ZShrPosPos
    intro _ _ ⟨hp1, hp2⟩ x y hx hy
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    obtain ⟨k, _, rfl, hk⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hnot : ¬((k : Int) < 0) := by omega
    rw [ite_eq_right hnot, Int.shiftRight_natCast, encodeZOptT, hp2 _ (hp1 m k hm hk)]
  · -- 179 ZShrNegZero
    intro _ _ x y hx hy
    obtain ⟨m, hm0, rfl, hd⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain rfl := encodeZT_eq_zZeroT_iff.mp hy.symm
    have hsh : (-(m : Int)) >>> (0 : Int) = -(m : Int) := by
      rw [neg_natCast_eq_negSucc hm0, show (0 : Int) = (0 : Nat) from rfl, Int.shiftRight_negSucc]; simp
    rw [hd, ite_eq_right (by omega : ¬((0 : Int) < 0)), hsh, encodeZOptT, encodeZT_neg_natCast_pos hm0]
  · -- 180 ZShrNegPos
    intro _ _ ⟨hp1, hp2, hp3⟩ x y hx hy
    obtain ⟨m, hm0, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    obtain ⟨k, _, rfl, hk⟩ := encodeZT_eq_zPosT_iff.mp hy.symm
    have hnot : ¬((k : Int) < 0) := by omega
    rw [ite_eq_right hnot, neg_natCast_eq_negSucc hm0, Int.shiftRight_negSucc,
        hp3 _ (hp2 (m - 1) k (hp1 m hm).2 hk)]; rfl
  · -- 181 ZBitLenZero
    intro _ _ x hx; obtain rfl := encodeZT_eq_zZeroT_iff.mp hx.symm; rfl
  · -- 182 ZBitLenPos
    intro _ _ ⟨hp1, hp2⟩ x hx
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zPosT_iff.mp hx.symm
    rw [hp2 m.size (hp1 m hm)]; rfl
  · -- 183 ZBitLenNeg
    intro _ _ ⟨hp1, hp2⟩ x hx
    obtain ⟨m, _, rfl, hm⟩ := encodeZT_eq_zNegT_iff.mp hx.symm
    rw [hp2 m.size (hp1 m hm)]; simp
  · -- 184 TextAppendNil
    intro _ _ s₁ s₂ h1 h2; obtain rfl := encodeTextT_eq_tNilT_iff.mp h1.symm; simpa using h2
  · -- 185 TextAppendCons
    intro _ _ hp s₁ s₂ h1 h2
    obtain ⟨u, us, rfl, hu, hus⟩ := encodeTextT_eq_tConsT_iff.mp h1.symm
    rw [hu, hp us s₂ hus h2]; rfl
  · -- 186 TextDiff
    intro _ _ hp; exact hp
  · -- 187 TextLenNil
    intro _ _ s hs; obtain rfl := encodeTextT_eq_tNilT_iff.mp hs.symm; exact numeralT_zero.symm
  · -- 188 TextLenCons
    intro _ _ ⟨hp1, hp2⟩ s hs
    obtain ⟨u, us, rfl, _, hus⟩ := encodeTextT_eq_tConsT_iff.mp hs.symm
    rw [hp2 us.length (hp1 us hus)]; rfl
  · -- 189 TextLen
    intro _ _ ⟨hp1, hp2⟩ s hs
    rw [hp2 s.length (hp1 s hs)]

theorem validSeq_kept_all : ∀ c ∈ codes, c.Keeps ValidSeq := by
  rw [codes_eq_groups]
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with h | h | h | h | h | h | h
  · exact valid_group1 c h
  · exact valid_group2 c h
  · exact valid_group3 c h
  · exact valid_group4 c h
  · exact valid_group5 c h
  · exact valid_group6 c h
  · exact valid_group7 c h

end TreeModel

/-! ## Bridging `ValidSeq` to `DerivesWith (reconstructed text)` -/

section SoundnessBridge
set_option smartUnfolding false
variable {V : Type} {B : Frame (Constructor.signature Terms V)}

/-- Syntactic apartness law: two syntactically distinct terms of the same sort satisfy `[s] l /= r`. -/
inductive ApartLaw : Instances Judged B
  | neq {Γ : List (Ty H V)} (hs : Facts Judged B Γ) {s : Ty H V}
      (l r : T B Γ s) (hne : l ≠ r) : ApartLaw [] ⟨Γ, hs, apartJ l r⟩

/-- Whether a judgment is relevant to `BinArithText` (any of the 43 declared judgments or apartness). -/
def Relevant {Γ : List (Ty H V)} (j : J B Γ) : Prop :=
  match j.head.index with
  | .inl _ => True
  | .inr .apart => True
  | .inr _ => False

/-- Hypotheses are clean if none is a `BinArithText` declared judgment or an apartness claim. -/
def Clean {Γ : List (Ty H V)} (hs : Facts Judged B Γ) : Prop :=
  ∀ h ∈ hs, ¬ Relevant h

theorem clean_nil {Γ : List (Ty H V)} : Clean (B := B) (Γ := Γ) [] :=
  fun _ h => nomatch h

/-- Semantic validity of a query via its tree encoding. -/
def Valid (X : Places V) (M : Places B.Names) (q : Query Judged B) : Prop :=
  ValidSeq (codeSequent X M numbers (allProved q))

theorem relevantTree_codeJudgment (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)} (j : J B Γ) :
    RelevantTree (codeJudgment numbers X M (plain j)) ↔ Relevant j := by
  have hlen : text.judgments.length = 43 := counts.2.2.1
  obtain ⟨⟨idx, σ⟩, args⟩ := j
  cases idx with
  | inl i =>
      have hi : i.val < 43 := hlen ▸ i.isLt
      change (i.val < 43 ∨ i.val = 46) ↔ True
      simp [hi]
  | inr c =>
      cases c with
      | holds r =>
          cases r
          · change (text.judgments.length + 0 < 43 ∨ text.judgments.length + 0 = 46) ↔ False
            rw [hlen]; decide
          · change (text.judgments.length + 1 < 43 ∨ text.judgments.length + 1 = 46) ↔ False
            rw [hlen]; decide
      | path =>
          change (text.judgments.length + 2 < 43 ∨ text.judgments.length + 2 = 46) ↔ False
          rw [hlen]; decide
      | apart =>
          change (text.judgments.length + 3 < 43 ∨ text.judgments.length + 3 = 46) ↔ True
          rw [hlen]; decide

theorem clean_iff_tree (X : Places V) (M : Places B.Names) {Γ : List (Ty H V)} (hs : Facts Judged B Γ) :
    (∀ h ∈ (hs.map plain).map (codeJudgment numbers X M), ¬ RelevantTree h) ↔ Clean hs := by
  constructor
  · intro h x hx hrel
    exact h _ (List.mem_map_of_mem (List.mem_map_of_mem hx)) ((relevantTree_codeJudgment X M x).mpr hrel)
  · intro h t ht hrel
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
    exact h j hj ((relevantTree_codeJudgment X M j).mp hrel)

/-- **`Valid` is closed under all 190 inferences of `BinArithText.module`.** -/
theorem valid_closed (X : Places V) (M : Places B.Names) :
    (pageOf text).Closed B (Valid X M) := by
  refine closed_text_of_keeps (F := formers) (readings_found text_coded.1) validSeq_assumed ?_
  rw [text_coded.2]
  exact validSeq_kept_all

theorem valid_apartLaw (X : Places V) (M : Places B.Names) :
    Instances.Holds (ApartLaw (B := B)) (Valid X M) := by
  intro ps q h _ _
  cases h with
  | neq hs l r hne =>
      change (coding numbers X M).tree l ≠ (coding numbers X M).tree r
      exact fun heq => hne ((coding numbers X M).tree_injective heq)

theorem valid_equalityLaw (X : Places V) (M : Places B.Names) :
    Instances.Holds (EqualityLaw (js := text.judgments) (B := B)) (Valid X M) := by
  intro ps q h _ _
  cases h <;> trivial

/-- Any law set `I` that supplies `ApartLaw` and respects `Valid` (for instance `ApartLaw` or
`EqualityLaw ⊔ ApartLaw`) is admissible for `BinArithText` adequacy. -/
structure AdmissibleLaws (X : Places V) (M : Places B.Names) (I : Instances Judged B) : Prop where
  hasApart : ApartLaw ≤ I
  sound : Instances.Holds I (Valid X M)

theorem admissible_apartLaw (X : Places V) (M : Places B.Names) :
    AdmissibleLaws X M ApartLaw :=
  ⟨le_rfl, valid_apartLaw X M⟩

theorem admissible_equality_apartLaw (X : Places V) (M : Places B.Names) :
    AdmissibleLaws X M (EqualityLaw ⊔ ApartLaw) :=
  ⟨le_sup_right, (Instances.holds_sup _ _ _).mpr ⟨valid_equalityLaw X M, valid_apartLaw X M⟩⟩

/-- **Master Soundness Theorem:** anything derived by `BinArithText.module` under clean hypotheses
satisfies `HoldsTree` on its coded judgment tree. -/
theorem holdsTree_of_derives [DecidableEq V] (X : Places V) (M : Places B.Names)
    (C : GuardedPremises.Interpretation B) {I : Instances Judged B} (hadm : AdmissibleLaws X M I)
    {Γ : List (Ty H V)} {hs : Facts Judged B Γ} (hclean : Clean hs) {j : J B Γ}
    (hder : DerivesWith (reconstructed text) B C I ⟨Γ, hs, j⟩) :
    HoldsTree (codeJudgment numbers X M (plain j)) := by
  have hcl : ClosedOf (reconstructed text) B C (fun _ _ => True) (Valid X M) :=
    (closedOf_split (inferences text) C ofClaims_text _).mp
      (((pageOf text).closed_logic B C _).mpr (valid_closed X M))
  exact hder (Valid X M) hcl hadm.sound ((clean_iff_tree X M hs).mpr hclean)

end SoundnessBridge

/-! ## Completeness & Totality of All 43 Judgments -/

section Completeness
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {X : Places V} {M : Places B.Names}
  {Γ : List (Ty H V)} {D : Query Judged B → Prop}

theorem forValues_bool {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 0 []) :: fields) ↔
      ∀ a : T B Γ boolTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], boolTy)

theorem forValues_bit {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 1 []) :: fields) ↔
      ∀ a : T B Γ bitTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], bitTy)

theorem forValues_digits {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 2 []) :: fields) ↔
      ∀ a : T B Γ digitsTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], digitsTy)

theorem forValues_cmp {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 3 []) :: fields) ↔
      ∀ a : T B Γ cmpTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], cmpTy)

theorem forValues_z {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 4 []) :: fields) ↔
      ∀ a : T B Γ zTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], zTy)

theorem forValues_zOpt {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 5 []) :: fields) ↔
      ∀ a : T B Γ zOptTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], zOptTy)

theorem forValues_byte {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 6 []) :: fields) ↔
      ∀ a : T B Γ byteTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], byteTy)

theorem forValues_text {P : List Tree → Prop} {fields : List Arity} :
    ForValues numbers X M Γ P (([], .former 7 []) :: fields) ↔
      ∀ a : T B Γ textTy, ForValues numbers X M Γ (fun us => P ((coding numbers X M).tree a :: us)) fields :=
  forValues_cons ([], textTy)

theorem kept_sub_iff {cs : List InferenceCode} (hplain : ∀ c ∈ cs, c.isPlain = true) :
    (∀ c ∈ cs, c.KeptBy numbers X M (Recorded D)) ↔
    ∀ {Γ : List (Ty H V)} (hs : Facts Judged B Γ), ∀ c ∈ cs, ForValues numbers X M Γ
      (fun us => (∀ a ∈ c.premises, HasTree numbers X M D hs (instanceOf [] us 0 a.judgment)) →
        HasTree numbers X M D hs (instanceOf [] us 0 c.conclusion)) (c.unknowns.map (fieldAt [])) :=
  ⟨fun kept _ hs c mem => (keptBy_iff_plain (hplain c mem)).mp (kept c mem) hs,
   fun kept c mem => (keptBy_iff_plain (hplain c mem)).mpr fun hs => kept hs c mem⟩

macro "written_out_group" grp:ident : tactic => `(tactic| (
  simp only [$grp:ident, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_implies, List.map_cons, List.map_nil, fieldAt, SortCode.substAll, SortCode.subst,
    forValues_bool, forValues_bit, forValues_digits, forValues_cmp, forValues_z, forValues_zOpt,
    forValues_byte, forValues_text, forValues_nil, instanceOf, fill, fillFields, children,
    HeadCode.subst, here, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at *))

/-! ### Typed closure records for each of the 7 rule groups -/

structure Group1Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  followingZero : D ⟨Γ, hs, followingJ zeroTerm (oddTerm zeroTerm)⟩
  followingEven : ∀ n, D ⟨Γ, hs, followingJ (evenTerm n) (oddTerm n)⟩
  followingOdd : ∀ n m, D ⟨Γ, hs, followingJ n m⟩ → D ⟨Γ, hs, followingJ (oddTerm n) (evenTerm m)⟩
  previousOne : D ⟨Γ, hs, previousJ (oddTerm zeroTerm) zeroTerm⟩
  previousOddEven : ∀ n, D ⟨Γ, hs, previousJ (oddTerm (evenTerm n)) (evenTerm (evenTerm n))⟩
  previousOddOdd : ∀ n, D ⟨Γ, hs, previousJ (oddTerm (oddTerm n)) (evenTerm (oddTerm n))⟩
  previousEven : ∀ m n, D ⟨Γ, hs, previousJ m n⟩ → D ⟨Γ, hs, previousJ (evenTerm m) (oddTerm n)⟩
  doubledZero : D ⟨Γ, hs, doubledJ zeroTerm zeroTerm⟩
  doubledEven : ∀ n, D ⟨Γ, hs, doubledJ (evenTerm n) (evenTerm (evenTerm n))⟩
  doubledOdd : ∀ n, D ⟨Γ, hs, doubledJ (oddTerm n) (evenTerm (oddTerm n))⟩
  followsOn : ∀ n, D ⟨Γ, hs, followsJ onTerm n (oddTerm n)⟩
  followsOffZero : D ⟨Γ, hs, followsJ offTerm zeroTerm zeroTerm⟩
  followsOffEven : ∀ n, D ⟨Γ, hs, followsJ offTerm (evenTerm n) (evenTerm (evenTerm n))⟩
  followsOffOdd : ∀ n, D ⟨Γ, hs, followsJ offTerm (oddTerm n) (evenTerm (oddTerm n))⟩
  sumZeroAny : ∀ b, D ⟨Γ, hs, sumJ zeroTerm b b⟩
  sumEvenZero : ∀ a, D ⟨Γ, hs, sumJ (evenTerm a) zeroTerm (evenTerm a)⟩
  sumOddZero : ∀ a, D ⟨Γ, hs, sumJ (oddTerm a) zeroTerm (oddTerm a)⟩
  sumEvenEven : ∀ a b c, D ⟨Γ, hs, sumJ a b c⟩ → D ⟨Γ, hs, sumJ (evenTerm a) (evenTerm b) (evenTerm c)⟩
  sumEvenOdd : ∀ a b c, D ⟨Γ, hs, sumJ a b c⟩ → D ⟨Γ, hs, sumJ (evenTerm a) (oddTerm b) (oddTerm c)⟩
  sumOddEven : ∀ a b c, D ⟨Γ, hs, sumJ a b c⟩ → D ⟨Γ, hs, sumJ (oddTerm a) (evenTerm b) (oddTerm c)⟩
  sumOddOdd : ∀ a b c d, D ⟨Γ, hs, sumJ a b c⟩ → D ⟨Γ, hs, followingJ c d⟩ →
    D ⟨Γ, hs, sumJ (oddTerm a) (oddTerm b) (evenTerm d)⟩

structure Group2Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  cmpTieEq : ∀ t, D ⟨Γ, hs, cmpTieJ cEqTerm t t⟩
  cmpTieLt : ∀ t, D ⟨Γ, hs, cmpTieJ cLtTerm t cLtTerm⟩
  cmpTieGt : ∀ t, D ⟨Γ, hs, cmpTieJ cGtTerm t cGtTerm⟩
  cmpZeroZero : D ⟨Γ, hs, cmpDigitsJ zeroTerm zeroTerm cEqTerm⟩
  cmpZeroEven : ∀ b, D ⟨Γ, hs, cmpDigitsJ zeroTerm (evenTerm b) cLtTerm⟩
  cmpZeroOdd : ∀ b, D ⟨Γ, hs, cmpDigitsJ zeroTerm (oddTerm b) cLtTerm⟩
  cmpEvenZero : ∀ a, D ⟨Γ, hs, cmpDigitsJ (evenTerm a) zeroTerm cGtTerm⟩
  cmpOddZero : ∀ a, D ⟨Γ, hs, cmpDigitsJ (oddTerm a) zeroTerm cGtTerm⟩
  cmpEvenEven : ∀ a b r, D ⟨Γ, hs, cmpDigitsJ a b r⟩ → D ⟨Γ, hs, cmpDigitsJ (evenTerm a) (evenTerm b) r⟩
  cmpOddOdd : ∀ a b r, D ⟨Γ, hs, cmpDigitsJ a b r⟩ → D ⟨Γ, hs, cmpDigitsJ (oddTerm a) (oddTerm b) r⟩
  cmpEvenOdd : ∀ a b r1 r2, D ⟨Γ, hs, cmpDigitsJ a b r1⟩ → D ⟨Γ, hs, cmpTieJ r1 cLtTerm r2⟩ →
    D ⟨Γ, hs, cmpDigitsJ (evenTerm a) (oddTerm b) r2⟩
  cmpOddEven : ∀ a b r1 r2, D ⟨Γ, hs, cmpDigitsJ a b r1⟩ → D ⟨Γ, hs, cmpTieJ r1 cGtTerm r2⟩ →
    D ⟨Γ, hs, cmpDigitsJ (oddTerm a) (evenTerm b) r2⟩
  cmpIsLtYes : D ⟨Γ, hs, cmpIsLtJ cLtTerm ttTerm⟩
  cmpIsLtEq : D ⟨Γ, hs, cmpIsLtJ cEqTerm ffTerm⟩
  cmpIsLtGt : D ⟨Γ, hs, cmpIsLtJ cGtTerm ffTerm⟩
  diffZero : ∀ a, D ⟨Γ, hs, differenceJ a zeroTerm a⟩
  diffEvenEven : ∀ a b c d, D ⟨Γ, hs, differenceJ a b c⟩ → D ⟨Γ, hs, doubledJ c d⟩ →
    D ⟨Γ, hs, differenceJ (evenTerm a) (evenTerm b) d⟩
  diffOddOdd : ∀ a b c d, D ⟨Γ, hs, differenceJ a b c⟩ → D ⟨Γ, hs, doubledJ c d⟩ →
    D ⟨Γ, hs, differenceJ (oddTerm a) (oddTerm b) d⟩
  diffOddEven : ∀ a b c, D ⟨Γ, hs, differenceJ a b c⟩ → D ⟨Γ, hs, differenceJ (oddTerm a) (evenTerm b) (oddTerm c)⟩
  diffEvenOdd : ∀ a b d c, D ⟨Γ, hs, previousJ a d⟩ → D ⟨Γ, hs, differenceJ d b c⟩ →
    D ⟨Γ, hs, differenceJ (evenTerm a) (oddTerm b) (oddTerm c)⟩
  prodZero : ∀ b, D ⟨Γ, hs, productJ zeroTerm b zeroTerm⟩
  prodEven : ∀ a b c d, D ⟨Γ, hs, productJ a b c⟩ → D ⟨Γ, hs, doubledJ c d⟩ →
    D ⟨Γ, hs, productJ (evenTerm a) b d⟩
  prodOdd : ∀ a b c d e, D ⟨Γ, hs, productJ a b c⟩ → D ⟨Γ, hs, doubledJ c d⟩ → D ⟨Γ, hs, sumJ d b e⟩ →
    D ⟨Γ, hs, productJ (oddTerm a) b e⟩

structure Group3Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  reducedDispatch : ∀ a b r bit out, D ⟨Γ, hs, cmpDigitsJ a b r⟩ → D ⟨Γ, hs, reducedStepJ r a b bit out⟩ →
    D ⟨Γ, hs, reducedJ a b bit out⟩
  reducedLt : ∀ a b, D ⟨Γ, hs, reducedStepJ cLtTerm a b offTerm a⟩
  reducedEq : ∀ a b, D ⟨Γ, hs, reducedStepJ cEqTerm a b onTerm zeroTerm⟩
  reducedGt : ∀ a b c, D ⟨Γ, hs, differenceJ a b c⟩ → D ⟨Γ, hs, reducedStepJ cGtTerm a b onTerm c⟩
  divModZero : ∀ b, D ⟨Γ, hs, divModDigitsJ zeroTerm b zeroTerm zeroTerm⟩
  divModEven : ∀ a b q r s i t p, D ⟨Γ, hs, divModDigitsJ a b q r⟩ → D ⟨Γ, hs, doubledJ r s⟩ →
    D ⟨Γ, hs, reducedJ s b i t⟩ → D ⟨Γ, hs, followsJ i q p⟩ → D ⟨Γ, hs, divModDigitsJ (evenTerm a) b p t⟩
  divModOdd : ∀ a b q r i t p, D ⟨Γ, hs, divModDigitsJ a b q r⟩ →
    D ⟨Γ, hs, reducedJ (oddTerm r) b i t⟩ → D ⟨Γ, hs, followsJ i q p⟩ → D ⟨Γ, hs, divModDigitsJ (oddTerm a) b p t⟩
  dwZeroAnyOn : ∀ j k b, D ⟨Γ, hs, digitwiseJ onTerm j k zeroTerm b b⟩
  dwZeroAnyOff : ∀ j k b, D ⟨Γ, hs, digitwiseJ offTerm j k zeroTerm b zeroTerm⟩
  dwEvenZeroOn : ∀ i k a, D ⟨Γ, hs, digitwiseJ i onTerm k (evenTerm a) zeroTerm (evenTerm a)⟩
  dwOddZeroOn : ∀ i k a, D ⟨Γ, hs, digitwiseJ i onTerm k (oddTerm a) zeroTerm (oddTerm a)⟩
  dwEvenZeroOff : ∀ i k a, D ⟨Γ, hs, digitwiseJ i offTerm k (evenTerm a) zeroTerm zeroTerm⟩
  dwOddZeroOff : ∀ i k a, D ⟨Γ, hs, digitwiseJ i offTerm k (oddTerm a) zeroTerm zeroTerm⟩
  dwEvenEven : ∀ i j k a b c d, D ⟨Γ, hs, digitwiseJ i j k a b c⟩ → D ⟨Γ, hs, followsJ offTerm c d⟩ →
    D ⟨Γ, hs, digitwiseJ i j k (evenTerm a) (evenTerm b) d⟩
  dwEvenOdd : ∀ i j k a b c d, D ⟨Γ, hs, digitwiseJ i j k a b c⟩ → D ⟨Γ, hs, followsJ i c d⟩ →
    D ⟨Γ, hs, digitwiseJ i j k (evenTerm a) (oddTerm b) d⟩
  dwOddEven : ∀ i j k a b c d, D ⟨Γ, hs, digitwiseJ i j k a b c⟩ → D ⟨Γ, hs, followsJ j c d⟩ →
    D ⟨Γ, hs, digitwiseJ i j k (oddTerm a) (evenTerm b) d⟩
  dwOddOdd : ∀ i j k a b c d, D ⟨Γ, hs, digitwiseJ i j k a b c⟩ → D ⟨Γ, hs, followsJ k c d⟩ →
    D ⟨Γ, hs, digitwiseJ i j k (oddTerm a) (oddTerm b) d⟩
  shiftLZero : ∀ k, D ⟨Γ, hs, shiftLDigitsJ zeroTerm k zeroTerm⟩
  shiftLEven : ∀ a k r, D ⟨Γ, hs, shiftLPosJ (evenTerm a) k r⟩ → D ⟨Γ, hs, shiftLDigitsJ (evenTerm a) k r⟩
  shiftLOdd : ∀ a k r, D ⟨Γ, hs, shiftLPosJ (oddTerm a) k r⟩ → D ⟨Γ, hs, shiftLDigitsJ (oddTerm a) k r⟩
  shiftLPosZero : ∀ a, D ⟨Γ, hs, shiftLPosJ a zeroTerm a⟩
  shiftLPosEven : ∀ a k k1 r, D ⟨Γ, hs, previousJ (evenTerm k) k1⟩ → D ⟨Γ, hs, shiftLPosJ (evenTerm a) k1 r⟩ →
    D ⟨Γ, hs, shiftLPosJ a (evenTerm k) r⟩
  shiftLPosOdd : ∀ a k k1 r, D ⟨Γ, hs, previousJ (oddTerm k) k1⟩ → D ⟨Γ, hs, shiftLPosJ (evenTerm a) k1 r⟩ →
    D ⟨Γ, hs, shiftLPosJ a (oddTerm k) r⟩
  shrZero : ∀ k, D ⟨Γ, hs, shiftRDigitsJ zeroTerm k zeroTerm⟩
  shrEvenZero : ∀ a, D ⟨Γ, hs, shiftRDigitsJ (evenTerm a) zeroTerm (evenTerm a)⟩
  shrOddZero : ∀ a, D ⟨Γ, hs, shiftRDigitsJ (oddTerm a) zeroTerm (oddTerm a)⟩
  shrEvenEven : ∀ a k k1 r, D ⟨Γ, hs, previousJ (evenTerm k) k1⟩ → D ⟨Γ, hs, shiftRDigitsJ a k1 r⟩ →
    D ⟨Γ, hs, shiftRDigitsJ (evenTerm a) (evenTerm k) r⟩
  shrEvenOdd : ∀ a k k1 r, D ⟨Γ, hs, previousJ (oddTerm k) k1⟩ → D ⟨Γ, hs, shiftRDigitsJ a k1 r⟩ →
    D ⟨Γ, hs, shiftRDigitsJ (evenTerm a) (oddTerm k) r⟩
  shrOddEven : ∀ a k k1 r, D ⟨Γ, hs, previousJ (evenTerm k) k1⟩ → D ⟨Γ, hs, shiftRDigitsJ a k1 r⟩ →
    D ⟨Γ, hs, shiftRDigitsJ (oddTerm a) (evenTerm k) r⟩
  shrOddOdd : ∀ a k k1 r, D ⟨Γ, hs, previousJ (oddTerm k) k1⟩ → D ⟨Γ, hs, shiftRDigitsJ a k1 r⟩ →
    D ⟨Γ, hs, shiftRDigitsJ (oddTerm a) (oddTerm k) r⟩
  bitLenZero : D ⟨Γ, hs, bitLenDigitsJ zeroTerm zeroTerm⟩
  bitLenEven : ∀ a n m, D ⟨Γ, hs, bitLenDigitsJ a n⟩ → D ⟨Γ, hs, followingJ n m⟩ →
    D ⟨Γ, hs, bitLenDigitsJ (evenTerm a) m⟩
  bitLenOdd : ∀ a n m, D ⟨Γ, hs, bitLenDigitsJ a n⟩ → D ⟨Γ, hs, followingJ n m⟩ →
    D ⟨Γ, hs, bitLenDigitsJ (oddTerm a) m⟩

structure Group4Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  mkPosZero : D ⟨Γ, hs, mkPosJ zeroTerm zZeroTerm⟩
  mkPosEven : ∀ d, D ⟨Γ, hs, mkPosJ (evenTerm d) (zPosTerm (evenTerm d))⟩
  mkPosOdd : ∀ d, D ⟨Γ, hs, mkPosJ (oddTerm d) (zPosTerm (oddTerm d))⟩
  mkNegZero : D ⟨Γ, hs, mkNegJ zeroTerm zZeroTerm⟩
  mkNegEven : ∀ d, D ⟨Γ, hs, mkNegJ (evenTerm d) (zNegTerm (evenTerm d))⟩
  mkNegOdd : ∀ d, D ⟨Γ, hs, mkNegJ (oddTerm d) (zNegTerm (oddTerm d))⟩
  zNegateZero : D ⟨Γ, hs, zNegateJ zZeroTerm zZeroTerm⟩
  zNegatePos : ∀ d, D ⟨Γ, hs, zNegateJ (zPosTerm d) (zNegTerm d)⟩
  zNegateNeg : ∀ d, D ⟨Γ, hs, zNegateJ (zNegTerm d) (zPosTerm d)⟩
  zAddDiffEq : ∀ a b, D ⟨Γ, hs, zAddDiffJ cEqTerm a b zZeroTerm⟩
  zAddDiffGt : ∀ a b c, D ⟨Γ, hs, differenceJ a b c⟩ → D ⟨Γ, hs, zAddDiffJ cGtTerm a b (zPosTerm c)⟩
  zAddDiffLt : ∀ a b c, D ⟨Γ, hs, differenceJ b a c⟩ → D ⟨Γ, hs, zAddDiffJ cLtTerm a b (zNegTerm c)⟩
  zAddZeroAny : ∀ b, D ⟨Γ, hs, zAddJ zZeroTerm b b⟩
  zAddPosZero : ∀ a, D ⟨Γ, hs, zAddJ (zPosTerm a) zZeroTerm (zPosTerm a)⟩
  zAddNegZero : ∀ a, D ⟨Γ, hs, zAddJ (zNegTerm a) zZeroTerm (zNegTerm a)⟩
  zAddPosPos : ∀ a b c, D ⟨Γ, hs, sumJ a b c⟩ → D ⟨Γ, hs, zAddJ (zPosTerm a) (zPosTerm b) (zPosTerm c)⟩
  zAddNegNeg : ∀ a b c, D ⟨Γ, hs, sumJ a b c⟩ → D ⟨Γ, hs, zAddJ (zNegTerm a) (zNegTerm b) (zNegTerm c)⟩
  zAddPosNeg : ∀ a b r out, D ⟨Γ, hs, cmpDigitsJ a b r⟩ → D ⟨Γ, hs, zAddDiffJ r a b out⟩ →
    D ⟨Γ, hs, zAddJ (zPosTerm a) (zNegTerm b) out⟩
  zAddNegPos : ∀ a b r out, D ⟨Γ, hs, cmpDigitsJ b a r⟩ → D ⟨Γ, hs, zAddDiffJ r b a out⟩ →
    D ⟨Γ, hs, zAddJ (zNegTerm a) (zPosTerm b) out⟩
  zSub : ∀ a b nb c, D ⟨Γ, hs, zNegateJ b nb⟩ → D ⟨Γ, hs, zAddJ a nb c⟩ → D ⟨Γ, hs, zSubJ a b c⟩
  zMulZeroAny : ∀ b, D ⟨Γ, hs, zMulJ zZeroTerm b zZeroTerm⟩
  zMulPosZero : ∀ a, D ⟨Γ, hs, zMulJ (zPosTerm a) zZeroTerm zZeroTerm⟩
  zMulNegZero : ∀ a, D ⟨Γ, hs, zMulJ (zNegTerm a) zZeroTerm zZeroTerm⟩
  zMulPosPos : ∀ a b c, D ⟨Γ, hs, productJ a b c⟩ → D ⟨Γ, hs, zMulJ (zPosTerm a) (zPosTerm b) (zPosTerm c)⟩
  zMulNegNeg : ∀ a b c, D ⟨Γ, hs, productJ a b c⟩ → D ⟨Γ, hs, zMulJ (zNegTerm a) (zNegTerm b) (zPosTerm c)⟩
  zMulPosNeg : ∀ a b c, D ⟨Γ, hs, productJ a b c⟩ → D ⟨Γ, hs, zMulJ (zPosTerm a) (zNegTerm b) (zNegTerm c)⟩
  zMulNegPos : ∀ a b c, D ⟨Γ, hs, productJ a b c⟩ → D ⟨Γ, hs, zMulJ (zNegTerm a) (zPosTerm b) (zNegTerm c)⟩
  zLessZeroZero : D ⟨Γ, hs, zLessJ zZeroTerm zZeroTerm ffTerm⟩
  zLessZeroPos : ∀ b, D ⟨Γ, hs, zLessJ zZeroTerm (zPosTerm b) ttTerm⟩
  zLessZeroNeg : ∀ b, D ⟨Γ, hs, zLessJ zZeroTerm (zNegTerm b) ffTerm⟩
  zLessPosZero : ∀ a, D ⟨Γ, hs, zLessJ (zPosTerm a) zZeroTerm ffTerm⟩
  zLessPosNeg : ∀ a b, D ⟨Γ, hs, zLessJ (zPosTerm a) (zNegTerm b) ffTerm⟩
  zLessNegZero : ∀ a, D ⟨Γ, hs, zLessJ (zNegTerm a) zZeroTerm ttTerm⟩
  zLessNegPos : ∀ a b, D ⟨Γ, hs, zLessJ (zNegTerm a) (zPosTerm b) ttTerm⟩
  zLessPosPos : ∀ a b r out, D ⟨Γ, hs, cmpDigitsJ a b r⟩ → D ⟨Γ, hs, cmpIsLtJ r out⟩ →
    D ⟨Γ, hs, zLessJ (zPosTerm a) (zPosTerm b) out⟩
  zLessNegNeg : ∀ a b r out, D ⟨Γ, hs, cmpDigitsJ b a r⟩ → D ⟨Γ, hs, cmpIsLtJ r out⟩ →
    D ⟨Γ, hs, zLessJ (zNegTerm a) (zNegTerm b) out⟩
  zDiff : ∀ a b, D ⟨Γ, hs, apartJ a b⟩ → D ⟨Γ, hs, zDifferentJ a b⟩

structure Group5Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  modFlipPosZero : ∀ y, D ⟨Γ, hs, modFlipPosJ zeroTerm y zZeroTerm⟩
  modFlipPosEven : ∀ r y rem, D ⟨Γ, hs, differenceJ y (evenTerm r) rem⟩ →
    D ⟨Γ, hs, modFlipPosJ (evenTerm r) y (zPosTerm rem)⟩
  modFlipPosOdd : ∀ r y rem, D ⟨Γ, hs, differenceJ y (oddTerm r) rem⟩ →
    D ⟨Γ, hs, modFlipPosJ (oddTerm r) y (zPosTerm rem)⟩
  modFlipNegZero : ∀ y, D ⟨Γ, hs, modFlipNegJ zeroTerm y zZeroTerm⟩
  modFlipNegEven : ∀ r y rem, D ⟨Γ, hs, differenceJ y (evenTerm r) rem⟩ →
    D ⟨Γ, hs, modFlipNegJ (evenTerm r) y (zNegTerm rem)⟩
  modFlipNegOdd : ∀ r y rem, D ⟨Γ, hs, differenceJ y (oddTerm r) rem⟩ →
    D ⟨Γ, hs, modFlipNegJ (oddTerm r) y (zNegTerm rem)⟩
  zModByZero : ∀ a, D ⟨Γ, hs, zModJ a zZeroTerm zNoneTerm⟩
  zModZeroPos : ∀ y, D ⟨Γ, hs, zModJ zZeroTerm (zPosTerm y) (zSomeTerm zZeroTerm)⟩
  zModZeroNeg : ∀ y, D ⟨Γ, hs, zModJ zZeroTerm (zNegTerm y) (zSomeTerm zZeroTerm)⟩
  zModPosPos : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, mkPosJ r out⟩ →
    D ⟨Γ, hs, zModJ (zPosTerm x) (zPosTerm y) (zSomeTerm out)⟩
  zModNegPos : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, modFlipPosJ r y out⟩ →
    D ⟨Γ, hs, zModJ (zNegTerm x) (zPosTerm y) (zSomeTerm out)⟩
  zModPosNeg : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, modFlipNegJ r y out⟩ →
    D ⟨Γ, hs, zModJ (zPosTerm x) (zNegTerm y) (zSomeTerm out)⟩
  zModNegNeg : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, mkNegJ r out⟩ →
    D ⟨Γ, hs, zModJ (zNegTerm x) (zNegTerm y) (zSomeTerm out)⟩
  exactPosZero : ∀ q out, D ⟨Γ, hs, mkPosJ q out⟩ → D ⟨Γ, hs, exactPosJ q zeroTerm (zSomeTerm out)⟩
  exactPosEven : ∀ q r, D ⟨Γ, hs, exactPosJ q (evenTerm r) zNoneTerm⟩
  exactPosOdd : ∀ q r, D ⟨Γ, hs, exactPosJ q (oddTerm r) zNoneTerm⟩
  exactNegZero : ∀ q out, D ⟨Γ, hs, mkNegJ q out⟩ → D ⟨Γ, hs, exactNegJ q zeroTerm (zSomeTerm out)⟩
  exactNegEven : ∀ q r, D ⟨Γ, hs, exactNegJ q (evenTerm r) zNoneTerm⟩
  exactNegOdd : ∀ q r, D ⟨Γ, hs, exactNegJ q (oddTerm r) zNoneTerm⟩
  zDivByZero : ∀ a, D ⟨Γ, hs, zExactDivJ a zZeroTerm zNoneTerm⟩
  zDivZeroPos : ∀ y, D ⟨Γ, hs, zExactDivJ zZeroTerm (zPosTerm y) (zSomeTerm zZeroTerm)⟩
  zDivZeroNeg : ∀ y, D ⟨Γ, hs, zExactDivJ zZeroTerm (zNegTerm y) (zSomeTerm zZeroTerm)⟩
  zDivPosPos : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, exactPosJ q r out⟩ →
    D ⟨Γ, hs, zExactDivJ (zPosTerm x) (zPosTerm y) out⟩
  zDivNegNeg : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, exactPosJ q r out⟩ →
    D ⟨Γ, hs, zExactDivJ (zNegTerm x) (zNegTerm y) out⟩
  zDivPosNeg : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, exactNegJ q r out⟩ →
    D ⟨Γ, hs, zExactDivJ (zPosTerm x) (zNegTerm y) out⟩
  zDivNegPos : ∀ x y q r out, D ⟨Γ, hs, divModDigitsJ x y q r⟩ → D ⟨Γ, hs, exactNegJ q r out⟩ →
    D ⟨Γ, hs, zExactDivJ (zNegTerm x) (zPosTerm y) out⟩

structure Group6Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  zAndZeroZero : D ⟨Γ, hs, zAndJ zZeroTerm zZeroTerm zZeroTerm⟩
  zAndZeroPos : ∀ b, D ⟨Γ, hs, zAndJ zZeroTerm (zPosTerm b) zZeroTerm⟩
  zAndZeroNeg : ∀ b, D ⟨Γ, hs, zAndJ zZeroTerm (zNegTerm b) zZeroTerm⟩
  zAndPosZero : ∀ a, D ⟨Γ, hs, zAndJ (zPosTerm a) zZeroTerm zZeroTerm⟩
  zAndNegZero : ∀ a, D ⟨Γ, hs, zAndJ (zNegTerm a) zZeroTerm zZeroTerm⟩
  zAndPosPos : ∀ a b c out, D ⟨Γ, hs, digitwiseJ offTerm offTerm onTerm a b c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zAndJ (zPosTerm a) (zPosTerm b) out⟩
  zAndNegPos : ∀ a b a1 c out, D ⟨Γ, hs, previousJ a a1⟩ →
    D ⟨Γ, hs, digitwiseJ onTerm offTerm offTerm a1 b c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zAndJ (zNegTerm a) (zPosTerm b) out⟩
  zAndPosNeg : ∀ a b b1 c out, D ⟨Γ, hs, previousJ b b1⟩ →
    D ⟨Γ, hs, digitwiseJ offTerm onTerm offTerm a b1 c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zAndJ (zPosTerm a) (zNegTerm b) out⟩
  zAndNegNeg : ∀ a b a1 b1 c c1, D ⟨Γ, hs, previousJ a a1⟩ → D ⟨Γ, hs, previousJ b b1⟩ →
    D ⟨Γ, hs, digitwiseJ onTerm onTerm onTerm a1 b1 c⟩ → D ⟨Γ, hs, followingJ c c1⟩ →
    D ⟨Γ, hs, zAndJ (zNegTerm a) (zNegTerm b) (zNegTerm c1)⟩
  zOrZeroZero : D ⟨Γ, hs, zOrJ zZeroTerm zZeroTerm zZeroTerm⟩
  zOrZeroPos : ∀ b, D ⟨Γ, hs, zOrJ zZeroTerm (zPosTerm b) (zPosTerm b)⟩
  zOrZeroNeg : ∀ b, D ⟨Γ, hs, zOrJ zZeroTerm (zNegTerm b) (zNegTerm b)⟩
  zOrPosZero : ∀ a, D ⟨Γ, hs, zOrJ (zPosTerm a) zZeroTerm (zPosTerm a)⟩
  zOrNegZero : ∀ a, D ⟨Γ, hs, zOrJ (zNegTerm a) zZeroTerm (zNegTerm a)⟩
  zOrPosPos : ∀ a b c out, D ⟨Γ, hs, digitwiseJ onTerm onTerm onTerm a b c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zOrJ (zPosTerm a) (zPosTerm b) out⟩
  zOrNegPos : ∀ a b a1 c c1, D ⟨Γ, hs, previousJ a a1⟩ →
    D ⟨Γ, hs, digitwiseJ offTerm onTerm offTerm a1 b c⟩ → D ⟨Γ, hs, followingJ c c1⟩ →
    D ⟨Γ, hs, zOrJ (zNegTerm a) (zPosTerm b) (zNegTerm c1)⟩
  zOrPosNeg : ∀ a b b1 c c1, D ⟨Γ, hs, previousJ b b1⟩ →
    D ⟨Γ, hs, digitwiseJ onTerm offTerm offTerm a b1 c⟩ → D ⟨Γ, hs, followingJ c c1⟩ →
    D ⟨Γ, hs, zOrJ (zPosTerm a) (zNegTerm b) (zNegTerm c1)⟩
  zOrNegNeg : ∀ a b a1 b1 c c1, D ⟨Γ, hs, previousJ a a1⟩ → D ⟨Γ, hs, previousJ b b1⟩ →
    D ⟨Γ, hs, digitwiseJ offTerm offTerm onTerm a1 b1 c⟩ → D ⟨Γ, hs, followingJ c c1⟩ →
    D ⟨Γ, hs, zOrJ (zNegTerm a) (zNegTerm b) (zNegTerm c1)⟩
  zXorZeroZero : D ⟨Γ, hs, zXorJ zZeroTerm zZeroTerm zZeroTerm⟩
  zXorZeroPos : ∀ b, D ⟨Γ, hs, zXorJ zZeroTerm (zPosTerm b) (zPosTerm b)⟩
  zXorZeroNeg : ∀ b, D ⟨Γ, hs, zXorJ zZeroTerm (zNegTerm b) (zNegTerm b)⟩
  zXorPosZero : ∀ a, D ⟨Γ, hs, zXorJ (zPosTerm a) zZeroTerm (zPosTerm a)⟩
  zXorNegZero : ∀ a, D ⟨Γ, hs, zXorJ (zNegTerm a) zZeroTerm (zNegTerm a)⟩
  zXorPosPos : ∀ a b c out, D ⟨Γ, hs, digitwiseJ onTerm onTerm offTerm a b c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zXorJ (zPosTerm a) (zPosTerm b) out⟩
  zXorNegPos : ∀ a b a1 c c1, D ⟨Γ, hs, previousJ a a1⟩ →
    D ⟨Γ, hs, digitwiseJ onTerm onTerm offTerm a1 b c⟩ → D ⟨Γ, hs, followingJ c c1⟩ →
    D ⟨Γ, hs, zXorJ (zNegTerm a) (zPosTerm b) (zNegTerm c1)⟩
  zXorPosNeg : ∀ a b b1 c c1, D ⟨Γ, hs, previousJ b b1⟩ →
    D ⟨Γ, hs, digitwiseJ onTerm onTerm offTerm a b1 c⟩ → D ⟨Γ, hs, followingJ c c1⟩ →
    D ⟨Γ, hs, zXorJ (zPosTerm a) (zNegTerm b) (zNegTerm c1)⟩
  zXorNegNeg : ∀ a b a1 b1 c out, D ⟨Γ, hs, previousJ a a1⟩ → D ⟨Γ, hs, previousJ b b1⟩ →
    D ⟨Γ, hs, digitwiseJ onTerm onTerm offTerm a1 b1 c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zXorJ (zNegTerm a) (zNegTerm b) out⟩

structure Group7Closed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  zShlNegCount : ∀ a k, D ⟨Γ, hs, zShiftLJ a (zNegTerm k) zNoneTerm⟩
  zShlZeroZero : D ⟨Γ, hs, zShiftLJ zZeroTerm zZeroTerm (zSomeTerm zZeroTerm)⟩
  zShlZeroPos : ∀ k, D ⟨Γ, hs, zShiftLJ zZeroTerm (zPosTerm k) (zSomeTerm zZeroTerm)⟩
  zShlPosZero : ∀ a, D ⟨Γ, hs, zShiftLJ (zPosTerm a) zZeroTerm (zSomeTerm (zPosTerm a))⟩
  zShlPosPos : ∀ a k c out, D ⟨Γ, hs, shiftLDigitsJ a k c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zShiftLJ (zPosTerm a) (zPosTerm k) (zSomeTerm out)⟩
  zShlNegZero : ∀ a, D ⟨Γ, hs, zShiftLJ (zNegTerm a) zZeroTerm (zSomeTerm (zNegTerm a))⟩
  zShlNegPos : ∀ a k c out, D ⟨Γ, hs, shiftLDigitsJ a k c⟩ → D ⟨Γ, hs, mkNegJ c out⟩ →
    D ⟨Γ, hs, zShiftLJ (zNegTerm a) (zPosTerm k) (zSomeTerm out)⟩
  zShrNegCount : ∀ a k, D ⟨Γ, hs, zShiftRJ a (zNegTerm k) zNoneTerm⟩
  zShrZeroZero : D ⟨Γ, hs, zShiftRJ zZeroTerm zZeroTerm (zSomeTerm zZeroTerm)⟩
  zShrZeroPos : ∀ k, D ⟨Γ, hs, zShiftRJ zZeroTerm (zPosTerm k) (zSomeTerm zZeroTerm)⟩
  zShrPosZero : ∀ a, D ⟨Γ, hs, zShiftRJ (zPosTerm a) zZeroTerm (zSomeTerm (zPosTerm a))⟩
  zShrPosPos : ∀ a k c out, D ⟨Γ, hs, shiftRDigitsJ a k c⟩ → D ⟨Γ, hs, mkPosJ c out⟩ →
    D ⟨Γ, hs, zShiftRJ (zPosTerm a) (zPosTerm k) (zSomeTerm out)⟩
  zShrNegZero : ∀ a, D ⟨Γ, hs, zShiftRJ (zNegTerm a) zZeroTerm (zSomeTerm (zNegTerm a))⟩
  zShrNegPos : ∀ a k a1 c c1, D ⟨Γ, hs, previousJ a a1⟩ → D ⟨Γ, hs, shiftRDigitsJ a1 k c⟩ →
    D ⟨Γ, hs, followingJ c c1⟩ → D ⟨Γ, hs, zShiftRJ (zNegTerm a) (zPosTerm k) (zSomeTerm (zNegTerm c1))⟩
  zBitLenZero : D ⟨Γ, hs, zBitLenJ zZeroTerm zZeroTerm⟩
  zBitLenPos : ∀ a n out, D ⟨Γ, hs, bitLenDigitsJ a n⟩ → D ⟨Γ, hs, mkPosJ n out⟩ →
    D ⟨Γ, hs, zBitLenJ (zPosTerm a) out⟩
  zBitLenNeg : ∀ a n out, D ⟨Γ, hs, bitLenDigitsJ a n⟩ → D ⟨Γ, hs, mkPosJ n out⟩ →
    D ⟨Γ, hs, zBitLenJ (zNegTerm a) out⟩
  textAppendNil : ∀ b, D ⟨Γ, hs, textAppendJ tNilTerm b b⟩
  textAppendCons : ∀ c a b r, D ⟨Γ, hs, textAppendJ a b r⟩ →
    D ⟨Γ, hs, textAppendJ (tConsTerm c a) b (tConsTerm c r)⟩
  textDiff : ∀ a b, D ⟨Γ, hs, apartJ a b⟩ → D ⟨Γ, hs, textDifferentJ a b⟩
  textLenNil : D ⟨Γ, hs, textLenDigitsJ tNilTerm zeroTerm⟩
  textLenCons : ∀ c r n m, D ⟨Γ, hs, textLenDigitsJ r n⟩ → D ⟨Γ, hs, followingJ n m⟩ →
    D ⟨Γ, hs, textLenDigitsJ (tConsTerm c r) m⟩
  textLen : ∀ t n z, D ⟨Γ, hs, textLenDigitsJ t n⟩ → D ⟨Γ, hs, mkPosJ n z⟩ → D ⟨Γ, hs, textLenJ t z⟩

/-! ### Unpacking `KeptBy` into typed rule closures for each group -/

theorem group1Closed_of_kept (kept : ∀ c ∈ group1Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group1Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group1Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩ := all
  exact
    { followingZero := ht.mp r0
      followingEven := fun n => ht.mp (r1 n)
      followingOdd := fun n m p => ht.mp (r2 n m (ht.mpr p))
      previousOne := ht.mp r3
      previousOddEven := fun n => ht.mp (r4 n)
      previousOddOdd := fun n => ht.mp (r5 n)
      previousEven := fun m n p => ht.mp (r6 m n (ht.mpr p))
      doubledZero := ht.mp r7
      doubledEven := fun n => ht.mp (r8 n)
      doubledOdd := fun n => ht.mp (r9 n)
      followsOn := fun n => ht.mp (r10 n)
      followsOffZero := ht.mp r11
      followsOffEven := fun n => ht.mp (r12 n)
      followsOffOdd := fun n => ht.mp (r13 n)
      sumZeroAny := fun b => ht.mp (r14 b)
      sumEvenZero := fun a => ht.mp (r15 a)
      sumOddZero := fun a => ht.mp (r16 a)
      sumEvenEven := fun a b c p => ht.mp (r17 a b c (ht.mpr p))
      sumEvenOdd := fun a b c p => ht.mp (r18 a b c (ht.mpr p))
      sumOddEven := fun a b c p => ht.mp (r19 a b c (ht.mpr p))
      sumOddOdd := fun a b c d p1 p2 => ht.mp (r20 a b c d ⟨ht.mpr p1, ht.mpr p2⟩) }

theorem group2Closed_of_kept (kept : ∀ c ∈ group2Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group2Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group2Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22⟩ := all
  exact
    { cmpTieEq := fun t => ht.mp (r0 t)
      cmpTieLt := fun t => ht.mp (r1 t)
      cmpTieGt := fun t => ht.mp (r2 t)
      cmpZeroZero := ht.mp r3
      cmpZeroEven := fun b => ht.mp (r4 b)
      cmpZeroOdd := fun b => ht.mp (r5 b)
      cmpEvenZero := fun a => ht.mp (r6 a)
      cmpOddZero := fun a => ht.mp (r7 a)
      cmpEvenEven := fun a b r p => ht.mp (r8 a b r (ht.mpr p))
      cmpOddOdd := fun a b r p => ht.mp (r9 a b r (ht.mpr p))
      cmpEvenOdd := fun a b r1 r2 p1 p2 => ht.mp (r10 a b r1 r2 ⟨ht.mpr p1, ht.mpr p2⟩)
      cmpOddEven := fun a b r1 r2 p1 p2 => ht.mp (r11 a b r1 r2 ⟨ht.mpr p1, ht.mpr p2⟩)
      cmpIsLtYes := ht.mp r12
      cmpIsLtEq := ht.mp r13
      cmpIsLtGt := ht.mp r14
      diffZero := fun a => ht.mp (r15 a)
      diffEvenEven := fun a b c d p1 p2 => ht.mp (r16 a b c d ⟨ht.mpr p1, ht.mpr p2⟩)
      diffOddOdd := fun a b c d p1 p2 => ht.mp (r17 a b c d ⟨ht.mpr p1, ht.mpr p2⟩)
      diffOddEven := fun a b c p => ht.mp (r18 a b c (ht.mpr p))
      diffEvenOdd := fun a b d c p1 p2 => ht.mp (r19 a b d c ⟨ht.mpr p1, ht.mpr p2⟩)
      prodZero := fun b => ht.mp (r20 b)
      prodEven := fun a b c d p1 p2 => ht.mp (r21 a b c d ⟨ht.mpr p1, ht.mpr p2⟩)
      prodOdd := fun a b c d e p1 p2 p3 => ht.mp (r22 a b c d e ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩) }

theorem group3Closed_of_kept (kept : ∀ c ∈ group3Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group3Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group3Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
          r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32⟩ := all
  exact
    { reducedDispatch := fun a b r bit out p1 p2 => ht.mp (r0 a b r bit out ⟨ht.mpr p1, ht.mpr p2⟩)
      reducedLt := fun a b => ht.mp (r1 a b)
      reducedEq := fun a b => ht.mp (r2 a b)
      reducedGt := fun a b c p => ht.mp (r3 a b c (ht.mpr p))
      divModZero := fun b => ht.mp (r4 b)
      divModEven := fun a b q r s i t p p1 p2 p3 p4 =>
        ht.mp (r5 a b q r s i t p ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3, ht.mpr p4⟩)
      divModOdd := fun a b q r i t p p1 p2 p3 =>
        ht.mp (r6 a b q r i t p ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      dwZeroAnyOn := fun j k b => ht.mp (r7 j k b)
      dwZeroAnyOff := fun j k b => ht.mp (r8 j k b)
      dwEvenZeroOn := fun i k a => ht.mp (r9 i k a)
      dwOddZeroOn := fun i k a => ht.mp (r10 i k a)
      dwEvenZeroOff := fun i k a => ht.mp (r11 i k a)
      dwOddZeroOff := fun i k a => ht.mp (r12 i k a)
      dwEvenEven := fun i j k a b c d p1 p2 => ht.mp (r13 i j k a b c d ⟨ht.mpr p1, ht.mpr p2⟩)
      dwEvenOdd := fun i j k a b c d p1 p2 => ht.mp (r14 i j k a b c d ⟨ht.mpr p1, ht.mpr p2⟩)
      dwOddEven := fun i j k a b c d p1 p2 => ht.mp (r15 i j k a b c d ⟨ht.mpr p1, ht.mpr p2⟩)
      dwOddOdd := fun i j k a b c d p1 p2 => ht.mp (r16 i j k a b c d ⟨ht.mpr p1, ht.mpr p2⟩)
      shiftLZero := fun k => ht.mp (r17 k)
      shiftLEven := fun a k r p => ht.mp (r18 a k r (ht.mpr p))
      shiftLOdd := fun a k r p => ht.mp (r19 a k r (ht.mpr p))
      shiftLPosZero := fun a => ht.mp (r20 a)
      shiftLPosEven := fun a k k1 r p1 p2 => ht.mp (r21 a k k1 r ⟨ht.mpr p1, ht.mpr p2⟩)
      shiftLPosOdd := fun a k k1 r p1 p2 => ht.mp (r22 a k k1 r ⟨ht.mpr p1, ht.mpr p2⟩)
      shrZero := fun k => ht.mp (r23 k)
      shrEvenZero := fun a => ht.mp (r24 a)
      shrOddZero := fun a => ht.mp (r25 a)
      shrEvenEven := fun a k k1 r p1 p2 => ht.mp (r26 a k k1 r ⟨ht.mpr p1, ht.mpr p2⟩)
      shrEvenOdd := fun a k k1 r p1 p2 => ht.mp (r27 a k k1 r ⟨ht.mpr p1, ht.mpr p2⟩)
      shrOddEven := fun a k k1 r p1 p2 => ht.mp (r28 a k k1 r ⟨ht.mpr p1, ht.mpr p2⟩)
      shrOddOdd := fun a k k1 r p1 p2 => ht.mp (r29 a k k1 r ⟨ht.mpr p1, ht.mpr p2⟩)
      bitLenZero := ht.mp r30
      bitLenEven := fun a n m p1 p2 => ht.mp (r31 a n m ⟨ht.mpr p1, ht.mpr p2⟩)
      bitLenOdd := fun a n m p1 p2 => ht.mp (r32 a n m ⟨ht.mpr p1, ht.mpr p2⟩) }

theorem group4Closed_of_kept (kept : ∀ c ∈ group4Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group4Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group4Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
          r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36⟩ := all
  exact
    { mkPosZero := ht.mp r0
      mkPosEven := fun d => ht.mp (r1 d)
      mkPosOdd := fun d => ht.mp (r2 d)
      mkNegZero := ht.mp r3
      mkNegEven := fun d => ht.mp (r4 d)
      mkNegOdd := fun d => ht.mp (r5 d)
      zNegateZero := ht.mp r6
      zNegatePos := fun d => ht.mp (r7 d)
      zNegateNeg := fun d => ht.mp (r8 d)
      zAddDiffEq := fun a b => ht.mp (r9 a b)
      zAddDiffGt := fun a b c p => ht.mp (r10 a b c (ht.mpr p))
      zAddDiffLt := fun a b c p => ht.mp (r11 a b c (ht.mpr p))
      zAddZeroAny := fun b => ht.mp (r12 b)
      zAddPosZero := fun a => ht.mp (r13 a)
      zAddNegZero := fun a => ht.mp (r14 a)
      zAddPosPos := fun a b c p => ht.mp (r15 a b c (ht.mpr p))
      zAddNegNeg := fun a b c p => ht.mp (r16 a b c (ht.mpr p))
      zAddPosNeg := fun a b r out p1 p2 => ht.mp (r17 a b r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zAddNegPos := fun a b r out p1 p2 => ht.mp (r18 a b r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zSub := fun a b nb c p1 p2 => ht.mp (r19 a b nb c ⟨ht.mpr p1, ht.mpr p2⟩)
      zMulZeroAny := fun b => ht.mp (r20 b)
      zMulPosZero := fun a => ht.mp (r21 a)
      zMulNegZero := fun a => ht.mp (r22 a)
      zMulPosPos := fun a b c p => ht.mp (r23 a b c (ht.mpr p))
      zMulNegNeg := fun a b c p => ht.mp (r24 a b c (ht.mpr p))
      zMulPosNeg := fun a b c p => ht.mp (r25 a b c (ht.mpr p))
      zMulNegPos := fun a b c p => ht.mp (r26 a b c (ht.mpr p))
      zLessZeroZero := ht.mp r27
      zLessZeroPos := fun b => ht.mp (r28 b)
      zLessZeroNeg := fun b => ht.mp (r29 b)
      zLessPosZero := fun a => ht.mp (r30 a)
      zLessPosNeg := fun a b => ht.mp (r31 a b)
      zLessNegZero := fun a => ht.mp (r32 a)
      zLessNegPos := fun a b => ht.mp (r33 a b)
      zLessPosPos := fun a b r out p1 p2 => ht.mp (r34 a b r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zLessNegNeg := fun a b r out p1 p2 => ht.mp (r35 a b r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zDiff := fun a b p => ht.mp (r36 a b (ht.mpr p)) }

theorem group5Closed_of_kept (kept : ∀ c ∈ group5Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group5Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group5Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
          r20, r21, r22, r23, r24, r25⟩ := all
  exact
    { modFlipPosZero := fun y => ht.mp (r0 y)
      modFlipPosEven := fun r y rem p => ht.mp (r1 r y rem (ht.mpr p))
      modFlipPosOdd := fun r y rem p => ht.mp (r2 r y rem (ht.mpr p))
      modFlipNegZero := fun y => ht.mp (r3 y)
      modFlipNegEven := fun r y rem p => ht.mp (r4 r y rem (ht.mpr p))
      modFlipNegOdd := fun r y rem p => ht.mp (r5 r y rem (ht.mpr p))
      zModByZero := fun a => ht.mp (r6 a)
      zModZeroPos := fun y => ht.mp (r7 y)
      zModZeroNeg := fun y => ht.mp (r8 y)
      zModPosPos := fun x y q r out p1 p2 => ht.mp (r9 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zModNegPos := fun x y q r out p1 p2 => ht.mp (r10 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zModPosNeg := fun x y q r out p1 p2 => ht.mp (r11 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zModNegNeg := fun x y q r out p1 p2 => ht.mp (r12 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩)
      exactPosZero := fun q out p => ht.mp (r13 q out (ht.mpr p))
      exactPosEven := fun q r => ht.mp (r14 q r)
      exactPosOdd := fun q r => ht.mp (r15 q r)
      exactNegZero := fun q out p => ht.mp (r16 q out (ht.mpr p))
      exactNegEven := fun q r => ht.mp (r17 q r)
      exactNegOdd := fun q r => ht.mp (r18 q r)
      zDivByZero := fun a => ht.mp (r19 a)
      zDivZeroPos := fun y => ht.mp (r20 y)
      zDivZeroNeg := fun y => ht.mp (r21 y)
      zDivPosPos := fun x y q r out p1 p2 => ht.mp (r22 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zDivNegNeg := fun x y q r out p1 p2 => ht.mp (r23 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zDivPosNeg := fun x y q r out p1 p2 => ht.mp (r24 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩)
      zDivNegPos := fun x y q r out p1 p2 => ht.mp (r25 x y q r out ⟨ht.mpr p1, ht.mpr p2⟩) }

theorem group6Closed_of_kept (kept : ∀ c ∈ group6Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group6Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group6Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
          r20, r21, r22, r23, r24, r25, r26⟩ := all
  exact
    { zAndZeroZero := ht.mp r0
      zAndZeroPos := fun b => ht.mp (r1 b)
      zAndZeroNeg := fun b => ht.mp (r2 b)
      zAndPosZero := fun a => ht.mp (r3 a)
      zAndNegZero := fun a => ht.mp (r4 a)
      zAndPosPos := fun a b c out p1 p2 => ht.mp (r5 a b c out ⟨ht.mpr p1, ht.mpr p2⟩)
      zAndNegPos := fun a b a1 c out p1 p2 p3 => ht.mp (r6 a b a1 c out ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      zAndPosNeg := fun a b b1 c out p1 p2 p3 => ht.mp (r7 a b b1 c out ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      zAndNegNeg := fun a b a1 b1 c c1 p1 p2 p3 p4 =>
        ht.mp (r8 a b a1 b1 c c1 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3, ht.mpr p4⟩)
      zOrZeroZero := ht.mp r9
      zOrZeroPos := fun b => ht.mp (r10 b)
      zOrZeroNeg := fun b => ht.mp (r11 b)
      zOrPosZero := fun a => ht.mp (r12 a)
      zOrNegZero := fun a => ht.mp (r13 a)
      zOrPosPos := fun a b c out p1 p2 => ht.mp (r14 a b c out ⟨ht.mpr p1, ht.mpr p2⟩)
      zOrNegPos := fun a b a1 c c1 p1 p2 p3 => ht.mp (r15 a b a1 c c1 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      zOrPosNeg := fun a b b1 c c1 p1 p2 p3 => ht.mp (r16 a b b1 c c1 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      zOrNegNeg := fun a b a1 b1 c c1 p1 p2 p3 p4 =>
        ht.mp (r17 a b a1 b1 c c1 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3, ht.mpr p4⟩)
      zXorZeroZero := ht.mp r18
      zXorZeroPos := fun b => ht.mp (r19 b)
      zXorZeroNeg := fun b => ht.mp (r20 b)
      zXorPosZero := fun a => ht.mp (r21 a)
      zXorNegZero := fun a => ht.mp (r22 a)
      zXorPosPos := fun a b c out p1 p2 => ht.mp (r23 a b c out ⟨ht.mpr p1, ht.mpr p2⟩)
      zXorNegPos := fun a b a1 c c1 p1 p2 p3 => ht.mp (r24 a b a1 c c1 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      zXorPosNeg := fun a b b1 c c1 p1 p2 p3 => ht.mp (r25 a b b1 c c1 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      zXorNegNeg := fun a b a1 b1 c out p1 p2 p3 p4 =>
        ht.mp (r26 a b a1 b1 c out ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3, ht.mpr p4⟩) }

theorem group7Closed_of_kept (kept : ∀ c ∈ group7Codes, c.KeptBy numbers X M (Recorded D))
    (hs : Facts Judged B Γ) : Group7Closed D hs := by
  have all := (kept_sub_iff (X := X) (M := M) (D := D) (by decide +kernel)).mp kept hs
  clear kept
  written_out_group group7Codes
  have ht {j : J B Γ} := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
          r20, r21, r22⟩ := all
  exact
    { zShlNegCount := fun a k => ht.mp (r0 a k)
      zShlZeroZero := ht.mp r1
      zShlZeroPos := fun k => ht.mp (r2 k)
      zShlPosZero := fun a => ht.mp (r3 a)
      zShlPosPos := fun a k c out p1 p2 => ht.mp (r4 a k c out ⟨ht.mpr p1, ht.mpr p2⟩)
      zShlNegZero := fun a => ht.mp (r5 a)
      zShlNegPos := fun a k c out p1 p2 => ht.mp (r6 a k c out ⟨ht.mpr p1, ht.mpr p2⟩)
      zShrNegCount := fun a k => ht.mp (r7 a k)
      zShrZeroZero := ht.mp r8
      zShrZeroPos := fun k => ht.mp (r9 k)
      zShrPosZero := fun a => ht.mp (r10 a)
      zShrPosPos := fun a k c out p1 p2 => ht.mp (r11 a k c out ⟨ht.mpr p1, ht.mpr p2⟩)
      zShrNegZero := fun a => ht.mp (r12 a)
      zShrNegPos := fun a k a1 c c1 p1 p2 p3 => ht.mp (r13 a k a1 c c1 ⟨ht.mpr p1, ht.mpr p2, ht.mpr p3⟩)
      zBitLenZero := ht.mp r14
      zBitLenPos := fun a n out p1 p2 => ht.mp (r15 a n out ⟨ht.mpr p1, ht.mpr p2⟩)
      zBitLenNeg := fun a n out p1 p2 => ht.mp (r16 a n out ⟨ht.mpr p1, ht.mpr p2⟩)
      textAppendNil := fun b => ht.mp (r17 b)
      textAppendCons := fun c a b r p => ht.mp (r18 c a b r (ht.mpr p))
      textDiff := fun a b p => ht.mp (r19 a b (ht.mpr p))
      textLenNil := ht.mp r20
      textLenCons := fun c r n m p1 p2 => ht.mp (r21 c r n m ⟨ht.mpr p1, ht.mpr p2⟩)
      textLen := fun t n z p1 p2 => ht.mp (r22 t n z ⟨ht.mpr p1, ht.mpr p2⟩) }

/-- Combined rule closure of `D` at context `Γ` and hypotheses `hs`. -/
structure AllGroupsClosed (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  g1 : Group1Closed D hs
  g2 : Group2Closed D hs
  g3 : Group3Closed D hs
  g4 : Group4Closed D hs
  g5 : Group5Closed D hs
  g6 : Group6Closed D hs
  g7 : Group7Closed D hs

set_option smartUnfolding false in
theorem allGroupsClosed_of_closed (X : Places V) (M : Places B.Names)
    (hclosed : (pageOf text).Closed B D) (hs : Facts Judged B Γ) : AllGroupsClosed D hs := by
  have hkept : ∀ c ∈ codes, c.KeptBy numbers X M (Recorded D) := by
    have h := ((closed_text_iff (F := formers) (X := X) (M := M) (readings_found text_coded.1)).mp hclosed).2
    rwa [text_coded.2] at h
  rw [codes_eq_groups] at hkept
  refine
    { g1 := group1Closed_of_kept (fun c hc => hkept c (List.mem_append_left _ hc)) hs
      g2 := group2Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_left _ hc))) hs
      g3 := group3Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))) hs
      g4 := group4Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))))) hs
      g5 := group5Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc)))))) hs
      g6 := group6Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))))))) hs
      g7 := group7Closed_of_kept (fun c hc => hkept c (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hc))))))) hs }

/-! ### Completeness proofs for all 43 judgments -/

section ClosedCompleteness
variable {hs : Facts Judged B Γ} (G : AllGroupsClosed D hs)
include G

theorem closed_following (m : Nat) : D ⟨Γ, hs, followingJ (numeral m) (numeral (m + 1))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [numeral_zero, Nat.zero_add, numeral_one]; exact G.g1.followingZero
  | even k hk _ => rw [numeral_even hk, numeral_odd]; exact G.g1.followingEven (numeral k)
  | odd k ih =>
      rw [numeral_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, numeral_even (Nat.succ_ne_zero k)]
      exact G.g1.followingOdd _ _ ih

theorem closed_previous {m : Nat} (hm : m ≠ 0) : D ⟨Γ, hs, previousJ (numeral m) (numeral (m - 1))⟩ := by
  induction m using Digits.cases_digits with
  | zero => exact (hm rfl).elim
  | even k hk ih =>
      rw [numeral_even hk, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, numeral_odd]
      exact G.g1.previousEven _ _ (ih hk)
  | odd k _ =>
      rw [numeral_odd, show 2 * k + 1 - 1 = 2 * k by omega]
      induction k using Digits.cases_digits with
      | zero => rw [numeral_zero]; exact G.g1.previousOne
      | even j hj _ =>
          rw [numeral_even hj, numeral_even (by omega : 2 * j ≠ 0), numeral_even hj]
          exact G.g1.previousOddEven (numeral j)
      | odd j _ =>
          rw [numeral_odd, numeral_even (by omega : 2 * j + 1 ≠ 0), numeral_odd]
          exact G.g1.previousOddOdd (numeral j)

theorem closed_doubled (m : Nat) : D ⟨Γ, hs, doubledJ (numeral m) (numeral (2 * m))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [Nat.mul_zero, numeral_zero]; exact G.g1.doubledZero
  | even k hk _ =>
      rw [numeral_even hk, numeral_even (by omega : 2 * k ≠ 0), numeral_even hk]
      exact G.g1.doubledEven (numeral k)
  | odd k _ =>
      rw [numeral_odd, numeral_even (by omega : 2 * k + 1 ≠ 0), numeral_odd]
      exact G.g1.doubledOdd (numeral k)

theorem closed_follows (bi : Bool) (m : Nat) :
    D ⟨Γ, hs, followsJ (bitTerm bi) (numeral m) (numeral (2 * m + bi.toNat))⟩ := by
  cases bi with
  | true => rw [Bool.toNat_true, numeral_odd]; exact G.g1.followsOn (numeral m)
  | false =>
      rw [Bool.toNat_false, Nat.add_zero]
      induction m using Digits.cases_digits with
      | zero => rw [Nat.mul_zero, numeral_zero]; exact G.g1.followsOffZero
      | even k hk _ =>
          rw [numeral_even hk, numeral_even (by omega : 2 * k ≠ 0), numeral_even hk]
          exact G.g1.followsOffEven (numeral k)
      | odd k _ =>
          rw [numeral_odd, numeral_even (by omega : 2 * k + 1 ≠ 0), numeral_odd]
          exact G.g1.followsOffOdd (numeral k)

theorem closed_sum (m n : Nat) : D ⟨Γ, hs, sumJ (numeral m) (numeral n) (numeral (m + n))⟩ := by
  induction m using Digits.cases_digits generalizing n with
  | zero => rw [numeral_zero, Nat.zero_add]; exact G.g1.sumZeroAny (numeral n)
  | even k hk ih =>
      induction n using Digits.cases_digits with
      | zero => rw [numeral_zero, Nat.add_zero, numeral_even hk]; exact G.g1.sumEvenZero (numeral k)
      | even j hj _ =>
          rw [numeral_even hk, numeral_even hj, show 2 * k + 2 * j = 2 * (k + j) by omega,
              numeral_even (by omega : k + j ≠ 0)]
          exact G.g1.sumEvenEven _ _ _ (ih j)
      | odd j _ =>
          rw [numeral_even hk, numeral_odd, show 2 * k + (2 * j + 1) = 2 * (k + j) + 1 by omega, numeral_odd]
          exact G.g1.sumEvenOdd _ _ _ (ih j)
  | odd k ih =>
      induction n using Digits.cases_digits with
      | zero => rw [numeral_zero, Nat.add_zero, numeral_odd]; exact G.g1.sumOddZero (numeral k)
      | even j hj _ =>
          rw [numeral_odd, numeral_even hj, show 2 * k + 1 + 2 * j = 2 * (k + j) + 1 by omega, numeral_odd]
          exact G.g1.sumOddEven _ _ _ (ih j)
      | odd j _ =>
          rw [numeral_odd, numeral_odd, show 2 * k + 1 + (2 * j + 1) = 2 * (k + j + 1) by omega,
              numeral_even (Nat.succ_ne_zero (k + j))]
          exact G.g1.sumOddOdd _ _ _ _ (ih j) (closed_following G (k + j))

theorem closed_cmpTie (o1 o2 : Ordering) :
    D ⟨Γ, hs, cmpTieJ (cmpTerm o1) (cmpTerm o2) (cmpTerm (o1.then o2))⟩ := by
  cases o1 with
  | lt => exact G.g2.cmpTieLt (cmpTerm o2)
  | eq => exact G.g2.cmpTieEq (cmpTerm o2)
  | gt => exact G.g2.cmpTieGt (cmpTerm o2)

theorem closed_cmpDigits (m n : Nat) :
    D ⟨Γ, hs, cmpDigitsJ (numeral m) (numeral n) (cmpTerm (compare m n))⟩ := by
  induction m using Digits.cases_digits generalizing n with
  | zero =>
      induction n using Digits.cases_digits with
      | zero => rw [numeral_zero]; exact G.g2.cmpZeroZero
      | even j hj _ =>
          have : compare 0 (2 * j) = .lt := by simp [Ord.compare, compareOfLessAndEq]; omega
          rw [this, numeral_zero, numeral_even hj]; exact G.g2.cmpZeroEven (numeral j)
      | odd j _ =>
          have : compare 0 (2 * j + 1) = .lt := by simp [Ord.compare, compareOfLessAndEq]
          rw [this, numeral_zero, numeral_odd]; exact G.g2.cmpZeroOdd (numeral j)
  | even k hk ih =>
      induction n using Digits.cases_digits with
      | zero =>
          have : compare (2 * k) 0 = .gt := by simp [Ord.compare, compareOfLessAndEq]; omega
          rw [this, numeral_even hk, numeral_zero]; exact G.g2.cmpEvenZero (numeral k)
      | even j hj _ =>
          rw [numeral_even hk, numeral_even hj, compare_even_even]
          exact G.g2.cmpEvenEven _ _ _ (ih j)
      | odd j _ =>
          rw [numeral_even hk, numeral_odd, compare_even_odd]
          exact G.g2.cmpEvenOdd _ _ _ _ (ih j) (closed_cmpTie G (compare k j) .lt)
  | odd k ih =>
      induction n using Digits.cases_digits with
      | zero =>
          have : compare (2 * k + 1) 0 = .gt := by simp [Ord.compare, compareOfLessAndEq]
          rw [this, numeral_odd, numeral_zero]; exact G.g2.cmpOddZero (numeral k)
      | even j hj _ =>
          rw [numeral_odd, numeral_even hj, compare_odd_even]
          exact G.g2.cmpOddEven _ _ _ _ (ih j) (closed_cmpTie G (compare k j) .gt)
      | odd j _ =>
          rw [numeral_odd, numeral_odd, compare_odd_odd]
          exact G.g2.cmpOddOdd _ _ _ (ih j)

theorem closed_cmpIsLt (o : Ordering) : D ⟨Γ, hs, cmpIsLtJ (cmpTerm o) (boolTerm (o == .lt))⟩ := by
  cases o with
  | lt => exact G.g2.cmpIsLtYes
  | eq => exact G.g2.cmpIsLtEq
  | gt => exact G.g2.cmpIsLtGt

theorem closed_difference {m n : Nat} (hle : n ≤ m) :
    D ⟨Γ, hs, differenceJ (numeral m) (numeral n) (numeral (m - n))⟩ := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [numeral_zero, Nat.sub_zero]; exact G.g2.diffZero (numeral m)
      · have hm0 : m ≠ 0 := by omega
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · have hk0 : k ≠ 0 := by omega
          rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
          · have hj0 : j ≠ 0 := by omega
            rw [numeral_even hk0, numeral_even hj0, show 2 * k - 2 * j = 2 * (k - j) by omega]
            exact G.g2.diffEvenEven _ _ _ _ (ih k (by omega) (by omega)) (closed_doubled G (k - j))
          · rw [numeral_even hk0, numeral_odd, show 2 * k - (2 * j + 1) = 2 * (k - 1 - j) + 1 by omega, numeral_odd]
            exact G.g2.diffEvenOdd _ _ _ _ (closed_previous G hk0) (ih (k - 1) (by omega) (by omega))
        · rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
          · have hj0 : j ≠ 0 := by omega
            rw [numeral_odd, numeral_even hj0, show 2 * k + 1 - 2 * j = 2 * (k - j) + 1 by omega, numeral_odd]
            exact G.g2.diffOddEven _ _ _ (ih k (by omega) (by omega))
          · rw [numeral_odd, numeral_odd, show 2 * k + 1 - (2 * j + 1) = 2 * (k - j) by omega]
            exact G.g2.diffOddOdd _ _ _ _ (ih k (by omega) (by omega)) (closed_doubled G (k - j))

theorem closed_product (m n : Nat) : D ⟨Γ, hs, productJ (numeral m) (numeral n) (numeral (m * n))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [Nat.zero_mul, numeral_zero]; exact G.g2.prodZero (numeral n)
  | even k hk ih =>
      rw [numeral_even hk, show 2 * k * n = 2 * (k * n) by ring]
      exact G.g2.prodEven _ _ _ _ ih (closed_doubled G (k * n))
  | odd k ih =>
      rw [numeral_odd, show (2 * k + 1) * n = 2 * (k * n) + n by ring]
      exact G.g2.prodOdd _ _ _ _ _ ih (closed_doubled G (k * n)) (closed_sum G (2 * (k * n)) n)

theorem closed_reducedStep (m n : Nat) :
    D ⟨Γ, hs, reducedStepJ (cmpTerm (compare m n)) (numeral m) (numeral n)
        (bitTerm (decide (n ≤ m))) (numeral (if m < n then m else m - n))⟩ := by
  by_cases hlt : m < n
  · have hc : compare m n = .lt := by simp [Ord.compare, compareOfLessAndEq, hlt]
    have hnot : ¬(n ≤ m) := by omega
    rw [hc, decide_eq_false hnot, ite_eq_left hlt]
    exact G.g3.reducedLt (numeral m) (numeral n)
  · by_cases heq : m = n
    · subst heq
      have hc : compare m m = .eq := by simp [Ord.compare, compareOfLessAndEq]
      rw [hc, decide_eq_true (le_refl m), ite_eq_right hlt, Nat.sub_self, numeral_zero]
      exact G.g3.reducedEq (numeral m) (numeral m)
    · have hgt : n < m := by omega
      have hc : compare m n = .gt := by simp [Ord.compare, compareOfLessAndEq, hlt, heq]
      rw [hc, decide_eq_true hgt.le, ite_eq_right hlt]
      exact G.g3.reducedGt _ _ _ (closed_difference G hgt.le)

theorem closed_reduced (m n : Nat) :
    D ⟨Γ, hs, reducedJ (numeral m) (numeral n)
        (bitTerm (decide (n ≤ m))) (numeral (if m < n then m else m - n))⟩ :=
  G.g3.reducedDispatch _ _ _ _ _ (closed_cmpDigits G m n) (closed_reducedStep G m n)

theorem closed_divModDigits (m : Nat) {n : Nat} (hn : n ≠ 0) :
    D ⟨Γ, hs, divModDigitsJ (numeral m) (numeral n) (numeral (m / n)) (numeral (m % n))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [Nat.zero_div, Nat.zero_mod, numeral_zero]; exact G.g3.divModZero (numeral n)
  | even k hk ih =>
      obtain ⟨hdiv, hmod⟩ := divMod_step_even (k := k) hn
      rw [numeral_even hk, hdiv, hmod]
      exact G.g3.divModEven _ _ _ _ _ _ _ _ ih (closed_doubled G (k % n))
        (closed_reduced G (2 * (k % n)) n) (closed_follows G (decide (n ≤ 2 * (k % n))) (k / n))
  | odd k ih =>
      obtain ⟨hdiv, hmod⟩ := divMod_step_odd (k := k) hn
      rw [numeral_odd, hdiv, hmod]
      have hred := closed_reduced G (2 * (k % n) + 1) n
      rw [numeral_odd] at hred
      exact G.g3.divModOdd _ _ _ _ _ _ _ ih hred (closed_follows G (decide (n ≤ 2 * (k % n) + 1)) (k / n))

theorem closed_digitwise (bi bj bk : Bool) (m n : Nat) :
    D ⟨Γ, hs, digitwiseJ (bitTerm bi) (bitTerm bj) (bitTerm bk)
        (numeral m) (numeral n) (numeral (digitwiseOp bi bj bk m n))⟩ := by
  induction m using Digits.cases_digits generalizing n with
  | zero =>
      rw [digitwiseOp, digitwise_zero, numeral_zero]
      cases bi with
      | true => simp only [ite_true]; exact G.g3.dwZeroAnyOn _ _ _
      | false => simp only [Bool.false_eq_true, ite_false, numeral_zero]; exact G.g3.dwZeroAnyOff _ _ _
  | even k hk ih =>
      induction n using Digits.cases_digits with
      | zero =>
          rw [digitwiseOp, digitwise_at_zero, numeral_even hk, numeral_zero]
          cases bj with
          | true => simp only [ite_true, numeral_even hk]; exact G.g3.dwEvenZeroOn _ _ _
          | false => simp only [Bool.false_eq_true, ite_false, numeral_zero]; exact G.g3.dwEvenZeroOff _ _ _
      | even j hj _ =>
          rw [show digitwiseOp bi bj bk (2 * k) (2 * j) = 2 * digitwiseOp bi bj bk k j + false.toNat from by
                simpa [digitwiseOp] using digitwise_digits bi bj bk false false k j,
              numeral_even hk, numeral_even hj]
          exact G.g3.dwEvenEven _ _ _ _ _ _ _ (ih j) (closed_follows G false _)
      | odd j _ =>
          rw [show digitwiseOp bi bj bk (2 * k) (2 * j + 1) = 2 * digitwiseOp bi bj bk k j + bi.toNat from by
                simpa [digitwiseOp] using digitwise_digits bi bj bk false true k j,
              numeral_even hk, numeral_odd]
          exact G.g3.dwEvenOdd _ _ _ _ _ _ _ (ih j) (closed_follows G bi _)
  | odd k ih =>
      induction n using Digits.cases_digits with
      | zero =>
          rw [digitwiseOp, digitwise_at_zero, numeral_odd, numeral_zero]
          cases bj with
          | true => simp only [ite_true, numeral_odd]; exact G.g3.dwOddZeroOn _ _ _
          | false => simp only [Bool.false_eq_true, ite_false, numeral_zero]; exact G.g3.dwOddZeroOff _ _ _
      | even j hj _ =>
          rw [show digitwiseOp bi bj bk (2 * k + 1) (2 * j) = 2 * digitwiseOp bi bj bk k j + bj.toNat from by
                simpa [digitwiseOp] using digitwise_digits bi bj bk true false k j,
              numeral_odd, numeral_even hj]
          exact G.g3.dwOddEven _ _ _ _ _ _ _ (ih j) (closed_follows G bj _)
      | odd j _ =>
          rw [show digitwiseOp bi bj bk (2 * k + 1) (2 * j + 1) = 2 * digitwiseOp bi bj bk k j + bk.toNat from by
                simpa [digitwiseOp] using digitwise_digits bi bj bk true true k j,
              numeral_odd, numeral_odd]
          exact G.g3.dwOddOdd _ _ _ _ _ _ _ (ih j) (closed_follows G bk _)

theorem closed_shiftLPos {m : Nat} (hm : m ≠ 0) (n : Nat) :
    D ⟨Γ, hs, shiftLPosJ (numeral m) (numeral n) (numeral (m <<< n))⟩ := by
  induction n generalizing m with
  | zero => rw [Nat.shiftLeft_zero, numeral_zero]; exact G.g3.shiftLPosZero (numeral m)
  | succ k ih =>
      have hsh : m <<< (k + 1) = (2 * m) <<< k := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]; ring
      rw [hsh]
      have hrec := ih (by omega : 2 * m ≠ 0)
      rw [numeral_even hm] at hrec
      have hprev := closed_previous G (show k + 1 ≠ 0 from Nat.succ_ne_zero k)
      rw [Nat.add_sub_cancel] at hprev
      rcases Nat.even_or_odd' (k + 1) with ⟨j, heq | heq⟩
      · have hj : j ≠ 0 := by omega
        rw [heq, numeral_even hj] at hprev ⊢
        exact G.g3.shiftLPosEven _ _ _ _ hprev hrec
      · rw [heq, numeral_odd] at hprev ⊢
        exact G.g3.shiftLPosOdd _ _ _ _ hprev hrec

theorem closed_shiftLDigits (m n : Nat) :
    D ⟨Γ, hs, shiftLDigitsJ (numeral m) (numeral n) (numeral (m <<< n))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [Nat.zero_shiftLeft, numeral_zero]; exact G.g3.shiftLZero (numeral n)
  | even k hk _ =>
      have h := closed_shiftLPos G (by omega : 2 * k ≠ 0) n
      rw [numeral_even hk] at h ⊢
      exact G.g3.shiftLEven _ _ _ h
  | odd k _ =>
      have h := closed_shiftLPos G (by omega : 2 * k + 1 ≠ 0) n
      rw [numeral_odd] at h ⊢
      exact G.g3.shiftLOdd _ _ _ h

theorem closed_shiftRDigits (m n : Nat) :
    D ⟨Γ, hs, shiftRDigitsJ (numeral m) (numeral n) (numeral (m >>> n))⟩ := by
  induction n generalizing m with
  | zero =>
      rw [Nat.shiftRight_zero, numeral_zero]
      induction m using Digits.cases_digits with
      | zero => rw [numeral_zero]; exact G.g3.shrZero zeroTerm
      | even k hk _ => rw [numeral_even hk]; exact G.g3.shrEvenZero (numeral k)
      | odd k _ => rw [numeral_odd]; exact G.g3.shrOddZero (numeral k)
  | succ k ih =>
      have hprev := closed_previous G (show k + 1 ≠ 0 from Nat.succ_ne_zero k)
      rw [Nat.add_sub_cancel] at hprev
      induction m using Digits.cases_digits with
      | zero => rw [Nat.zero_shiftRight, numeral_zero]; exact G.g3.shrZero (numeral (k + 1))
      | even a ha _ =>
          have hsh : (2 * a) >>> (k + 1) = a >>> k := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact half_behind a k false
          rw [hsh, numeral_even ha]
          rcases Nat.even_or_odd' (k + 1) with ⟨j, heq | heq⟩
          · have hj : j ≠ 0 := by omega
            rw [heq, numeral_even hj] at hprev ⊢
            exact G.g3.shrEvenEven _ _ _ _ hprev (ih a)
          · rw [heq, numeral_odd] at hprev ⊢
            exact G.g3.shrEvenOdd _ _ _ _ hprev (ih a)
      | odd a _ =>
          have hsh : (2 * a + 1) >>> (k + 1) = a >>> k := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact half_behind a k true
          rw [hsh, numeral_odd]
          rcases Nat.even_or_odd' (k + 1) with ⟨j, heq | heq⟩
          · have hj : j ≠ 0 := by omega
            rw [heq, numeral_even hj] at hprev ⊢
            exact G.g3.shrOddEven _ _ _ _ hprev (ih a)
          · rw [heq, numeral_odd] at hprev ⊢
            exact G.g3.shrOddOdd _ _ _ _ hprev (ih a)

theorem closed_bitLenDigits (m : Nat) : D ⟨Γ, hs, bitLenDigitsJ (numeral m) (numeral m.size)⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [Nat.size_zero, numeral_zero]; exact G.g3.bitLenZero
  | even k hk ih =>
      rw [numeral_even hk, nat_size_two_mul hk]
      exact G.g3.bitLenEven _ _ _ ih (closed_following G k.size)
  | odd k ih =>
      rw [numeral_odd, nat_size_two_mul_add_one k]
      exact G.g3.bitLenOdd _ _ _ ih (closed_following G k.size)

theorem closed_mkPos (m : Nat) : D ⟨Γ, hs, mkPosJ (numeral m) (encodeZ (m : Int))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [numeral_zero]; exact G.g4.mkPosZero
  | even k hk _ =>
      rw [encodeZ_natCast_pos (by omega : 2 * k ≠ 0), numeral_even hk]
      exact G.g4.mkPosEven (numeral k)
  | odd k _ =>
      rw [encodeZ_natCast_pos (by omega : 2 * k + 1 ≠ 0), numeral_odd]
      exact G.g4.mkPosOdd (numeral k)

theorem closed_mkNeg (m : Nat) : D ⟨Γ, hs, mkNegJ (numeral m) (encodeZ (-(m : Int)))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [numeral_zero]; exact G.g4.mkNegZero
  | even k hk _ =>
      rw [encodeZ_neg_natCast_pos (by omega : 2 * k ≠ 0), numeral_even hk]
      exact G.g4.mkNegEven (numeral k)
  | odd k _ =>
      rw [encodeZ_neg_natCast_pos (by omega : 2 * k + 1 ≠ 0), numeral_odd]
      exact G.g4.mkNegOdd (numeral k)

theorem closed_zNegate (x : Int) : D ⟨Γ, hs, zNegateJ (encodeZ x) (encodeZ (-x))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero => exact G.g4.zNegateZero
      | succ k => exact G.g4.zNegatePos (numeral (k + 1))
  | negSucc k => exact G.g4.zNegateNeg (numeral (k + 1))

theorem closed_zAddDiff (m n : Nat) :
    D ⟨Γ, hs, zAddDiffJ (cmpTerm (compare m n)) (numeral m) (numeral n) (encodeZ ((m : Int) - (n : Int)))⟩ := by
  by_cases hlt : m < n
  · have hc : compare m n = .lt := by simp [Ord.compare, compareOfLessAndEq, hlt]
    rw [hc, show (m : Int) - (n : Int) = -((n - m : Nat) : Int) by omega, encodeZ_neg_natCast_pos (by omega)]
    exact G.g4.zAddDiffLt _ _ _ (closed_difference G hlt.le)
  · by_cases heq : m = n
    · subst heq
      have hc : compare m m = .eq := by simp [Ord.compare, compareOfLessAndEq]
      rw [hc, sub_self, encodeZ_zero]
      exact G.g4.zAddDiffEq (numeral m) (numeral m)
    · have hgt : n < m := by omega
      have hc : compare m n = .gt := by simp [Ord.compare, compareOfLessAndEq, hlt, heq]
      rw [hc, show (m : Int) - (n : Int) = ((m - n : Nat) : Int) by omega, encodeZ_natCast_pos (by omega)]
      exact G.g4.zAddDiffGt _ _ _ (closed_difference G hgt.le)

theorem closed_zAdd (x y : Int) : D ⟨Γ, hs, zAddJ (encodeZ x) (encodeZ y) (encodeZ (x + y))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero => simpa [encodeZ_zero] using G.g4.zAddZeroAny (encodeZ y)
      | succ a =>
          cases y with
          | ofNat n =>
              cases n with
              | zero =>
                  rw [show Int.ofNat (a + 1) + Int.ofNat 0 = Int.ofNat (a + 1) from Int.add_zero _]
                  exact G.g4.zAddPosZero (numeral (a + 1))
              | succ b =>
                  have hsum : Int.ofNat (a + 1) + Int.ofNat (b + 1) = (((a + 1) + (b + 1) : Nat) : Int) := by
                    simp only [Int.ofNat_eq_natCast]; omega
                  rw [hsum, encodeZ_natCast_pos (by omega)]
                  exact G.g4.zAddPosPos _ _ _ (closed_sum G (a + 1) (b + 1))
          | negSucc b =>
              have hsub : Int.ofNat (a + 1) + Int.negSucc b = ((a + 1 : Nat) : Int) - ((b + 1 : Nat) : Int) := by
                simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
              rw [hsub]
              exact G.g4.zAddPosNeg _ _ _ _ (closed_cmpDigits G (a + 1) (b + 1)) (closed_zAddDiff G (a + 1) (b + 1))
  | negSucc a =>
      cases y with
      | ofNat n =>
          cases n with
          | zero =>
              rw [show Int.negSucc a + Int.ofNat 0 = Int.negSucc a from Int.add_zero _]
              exact G.g4.zAddNegZero (numeral (a + 1))
          | succ b =>
              have hsub : Int.negSucc a + Int.ofNat (b + 1) = ((b + 1 : Nat) : Int) - ((a + 1 : Nat) : Int) := by
                simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
              rw [hsub]
              exact G.g4.zAddNegPos _ _ _ _ (closed_cmpDigits G (b + 1) (a + 1)) (closed_zAddDiff G (b + 1) (a + 1))
      | negSucc b =>
          have hsum : Int.negSucc a + Int.negSucc b = -(((a + 1) + (b + 1) : Nat) : Int) := by
            simp [Int.negSucc_eq]; omega
          rw [hsum, encodeZ_neg_natCast_pos (by omega)]
          exact G.g4.zAddNegNeg _ _ _ (closed_sum G (a + 1) (b + 1))

theorem closed_zSub (x y : Int) : D ⟨Γ, hs, zSubJ (encodeZ x) (encodeZ y) (encodeZ (x - y))⟩ := by
  rw [sub_eq_add_neg]
  exact G.g4.zSub _ _ _ _ (closed_zNegate G y) (closed_zAdd G x (-y))

theorem closed_zMul (x y : Int) : D ⟨Γ, hs, zMulJ (encodeZ x) (encodeZ y) (encodeZ (x * y))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero => simpa [encodeZ_zero] using G.g4.zMulZeroAny (encodeZ y)
      | succ a =>
          cases y with
          | ofNat n =>
              cases n with
              | zero =>
                  rw [show Int.ofNat (a + 1) * Int.ofNat 0 = Int.ofNat 0 from Int.mul_zero _]
                  exact G.g4.zMulPosZero (numeral (a + 1))
              | succ b =>
                  have hm : Int.ofNat (a + 1) * Int.ofNat (b + 1) = (((a + 1) * (b + 1) : Nat) : Int) := by
                    simp [Int.ofNat_eq_natCast]
                  rw [hm, encodeZ_natCast_pos (Nat.mul_ne_zero (Nat.succ_ne_zero a) (Nat.succ_ne_zero b))]
                  exact G.g4.zMulPosPos _ _ _ (closed_product G (a + 1) (b + 1))
          | negSucc b =>
              have hm : Int.ofNat (a + 1) * Int.negSucc b = -(((a + 1) * (b + 1) : Nat) : Int) := by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring
              rw [hm, encodeZ_neg_natCast_pos (Nat.mul_ne_zero (Nat.succ_ne_zero a) (Nat.succ_ne_zero b))]
              exact G.g4.zMulPosNeg _ _ _ (closed_product G (a + 1) (b + 1))
  | negSucc a =>
      cases y with
      | ofNat n =>
          cases n with
          | zero =>
              rw [show Int.negSucc a * Int.ofNat 0 = Int.ofNat 0 from Int.mul_zero _]
              exact G.g4.zMulNegZero (numeral (a + 1))
          | succ b =>
              have hm : Int.negSucc a * Int.ofNat (b + 1) = -(((a + 1) * (b + 1) : Nat) : Int) := by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring
              rw [hm, encodeZ_neg_natCast_pos (Nat.mul_ne_zero (Nat.succ_ne_zero a) (Nat.succ_ne_zero b))]
              exact G.g4.zMulNegPos _ _ _ (closed_product G (a + 1) (b + 1))
      | negSucc b =>
          have hm : Int.negSucc a * Int.negSucc b = (((a + 1) * (b + 1) : Nat) : Int) := by
            simp only [Int.negSucc_eq]; push_cast; ring
          rw [hm, encodeZ_natCast_pos (Nat.mul_ne_zero (Nat.succ_ne_zero a) (Nat.succ_ne_zero b))]
          exact G.g4.zMulNegNeg _ _ _ (closed_product G (a + 1) (b + 1))

theorem closed_zLess (x y : Int) :
    D ⟨Γ, hs, zLessJ (encodeZ x) (encodeZ y) (boolTerm (decide (x < y)))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero =>
          cases y with
          | ofNat n =>
              cases n with
              | zero => exact G.g4.zLessZeroZero
              | succ b =>
                  rw [decide_eq_true (by simp only [Int.ofNat_eq_natCast]; omega : Int.ofNat 0 < Int.ofNat (b + 1))]
                  exact G.g4.zLessZeroPos (numeral (b + 1))
          | negSucc b =>
              rw [decide_eq_false (by simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega : ¬(Int.ofNat 0 < Int.negSucc b))]
              exact G.g4.zLessZeroNeg (numeral (b + 1))
      | succ a =>
          cases y with
          | ofNat n =>
              cases n with
              | zero =>
                  rw [decide_eq_false (by simp only [Int.ofNat_eq_natCast]; omega : ¬(Int.ofNat (a + 1) < Int.ofNat 0))]
                  exact G.g4.zLessPosZero (numeral (a + 1))
              | succ b =>
                  have heq : decide (Int.ofNat (a + 1) < Int.ofNat (b + 1)) = (compare (a + 1) (b + 1) == .lt) := by
                    by_cases h : a + 1 < b + 1
                    · have h' : Int.ofNat (a + 1) < Int.ofNat (b + 1) := by simp only [Int.ofNat_eq_natCast]; omega
                      rw [decide_eq_true h']; simp [Ord.compare, compareOfLessAndEq, h]
                    · have h' : ¬(Int.ofNat (a + 1) < Int.ofNat (b + 1)) := by simp only [Int.ofNat_eq_natCast]; omega
                      rw [decide_eq_false h']; simp only [Ord.compare, compareOfLessAndEq, h, ite_false]
                      by_cases he : a + 1 = b + 1
                      · simp only [he, ite_true]; rfl
                      · simp only [he, ite_false]; rfl
                  rw [heq]
                  exact G.g4.zLessPosPos _ _ _ _ (closed_cmpDigits G (a + 1) (b + 1))
                    (closed_cmpIsLt G (compare (a + 1) (b + 1)))
          | negSucc b =>
              rw [decide_eq_false (by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)]
              exact G.g4.zLessPosNeg (numeral (a + 1)) (numeral (b + 1))
  | negSucc a =>
      cases y with
      | ofNat n =>
          cases n with
          | zero =>
              rw [decide_eq_true (by simp [Int.negSucc_eq]; omega)]
              exact G.g4.zLessNegZero (numeral (a + 1))
          | succ b =>
              rw [decide_eq_true (by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega)]
              exact G.g4.zLessNegPos (numeral (a + 1)) (numeral (b + 1))
      | negSucc b =>
          have heq : decide (Int.negSucc a < Int.negSucc b) = (compare (b + 1) (a + 1) == .lt) := by
            by_cases h : b + 1 < a + 1
            · have h' : Int.negSucc a < Int.negSucc b := by omega
              rw [decide_eq_true h']; simp [Ord.compare, compareOfLessAndEq, h]
            · have h' : ¬(Int.negSucc a < Int.negSucc b) := by omega
              rw [decide_eq_false h']; simp only [Ord.compare, compareOfLessAndEq, h, ite_false]
              by_cases he : b + 1 = a + 1
              · simp only [he, ite_true]; rfl
              · simp only [he, ite_false]; rfl
          rw [heq]
          exact G.g4.zLessNegNeg _ _ _ _ (closed_cmpDigits G (b + 1) (a + 1))
            (closed_cmpIsLt G (compare (b + 1) (a + 1)))

theorem closed_modFlipPos {m n : Nat} (hlt : m < n) :
    D ⟨Γ, hs, modFlipPosJ (numeral m) (numeral n)
        (encodeZ (if m = 0 then 0 else ((n - m : Nat) : Int)))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [numeral_zero]; exact G.g5.modFlipPosZero (numeral n)
  | even k hk _ =>
      have hne : 2 * k ≠ 0 := by omega
      rw [ite_eq_right hne, encodeZ_natCast_pos (by omega)]
      have hd := closed_difference G (show 2 * k ≤ n by omega)
      rw [numeral_even hk] at hd ⊢
      exact G.g5.modFlipPosEven _ _ _ hd
  | odd k _ =>
      have hne : 2 * k + 1 ≠ 0 := by omega
      rw [ite_eq_right hne, encodeZ_natCast_pos (by omega)]
      have hd := closed_difference G (show 2 * k + 1 ≤ n by omega)
      rw [numeral_odd] at hd ⊢
      exact G.g5.modFlipPosOdd _ _ _ hd

theorem closed_modFlipNeg {m n : Nat} (hlt : m < n) :
    D ⟨Γ, hs, modFlipNegJ (numeral m) (numeral n)
        (encodeZ (if m = 0 then 0 else -((n - m : Nat) : Int)))⟩ := by
  induction m using Digits.cases_digits with
  | zero => rw [numeral_zero]; exact G.g5.modFlipNegZero (numeral n)
  | even k hk _ =>
      have hne : 2 * k ≠ 0 := by omega
      rw [ite_eq_right hne, encodeZ_neg_natCast_pos (by omega)]
      have hd := closed_difference G (show 2 * k ≤ n by omega)
      rw [numeral_even hk] at hd ⊢
      exact G.g5.modFlipNegEven _ _ _ hd
  | odd k _ =>
      have hne : 2 * k + 1 ≠ 0 := by omega
      rw [ite_eq_right hne, encodeZ_neg_natCast_pos (by omega)]
      have hd := closed_difference G (show 2 * k + 1 ≤ n by omega)
      rw [numeral_odd] at hd ⊢
      exact G.g5.modFlipNegOdd _ _ _ hd

theorem closed_zMod (x y : Int) :
    D ⟨Γ, hs, zModJ (encodeZ x) (encodeZ y) (encodeZOpt (if y = 0 then none else some (Int.fmod x y)))⟩ := by
  cases y with
  | ofNat n =>
      cases n with
      | zero => exact G.g5.zModByZero (encodeZ x)
      | succ b =>
          have hb0 : b + 1 ≠ 0 := Nat.succ_ne_zero b
          have hne : Int.ofNat (b + 1) ≠ 0 := by simp only [Int.ofNat_eq_natCast]; omega
          rw [ite_eq_right hne]
          cases x with
          | ofNat m =>
              cases m with
              | zero => exact G.g5.zModZeroPos (numeral (b + 1))
              | succ a =>
                  have hfm : Int.fmod (Int.ofNat (a + 1)) (Int.ofNat (b + 1)) = (((a + 1) % (b + 1) : Nat) : Int) := by
                    simp only [Int.ofNat_eq_natCast]; rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]; rfl
                  rw [hfm]
                  exact G.g5.zModPosPos _ _ _ _ _ (closed_divModDigits G (a + 1) hb0)
                    (closed_mkPos G ((a + 1) % (b + 1)))
          | negSucc a =>
              have hx : Int.negSucc a = -((a + 1 : Nat) : Int) := by omega
              have hy : Int.ofNat (b + 1) = ((b + 1 : Nat) : Int) := rfl
              rw [hx, hy, fmod_neg_pos hb0]
              exact G.g5.zModNegPos _ _ _ _ _ (closed_divModDigits G (a + 1) hb0)
                (closed_modFlipPos G (Nat.mod_lt (a + 1) (Nat.pos_of_ne_zero hb0)))
  | negSucc b =>
      have hb0 : b + 1 ≠ 0 := Nat.succ_ne_zero b
      have hne : Int.negSucc b ≠ 0 := by omega
      rw [ite_eq_right hne]
      have hy : Int.negSucc b = -((b + 1 : Nat) : Int) := by omega
      cases x with
      | ofNat m =>
          cases m with
          | zero => exact G.g5.zModZeroNeg (numeral (b + 1))
          | succ a =>
              have hx : Int.ofNat (a + 1) = ((a + 1 : Nat) : Int) := rfl
              rw [hx, hy, fmod_pos_neg hb0]
              exact G.g5.zModPosNeg _ _ _ _ _ (closed_divModDigits G (a + 1) hb0)
                (closed_modFlipNeg G (Nat.mod_lt (a + 1) (Nat.pos_of_ne_zero hb0)))
      | negSucc a =>
          have hx : Int.negSucc a = -((a + 1 : Nat) : Int) := by omega
          rw [hx, hy, fmod_neg_neg hb0]
          exact G.g5.zModNegNeg _ _ _ _ _ (closed_divModDigits G (a + 1) hb0)
            (closed_mkNeg G ((a + 1) % (b + 1)))

theorem closed_exactPos (m n : Nat) :
    D ⟨Γ, hs, exactPosJ (numeral m) (numeral n) (encodeZOpt (if n = 0 then some (m : Int) else none))⟩ := by
  induction n using Digits.cases_digits with
  | zero => rw [numeral_zero, ite_eq_left rfl]; exact G.g5.exactPosZero _ _ (closed_mkPos G m)
  | even k hk _ =>
      rw [numeral_even hk, ite_eq_right (by omega : 2 * k ≠ 0)]
      exact G.g5.exactPosEven (numeral m) (numeral k)
  | odd k _ =>
      rw [numeral_odd, ite_eq_right (by omega : 2 * k + 1 ≠ 0)]
      exact G.g5.exactPosOdd (numeral m) (numeral k)

theorem closed_exactNeg (m n : Nat) :
    D ⟨Γ, hs, exactNegJ (numeral m) (numeral n) (encodeZOpt (if n = 0 then some (-(m : Int)) else none))⟩ := by
  induction n using Digits.cases_digits with
  | zero => rw [numeral_zero, ite_eq_left rfl]; exact G.g5.exactNegZero _ _ (closed_mkNeg G m)
  | even k hk _ =>
      rw [numeral_even hk, ite_eq_right (by omega : 2 * k ≠ 0)]
      exact G.g5.exactNegEven (numeral m) (numeral k)
  | odd k _ =>
      rw [numeral_odd, ite_eq_right (by omega : 2 * k + 1 ≠ 0)]
      exact G.g5.exactNegOdd (numeral m) (numeral k)

theorem closed_zExactDiv (x y : Int) :
    D ⟨Γ, hs, zExactDivJ (encodeZ x) (encodeZ y)
        (encodeZOpt (if y ≠ 0 ∧ y ∣ x then some (x / y) else none))⟩ := by
  cases y with
  | ofNat n =>
      cases n with
      | zero => simp [encodeZOpt]; exact G.g5.zDivByZero (encodeZ x)
      | succ b =>
          have hb0 : b + 1 ≠ 0 := Nat.succ_ne_zero b
          cases x with
          | ofNat m =>
              cases m with
              | zero =>
                  have hcond : Int.ofNat (b + 1) ≠ 0 ∧ Int.ofNat (b + 1) ∣ Int.ofNat 0 :=
                    ⟨by simp only [Int.ofNat_eq_natCast]; omega, dvd_zero _⟩
                  rw [ite_eq_left hcond, show Int.ofNat 0 / Int.ofNat (b + 1) = 0 from Int.zero_ediv _]
                  exact G.g5.zDivZeroPos (numeral (b + 1))
              | succ a =>
                  have hex := closed_exactPos G ((a + 1) / (b + 1)) ((a + 1) % (b + 1))
                  have hopt : (if (a + 1) % (b + 1) = 0 then some (((a + 1) / (b + 1) : Nat) : Int) else none) =
                      (if Int.ofNat (b + 1) ≠ 0 ∧ Int.ofNat (b + 1) ∣ Int.ofNat (a + 1) then
                        some (Int.ofNat (a + 1) / Int.ofNat (b + 1)) else none) := by
                    simp only [Int.ofNat_eq_natCast]
                    by_cases h0 : (a + 1) % (b + 1) = 0
                    · have hc : ((b + 1 : Nat) : Int) ≠ 0 ∧ ((b + 1 : Nat) : Int) ∣ ((a + 1 : Nat) : Int) :=
                        ⟨by omega, int_dvd_nat_iff.mpr h0⟩
                      rw [ite_eq_left h0, ite_eq_left hc, int_ediv_pos_pos]
                    · have hc : ¬(((b + 1 : Nat) : Int) ≠ 0 ∧ ((b + 1 : Nat) : Int) ∣ ((a + 1 : Nat) : Int)) :=
                        fun h => h0 (int_dvd_nat_iff.mp h.2)
                      rw [ite_eq_right h0, ite_eq_right hc]
                  rw [← hopt]
                  exact G.g5.zDivPosPos _ _ _ _ _ (closed_divModDigits G (a + 1) hb0) hex
          | negSucc a =>
              have hex := closed_exactNeg G ((a + 1) / (b + 1)) ((a + 1) % (b + 1))
              have hopt : (if (a + 1) % (b + 1) = 0 then some (-(((a + 1) / (b + 1) : Nat) : Int)) else none) =
                  (if Int.ofNat (b + 1) ≠ 0 ∧ Int.ofNat (b + 1) ∣ Int.negSucc a then
                    some (Int.negSucc a / Int.ofNat (b + 1)) else none) := by
                have hx : Int.negSucc a = -((a + 1 : Nat) : Int) := by omega
                have hy : Int.ofNat (b + 1) = ((b + 1 : Nat) : Int) := rfl
                rw [hx, hy]
                by_cases h0 : (a + 1) % (b + 1) = 0
                · have hc : ((b + 1 : Nat) : Int) ≠ 0 ∧ ((b + 1 : Nat) : Int) ∣ -((a + 1 : Nat) : Int) :=
                    ⟨by omega, Int.dvd_neg.mpr (int_dvd_nat_iff.mpr h0)⟩
                  rw [ite_eq_left h0, ite_eq_left hc, int_ediv_neg_pos h0]
                · have hc : ¬(((b + 1 : Nat) : Int) ≠ 0 ∧ ((b + 1 : Nat) : Int) ∣ -((a + 1 : Nat) : Int)) :=
                    fun h => h0 (int_dvd_nat_iff.mp (Int.dvd_neg.mp h.2))
                  rw [ite_eq_right h0, ite_eq_right hc]
              rw [← hopt]
              exact G.g5.zDivNegPos _ _ _ _ _ (closed_divModDigits G (a + 1) hb0) hex
  | negSucc b =>
      have hb0 : b + 1 ≠ 0 := Nat.succ_ne_zero b
      have hy : Int.negSucc b = -((b + 1 : Nat) : Int) := by omega
      cases x with
      | ofNat m =>
          cases m with
          | zero =>
              have hcond : Int.negSucc b ≠ 0 ∧ Int.negSucc b ∣ Int.ofNat 0 :=
                ⟨by omega, dvd_zero _⟩
              rw [ite_eq_left hcond, show Int.ofNat 0 / Int.negSucc b = 0 from Int.zero_ediv _]
              exact G.g5.zDivZeroNeg (numeral (b + 1))
          | succ a =>
              have hex := closed_exactNeg G ((a + 1) / (b + 1)) ((a + 1) % (b + 1))
              have hopt : (if (a + 1) % (b + 1) = 0 then some (-(((a + 1) / (b + 1) : Nat) : Int)) else none) =
                  (if Int.negSucc b ≠ 0 ∧ Int.negSucc b ∣ Int.ofNat (a + 1) then
                    some (Int.ofNat (a + 1) / Int.negSucc b) else none) := by
                have hx : Int.ofNat (a + 1) = ((a + 1 : Nat) : Int) := rfl
                rw [hx, hy]
                by_cases h0 : (a + 1) % (b + 1) = 0
                · have hc : -((b + 1 : Nat) : Int) ≠ 0 ∧ -((b + 1 : Nat) : Int) ∣ ((a + 1 : Nat) : Int) :=
                    ⟨by omega, Int.neg_dvd.mpr (int_dvd_nat_iff.mpr h0)⟩
                  rw [ite_eq_left h0, ite_eq_left hc, int_ediv_pos_neg h0]
                · have hc : ¬(-((b + 1 : Nat) : Int) ≠ 0 ∧ -((b + 1 : Nat) : Int) ∣ ((a + 1 : Nat) : Int)) :=
                    fun h => h0 (int_dvd_nat_iff.mp (Int.neg_dvd.mp h.2))
                  rw [ite_eq_right h0, ite_eq_right hc]
              rw [← hopt]
              exact G.g5.zDivPosNeg _ _ _ _ _ (closed_divModDigits G (a + 1) hb0) hex
      | negSucc a =>
          have hex := closed_exactPos G ((a + 1) / (b + 1)) ((a + 1) % (b + 1))
          have hopt : (if (a + 1) % (b + 1) = 0 then some (((a + 1) / (b + 1) : Nat) : Int) else none) =
              (if Int.negSucc b ≠ 0 ∧ Int.negSucc b ∣ Int.negSucc a then
                some (Int.negSucc a / Int.negSucc b) else none) := by
            have hx : Int.negSucc a = -((a + 1 : Nat) : Int) := by omega
            rw [hx, hy]
            by_cases h0 : (a + 1) % (b + 1) = 0
            · have hc : -((b + 1 : Nat) : Int) ≠ 0 ∧ -((b + 1 : Nat) : Int) ∣ -((a + 1 : Nat) : Int) :=
                ⟨by omega, Int.neg_dvd.mpr (Int.dvd_neg.mpr (int_dvd_nat_iff.mpr h0))⟩
              rw [ite_eq_left h0, ite_eq_left hc, int_ediv_neg_neg h0]
            · have hc : ¬(-((b + 1 : Nat) : Int) ≠ 0 ∧ -((b + 1 : Nat) : Int) ∣ -((a + 1 : Nat) : Int)) :=
                fun h => h0 (int_dvd_nat_iff.mp (Int.dvd_neg.mp (Int.neg_dvd.mp h.2)))
              rw [ite_eq_right h0, ite_eq_right hc]
          rw [← hopt]
          exact G.g5.zDivNegNeg _ _ _ _ _ (closed_divModDigits G (a + 1) hb0) hex

theorem closed_zAnd (x y : Int) : D ⟨Γ, hs, zAndJ (encodeZ x) (encodeZ y) (encodeZ (Int.land x y))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero =>
          cases y with
          | ofNat n =>
              cases n with
              | zero => exact G.g6.zAndZeroZero
              | succ b => simp [Int.land, encodeZ_zero]; exact G.g6.zAndZeroPos (numeral (b + 1))
          | negSucc b => simp [Int.land, Nat.ldiff, encodeZ_zero]; exact G.g6.zAndZeroNeg (numeral (b + 1))
      | succ a =>
          cases y with
          | ofNat n =>
              cases n with
              | zero => simp [Int.land, encodeZ_zero]; exact G.g6.zAndPosZero (numeral (a + 1))
              | succ b =>
                  have hd := closed_digitwise G false false true (a + 1) (b + 1)
                  rw [digitwiseOp_and] at hd
                  exact G.g6.zAndPosPos _ _ _ _ hd (closed_mkPos G ((a + 1) &&& (b + 1)))
          | negSucc b =>
              have hp := closed_previous G (show b + 1 ≠ 0 from Nat.succ_ne_zero b); rw [Nat.add_sub_cancel] at hp
              have hd := closed_digitwise G false true false (a + 1) b
              rw [digitwiseOp_ldiff_left] at hd
              exact G.g6.zAndPosNeg _ _ _ _ _ hp hd (closed_mkPos G (Nat.ldiff (a + 1) b))
  | negSucc a =>
      cases y with
      | ofNat n =>
          cases n with
          | zero => simp [Int.land, Nat.ldiff, encodeZ_zero]; exact G.g6.zAndNegZero (numeral (a + 1))
          | succ b =>
              have hp := closed_previous G (show a + 1 ≠ 0 from Nat.succ_ne_zero a); rw [Nat.add_sub_cancel] at hp
              have hd := closed_digitwise G true false false a (b + 1)
              rw [digitwiseOp_ldiff_right] at hd
              exact G.g6.zAndNegPos _ _ _ _ _ hp hd (closed_mkPos G (Nat.ldiff (b + 1) a))
      | negSucc b =>
          have hpa := closed_previous G (show a + 1 ≠ 0 from Nat.succ_ne_zero a); rw [Nat.add_sub_cancel] at hpa
          have hpb := closed_previous G (show b + 1 ≠ 0 from Nat.succ_ne_zero b); rw [Nat.add_sub_cancel] at hpb
          have hd := closed_digitwise G true true true a b
          rw [digitwiseOp_or] at hd
          exact G.g6.zAndNegNeg _ _ _ _ _ _ hpa hpb hd (closed_following G (a ||| b))

theorem closed_zOr (x y : Int) : D ⟨Γ, hs, zOrJ (encodeZ x) (encodeZ y) (encodeZ (Int.lor x y))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero =>
          cases y with
          | ofNat n =>
              cases n with
              | zero => exact G.g6.zOrZeroZero
              | succ b => simp [Int.lor]; exact G.g6.zOrZeroPos (numeral (b + 1))
          | negSucc b =>
              have hld : Nat.ldiff b 0 = b := by
                rw [← digitwiseOp_ldiff_left, digitwiseOp, digitwise_at_zero]; rfl
              simp only [Int.lor, hld]
              exact G.g6.zOrZeroNeg (numeral (b + 1))
      | succ a =>
          cases y with
          | ofNat n =>
              cases n with
              | zero => simp [Int.lor]; exact G.g6.zOrPosZero (numeral (a + 1))
              | succ b =>
                  have hd := closed_digitwise G true true true (a + 1) (b + 1)
                  rw [digitwiseOp_or] at hd
                  exact G.g6.zOrPosPos _ _ _ _ hd (closed_mkPos G ((a + 1) ||| (b + 1)))
          | negSucc b =>
              have hp := closed_previous G (show b + 1 ≠ 0 from Nat.succ_ne_zero b); rw [Nat.add_sub_cancel] at hp
              have hd := closed_digitwise G true false false (a + 1) b
              rw [digitwiseOp_ldiff_right] at hd
              exact G.g6.zOrPosNeg _ _ _ _ _ hp hd (closed_following G (Nat.ldiff b (a + 1)))
  | negSucc a =>
      cases y with
      | ofNat n =>
          cases n with
          | zero =>
              have hld : Nat.ldiff a 0 = a := by
                rw [← digitwiseOp_ldiff_left, digitwiseOp, digitwise_at_zero]; rfl
              simp only [Int.lor, hld]
              exact G.g6.zOrNegZero (numeral (a + 1))
          | succ b =>
              have hp := closed_previous G (show a + 1 ≠ 0 from Nat.succ_ne_zero a); rw [Nat.add_sub_cancel] at hp
              have hd := closed_digitwise G false true false a (b + 1)
              rw [digitwiseOp_ldiff_left] at hd
              exact G.g6.zOrNegPos _ _ _ _ _ hp hd (closed_following G (Nat.ldiff a (b + 1)))
      | negSucc b =>
          have hpa := closed_previous G (show a + 1 ≠ 0 from Nat.succ_ne_zero a); rw [Nat.add_sub_cancel] at hpa
          have hpb := closed_previous G (show b + 1 ≠ 0 from Nat.succ_ne_zero b); rw [Nat.add_sub_cancel] at hpb
          have hd := closed_digitwise G false false true a b
          rw [digitwiseOp_and] at hd
          exact G.g6.zOrNegNeg _ _ _ _ _ _ hpa hpb hd (closed_following G (a &&& b))

theorem closed_zXor (x y : Int) : D ⟨Γ, hs, zXorJ (encodeZ x) (encodeZ y) (encodeZ (Int.xor x y))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero =>
          cases y with
          | ofNat n =>
              cases n with
              | zero => exact G.g6.zXorZeroZero
              | succ b => simp [Int.xor]; exact G.g6.zXorZeroPos (numeral (b + 1))
          | negSucc b => simp [Int.xor]; exact G.g6.zXorZeroNeg (numeral (b + 1))
      | succ a =>
          cases y with
          | ofNat n =>
              cases n with
              | zero => simp [Int.xor]; exact G.g6.zXorPosZero (numeral (a + 1))
              | succ b =>
                  have hd := closed_digitwise G true true false (a + 1) (b + 1)
                  rw [digitwiseOp_xor] at hd
                  exact G.g6.zXorPosPos _ _ _ _ hd (closed_mkPos G ((a + 1) ^^^ (b + 1)))
          | negSucc b =>
              have hp := closed_previous G (show b + 1 ≠ 0 from Nat.succ_ne_zero b); rw [Nat.add_sub_cancel] at hp
              have hd := closed_digitwise G true true false (a + 1) b
              rw [digitwiseOp_xor] at hd
              exact G.g6.zXorPosNeg _ _ _ _ _ hp hd (closed_following G ((a + 1) ^^^ b))
  | negSucc a =>
      cases y with
      | ofNat n =>
          cases n with
          | zero => simp [Int.xor]; exact G.g6.zXorNegZero (numeral (a + 1))
          | succ b =>
              have hp := closed_previous G (show a + 1 ≠ 0 from Nat.succ_ne_zero a); rw [Nat.add_sub_cancel] at hp
              have hd := closed_digitwise G true true false a (b + 1)
              rw [digitwiseOp_xor] at hd
              exact G.g6.zXorNegPos _ _ _ _ _ hp hd (closed_following G (a ^^^ (b + 1)))
      | negSucc b =>
          have hpa := closed_previous G (show a + 1 ≠ 0 from Nat.succ_ne_zero a); rw [Nat.add_sub_cancel] at hpa
          have hpb := closed_previous G (show b + 1 ≠ 0 from Nat.succ_ne_zero b); rw [Nat.add_sub_cancel] at hpb
          have hd := closed_digitwise G true true false a b
          rw [digitwiseOp_xor] at hd
          exact G.g6.zXorNegNeg _ _ _ _ _ _ hpa hpb hd (closed_mkPos G (a ^^^ b))

theorem closed_zShiftL (x y : Int) :
    D ⟨Γ, hs, zShiftLJ (encodeZ x) (encodeZ y) (encodeZOpt (if y < 0 then none else some (x <<< y)))⟩ := by
  cases y with
  | negSucc k =>
      rw [ite_eq_left (by simp [Int.negSucc_eq]; omega : Int.negSucc k < 0)]
      exact G.g7.zShlNegCount (encodeZ x) (numeral (k + 1))
  | ofNat n =>
      have hnot : ¬(Int.ofNat n < 0) := by simp [Int.ofNat_eq_natCast]
      rw [ite_eq_right hnot]
      cases n with
      | zero =>
          cases x with
          | ofNat m =>
              cases m with
              | zero => exact G.g7.zShlZeroZero
              | succ a =>
                  have hsh : Int.ofNat (a + 1) <<< Int.ofNat 0 = Int.ofNat (a + 1) := by
                    simp only [Int.ofNat_eq_natCast, Int.shiftLeft_natCast, Nat.shiftLeft_zero]
                  rw [hsh]; exact G.g7.zShlPosZero (numeral (a + 1))
          | negSucc a =>
              have hsh : Int.negSucc a <<< Int.ofNat 0 = Int.negSucc a := by
                change Int.negSucc a <<< ((0 : Nat) : Int) = _; rw [Int.shiftLeft_eq_mul_pow]; simp
              rw [hsh]; exact G.g7.zShlNegZero (numeral (a + 1))
      | succ k =>
          cases x with
          | ofNat m =>
              cases m with
              | zero =>
                  have hsh : Int.ofNat 0 <<< Int.ofNat (k + 1) = 0 := Int.zero_shiftLeft' _
                  rw [hsh]; exact G.g7.zShlZeroPos (numeral (k + 1))
              | succ a =>
                  have hsh : Int.ofNat (a + 1) <<< Int.ofNat (k + 1) = (((a + 1) <<< (k + 1) : Nat) : Int) := by
                    simp only [Int.ofNat_eq_natCast, Int.shiftLeft_natCast]
                  rw [hsh]
                  exact G.g7.zShlPosPos _ _ _ _ (closed_shiftLDigits G (a + 1) (k + 1))
                    (closed_mkPos G ((a + 1) <<< (k + 1)))
          | negSucc a =>
              have hsh : Int.negSucc a <<< Int.ofNat (k + 1) = -(((a + 1) <<< (k + 1) : Nat) : Int) := by
                change Int.negSucc a <<< ((k + 1 : Nat) : Int) = _
                rw [Int.shiftLeft_eq_mul_pow, Nat.shiftLeft_eq]
                simp only [Int.negSucc_eq]; push_cast; ring
              rw [hsh]
              exact G.g7.zShlNegPos _ _ _ _ (closed_shiftLDigits G (a + 1) (k + 1))
                (closed_mkNeg G ((a + 1) <<< (k + 1)))

theorem closed_zShiftR (x y : Int) :
    D ⟨Γ, hs, zShiftRJ (encodeZ x) (encodeZ y) (encodeZOpt (if y < 0 then none else some (x >>> y)))⟩ := by
  cases y with
  | negSucc k =>
      rw [ite_eq_left (by simp [Int.negSucc_eq]; omega : Int.negSucc k < 0)]
      exact G.g7.zShrNegCount (encodeZ x) (numeral (k + 1))
  | ofNat n =>
      have hnot : ¬(Int.ofNat n < 0) := by simp [Int.ofNat_eq_natCast]
      rw [ite_eq_right hnot]
      cases n with
      | zero =>
          cases x with
          | ofNat m =>
              cases m with
              | zero => exact G.g7.zShrZeroZero
              | succ a =>
                  have hsh : Int.ofNat (a + 1) >>> Int.ofNat 0 = Int.ofNat (a + 1) := by
                    simp only [Int.ofNat_eq_natCast, Int.shiftRight_natCast, Nat.shiftRight_zero]
                  rw [hsh]; exact G.g7.zShrPosZero (numeral (a + 1))
          | negSucc a =>
              have hsh : Int.negSucc a >>> Int.ofNat 0 = Int.negSucc a := by
                change Int.negSucc a >>> ((0 : Nat) : Int) = _; rw [Int.shiftRight_negSucc]; simp
              rw [hsh]; exact G.g7.zShrNegZero (numeral (a + 1))
      | succ k =>
          cases x with
          | ofNat m =>
              cases m with
              | zero =>
                  have hsh : Int.ofNat 0 >>> Int.ofNat (k + 1) = 0 := Int.zero_shiftRight' _
                  rw [hsh]; exact G.g7.zShrZeroPos (numeral (k + 1))
              | succ a =>
                  have hsh : Int.ofNat (a + 1) >>> Int.ofNat (k + 1) = (((a + 1) >>> (k + 1) : Nat) : Int) := by
                    simp only [Int.ofNat_eq_natCast, Int.shiftRight_natCast]
                  rw [hsh]
                  exact G.g7.zShrPosPos _ _ _ _ (closed_shiftRDigits G (a + 1) (k + 1))
                    (closed_mkPos G ((a + 1) >>> (k + 1)))
          | negSucc a =>
              have hp := closed_previous G (show a + 1 ≠ 0 from Nat.succ_ne_zero a); rw [Nat.add_sub_cancel] at hp
              have hsh : Int.negSucc a >>> Int.ofNat (k + 1) = Int.negSucc (a >>> (k + 1)) := by
                change Int.negSucc a >>> ((k + 1 : Nat) : Int) = _; exact Int.shiftRight_negSucc a (k + 1)
              rw [hsh]
              exact G.g7.zShrNegPos _ _ _ _ _ hp (closed_shiftRDigits G a (k + 1))
                (closed_following G (a >>> (k + 1)))

theorem closed_zBitLen (x : Int) :
    D ⟨Γ, hs, zBitLenJ (encodeZ x) (encodeZ (x.natAbs.size : Int))⟩ := by
  cases x with
  | ofNat m =>
      cases m with
      | zero => exact G.g7.zBitLenZero
      | succ a =>
          exact G.g7.zBitLenPos _ _ _ (closed_bitLenDigits G (a + 1)) (closed_mkPos G (a + 1).size)
  | negSucc a =>
      exact G.g7.zBitLenNeg _ _ _ (closed_bitLenDigits G (a + 1)) (closed_mkPos G (a + 1).size)

theorem closed_textLenDigits (s : List UInt8) :
    D ⟨Γ, hs, textLenDigitsJ (encodeText s) (numeral s.length)⟩ := by
  induction s with
  | nil => rw [List.length_nil, numeral_zero]; exact G.g7.textLenNil
  | cons u us ih =>
      rw [List.length_cons]
      exact G.g7.textLenCons (encodeByte u) _ _ _ ih (closed_following G us.length)

theorem closed_textAppend (s₁ s₂ : List UInt8) :
    D ⟨Γ, hs, textAppendJ (encodeText s₁) (encodeText s₂) (encodeText (s₁ ++ s₂))⟩ := by
  induction s₁ with
  | nil => exact G.g7.textAppendNil (encodeText s₂)
  | cons u us ih => exact G.g7.textAppendCons (encodeByte u) _ _ _ ih

theorem closed_textLen (s : List UInt8) :
    D ⟨Γ, hs, textLenJ (encodeText s) (encodeZ (s.length : Int))⟩ :=
  G.g7.textLen _ _ _ (closed_textLenDigits G s) (closed_mkPos G s.length)

end ClosedCompleteness

end Completeness

/-! ## General Mathematical Adequacy: Soundness, Totality, and Uniqueness for All 43 Judgments -/

section Adequacy
set_option smartUnfolding false
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
  (X : Places V) (M : Places B.Names) (C : GuardedPremises.Interpretation B)
  {I : Instances Judged B} {Γ : List (Ty H V)} {hs : Facts Judged B Γ}

/-- Derivability in `BinArithText.module` under inference laws `I` and hypotheses `hs`. -/
abbrev Derives (C : GuardedPremises.Interpretation B) (I : Instances Judged B)
    (hs : Facts Judged B Γ) (j : J B Γ) : Prop :=
  DerivesWith (reconstructed text) B C I ⟨Γ, hs, j⟩

include X M

theorem allGroupsClosed_derives : AllGroupsClosed (DerivesWith (reconstructed text) B C I) hs := by
  have hclosed : (pageOf text).Closed B (DerivesWith (reconstructed text) B C I) :=
    ((pageOf text).closed_logic B C _).mp
      ((closedOf_split (inferences text) C ofClaims_text _).mpr (derivesWith_closed (reconstructed text) B C I).1)
  exact allGroupsClosed_of_closed X M hclosed hs

theorem derives_apart_of_ne (hadm : AdmissibleLaws X M I) {s : Ty H V} {l r : T B Γ s} (hne : l ≠ r) :
    Derives C I hs (apartJ l r) := by
  have hI := (derivesWith_closed (reconstructed text) B C I).2
  exact hI [] ⟨Γ, hs, apartJ l r⟩ (hadm.hasApart [] _ (.neq hs l r hne)) (fun _ hm => nomatch hm)

/-! ### Unsigned `Digits` Judgments (18 judgments) -/

theorem derives_following_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (followingJ (numeral m) c) ↔ c = numeral (m + 1) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_following (allGroupsClosed_derives X M C) m⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 0 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m (tree_numeral X M m)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_previous_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (previousJ (numeral m) c) ↔ m ≠ 0 ∧ c = numeral (m - 1) := by
  refine ⟨fun hder => ?_, fun ⟨hm, hc⟩ => hc ▸ closed_previous (allGroupsClosed_derives X M C) hm⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 1 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  obtain ⟨hm, htree⟩ := h m (tree_numeral X M m)
  rw [← tree_numeral X M] at htree
  exact ⟨hm, (coding numbers X M).tree_injective htree⟩

theorem derives_doubled_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (doubledJ (numeral m) c) ↔ c = numeral (2 * m) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_doubled (allGroupsClosed_derives X M C) m⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 2 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m (tree_numeral X M m)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_follows_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (bi : Bool) (m : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (followsJ (bitTerm bi) (numeral m) c) ↔ c = numeral (2 * m + bi.toNat) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_follows (allGroupsClosed_derives X M C) bi m⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 3 []) (.cons 0 ((coding numbers X M).tree (bitTerm bi : T B Γ bitTy))
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h bi m (tree_bitTerm X M bi) (tree_numeral X M m)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_sum_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (sumJ (numeral m) (numeral n) c) ↔ c = numeral (m + n) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_sum (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 4 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_cmpTie_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (o1 o2 : Ordering) (r : T B Γ cmpTy) :
    Derives C I hs (cmpTieJ (cmpTerm o1) (cmpTerm o2) r) ↔ r = cmpTerm (o1.then o2) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_cmpTie (allGroupsClosed_derives X M C) o1 o2⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 5 []) (.cons 0 ((coding numbers X M).tree (cmpTerm o1 : T B Γ cmpTy))
    (.cons 0 ((coding numbers X M).tree (cmpTerm o2 : T B Γ cmpTy))
    (.cons 0 ((coding numbers X M).tree r) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h o1 o2 (tree_cmpTerm X M o1) (tree_cmpTerm X M o2)
  rw [← tree_cmpTerm X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_cmpDigits_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (r : T B Γ cmpTy) :
    Derives C I hs (cmpDigitsJ (numeral m) (numeral n) r) ↔ r = cmpTerm (compare m n) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_cmpDigits (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 6 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree r) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_cmpTerm X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_cmpIsLt_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (o : Ordering) (b : T B Γ boolTy) :
    Derives C I hs (cmpIsLtJ (cmpTerm o) b) ↔ b = boolTerm (o == .lt) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_cmpIsLt (allGroupsClosed_derives X M C) o⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 7 []) (.cons 0 ((coding numbers X M).tree (cmpTerm o : T B Γ cmpTy))
    (.cons 0 ((coding numbers X M).tree b) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h o (tree_cmpTerm X M o)
  rw [← tree_boolTerm X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_difference_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (differenceJ (numeral m) (numeral n) c) ↔ n ≤ m ∧ c = numeral (m - n) := by
  refine ⟨fun hder => ?_, fun ⟨hle, hc⟩ => hc ▸ closed_difference (allGroupsClosed_derives X M C) hle⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 8 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  obtain ⟨hle, htree⟩ := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_numeral X M] at htree
  exact ⟨hle, (coding numbers X M).tree_injective htree⟩

theorem derives_product_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (productJ (numeral m) (numeral n) c) ↔ c = numeral (m * n) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_product (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 9 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_reduced_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (bit : T B Γ bitTy) (out : T B Γ digitsTy) :
    Derives C I hs (reducedJ (numeral m) (numeral n) bit out) ↔
      bit = bitTerm (decide (n ≤ m)) ∧ out = numeral (if m < n then m else m - n) := by
  refine ⟨fun hder => ?_, fun ⟨hb, ho⟩ => hb ▸ ho ▸ closed_reduced (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 10 []) (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree bit) (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  obtain ⟨hb, ho⟩ := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_bitTerm X M] at hb
  rw [← tree_numeral X M] at ho
  exact ⟨(coding numbers X M).tree_injective hb, (coding numbers X M).tree_injective ho⟩

theorem derives_reducedStep_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (bit : T B Γ bitTy) (out : T B Γ digitsTy) :
    Derives C I hs (reducedStepJ (cmpTerm (compare m n)) (numeral m) (numeral n) bit out) ↔
      bit = bitTerm (decide (n ≤ m)) ∧ out = numeral (if m < n then m else m - n) := by
  refine ⟨fun hder => ?_, fun ⟨hb, ho⟩ => hb ▸ ho ▸ closed_reducedStep (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 11 [])
    (.cons 0 ((coding numbers X M).tree (cmpTerm (compare m n) : T B Γ cmpTy))
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree bit) (.cons 0 ((coding numbers X M).tree out) .nil)))))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  obtain ⟨hb, ho⟩ := h m n (tree_cmpTerm X M (compare m n)) (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_bitTerm X M] at hb
  rw [← tree_numeral X M] at ho
  exact ⟨(coding numbers X M).tree_injective hb, (coding numbers X M).tree_injective ho⟩

theorem derives_divModDigits_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) {n : Nat} (hn : n ≠ 0) (q r : T B Γ digitsTy) :
    Derives C I hs (divModDigitsJ (numeral m) (numeral n) q r) ↔
      q = numeral (m / n) ∧ r = numeral (m % n) := by
  refine ⟨fun hder => ?_, fun ⟨hq, hr⟩ => hq ▸ hr ▸ closed_divModDigits (allGroupsClosed_derives X M C) m hn⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 12 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree q) (.cons 0 ((coding numbers X M).tree r) .nil))))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  obtain ⟨hq, hr⟩ := h m n (tree_numeral X M m) (tree_numeral X M n) hn
  rw [← tree_numeral X M] at hq hr
  exact ⟨(coding numbers X M).tree_injective hq, (coding numbers X M).tree_injective hr⟩

/-- Euclidean specification of `divModDigits`: `m = q * n + r ∧ r < n`. -/
theorem derives_divModDigits_euclidean (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) {n : Nat} (hn : n ≠ 0) {q r : T B Γ digitsTy}
    (hder : Derives C I hs (divModDigitsJ (numeral m) (numeral n) q r)) :
    ∃ qn rn : Nat, q = numeral qn ∧ r = numeral rn ∧ m = qn * n + rn ∧ rn < n := by
  obtain ⟨hq, hr⟩ := (derives_divModDigits_iff X M C hadm hclean m hn q r).mp hder
  exact ⟨m / n, m % n, hq, hr, by have := Nat.div_add_mod m n; linarith, Nat.mod_lt m (Nat.pos_of_ne_zero hn)⟩

theorem derives_digitwise_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (bi bj bk : Bool) (m n : Nat) (c : T B Γ digitsTy) :
    Derives C I hs (digitwiseJ (bitTerm bi) (bitTerm bj) (bitTerm bk) (numeral m) (numeral n) c) ↔
      c = numeral (digitwiseOp bi bj bk m n) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_digitwise (allGroupsClosed_derives X M C) bi bj bk m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 13 [])
    (.cons 0 ((coding numbers X M).tree (bitTerm bi : T B Γ bitTy))
    (.cons 0 ((coding numbers X M).tree (bitTerm bj : T B Γ bitTy))
    (.cons 0 ((coding numbers X M).tree (bitTerm bk : T B Γ bitTy))
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree c) .nil))))))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h bi bj bk m n (tree_bitTerm X M bi) (tree_bitTerm X M bj) (tree_bitTerm X M bk)
    (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_shiftLDigits_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (r : T B Γ digitsTy) :
    Derives C I hs (shiftLDigitsJ (numeral m) (numeral n) r) ↔ r = numeral (m <<< n) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_shiftLDigits (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 14 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree r) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_shiftLPos_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    {m : Nat} (hm : m ≠ 0) (n : Nat) (r : T B Γ digitsTy) :
    Derives C I hs (shiftLPosJ (numeral m) (numeral n) r) ↔ r = numeral (m <<< n) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_shiftLPos (allGroupsClosed_derives X M C) hm n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 15 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree r) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n hm (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_shiftRDigits_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (r : T B Γ digitsTy) :
    Derives C I hs (shiftRDigitsJ (numeral m) (numeral n) r) ↔ r = numeral (m >>> n) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_shiftRDigits (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 16 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree r) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_bitLenDigits_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) (n : T B Γ digitsTy) :
    Derives C I hs (bitLenDigitsJ (numeral m) n) ↔ n = numeral m.size := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_bitLenDigits (allGroupsClosed_derives X M C) m⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 17 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree n) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m (tree_numeral X M m)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

/-! ### Signed Helper Judgments (8 judgments) -/

theorem derives_mkPos_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) (z : T B Γ zTy) :
    Derives C I hs (mkPosJ (numeral m) z) ↔ z = encodeZ (m : Int) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_mkPos (allGroupsClosed_derives X M C) m⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 18 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree z) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m (tree_numeral X M m)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_mkNeg_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m : Nat) (z : T B Γ zTy) :
    Derives C I hs (mkNegJ (numeral m) z) ↔ z = encodeZ (-(m : Int)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_mkNeg (allGroupsClosed_derives X M C) m⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 19 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree z) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m (tree_numeral X M m)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zNegate_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x : Int) (b : T B Γ zTy) :
    Derives C I hs (zNegateJ (encodeZ x) b) ↔ b = encodeZ (-x) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zNegate (allGroupsClosed_derives X M C) x⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 20 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree b) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x (tree_encodeZ X M x)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zAddDiff_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (out : T B Γ zTy) :
    Derives C I hs (zAddDiffJ (cmpTerm (compare m n)) (numeral m) (numeral n) out) ↔
      out = encodeZ ((m : Int) - (n : Int)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zAddDiff (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 21 [])
    (.cons 0 ((coding numbers X M).tree (cmpTerm (compare m n) : T B Γ cmpTy))
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree out) .nil))))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_cmpTerm X M (compare m n)) (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_modFlipPos_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    {m n : Nat} (hlt : m < n) (out : T B Γ zTy) :
    Derives C I hs (modFlipPosJ (numeral m) (numeral n) out) ↔
      out = encodeZ (if m = 0 then 0 else ((n - m : Nat) : Int)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_modFlipPos (allGroupsClosed_derives X M C) hlt⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 22 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n hlt (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_modFlipNeg_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    {m n : Nat} (hlt : m < n) (out : T B Γ zTy) :
    Derives C I hs (modFlipNegJ (numeral m) (numeral n) out) ↔
      out = encodeZ (if m = 0 then 0 else -((n - m : Nat) : Int)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_modFlipNeg (allGroupsClosed_derives X M C) hlt⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 23 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n hlt (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_exactPos_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (out : T B Γ zOptTy) :
    Derives C I hs (exactPosJ (numeral m) (numeral n) out) ↔
      out = encodeZOpt (if n = 0 then some (m : Int) else none) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_exactPos (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 24 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_encodeZOpt X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_exactNeg_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (m n : Nat) (out : T B Γ zOptTy) :
    Derives C I hs (exactNegJ (numeral m) (numeral n) out) ↔
      out = encodeZOpt (if n = 0 then some (-(m : Int)) else none) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_exactNeg (allGroupsClosed_derives X M C) m n⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 25 [])
    (.cons 0 ((coding numbers X M).tree (numeral m : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree (numeral n : T B Γ digitsTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h m n (tree_numeral X M m) (tree_numeral X M n)
  rw [← tree_encodeZOpt X M] at htree
  exact (coding numbers X M).tree_injective htree

/-! ### Public Signed Integer Operations (13 judgments) -/

theorem derives_zAdd_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (c : T B Γ zTy) :
    Derives C I hs (zAddJ (encodeZ x) (encodeZ y) c) ↔ c = encodeZ (x + y) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zAdd (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 26 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zSub_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (c : T B Γ zTy) :
    Derives C I hs (zSubJ (encodeZ x) (encodeZ y) c) ↔ c = encodeZ (x - y) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zSub (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 27 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zMul_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (c : T B Γ zTy) :
    Derives C I hs (zMulJ (encodeZ x) (encodeZ y) c) ↔ c = encodeZ (x * y) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zMul (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 28 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zLess_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (out : T B Γ boolTy) :
    Derives C I hs (zLessJ (encodeZ x) (encodeZ y) out) ↔ out = boolTerm (decide (x < y)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zLess (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 29 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_boolTerm X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zDifferent_terms_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (a b : T B Γ zTy) :
    Derives C I hs (zDifferentJ a b) ↔ a ≠ b := by
  refine ⟨fun hder => ?_, fun hne => (allGroupsClosed_derives X M C).g4.zDiff a b (derives_apart_of_ne X M C hadm hne)⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 30 [])
    (.cons 0 ((coding numbers X M).tree a) (.cons 0 ((coding numbers X M).tree b) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  exact fun heq => h (congrArg (coding numbers X M).tree heq)

theorem derives_zDifferent_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) :
    Derives C I hs (zDifferentJ (encodeZ x) (encodeZ y)) ↔ x ≠ y :=
  (derives_zDifferent_terms_iff X M C hadm hclean _ _).trans
    ⟨fun h hxy => h (congrArg encodeZ hxy), fun h heq => h (encodeZ_injective heq)⟩

theorem derives_zMod_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (out : T B Γ zOptTy) :
    Derives C I hs (zModJ (encodeZ x) (encodeZ y) out) ↔
      out = encodeZOpt (if y = 0 then none else some (Int.fmod x y)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zMod (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 31 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZOpt X M] at htree
  exact (coding numbers X M).tree_injective htree

/-- For positive divisors `y > 0`, `zMod` coincides with Euclidean modulo `Int.emod`. -/
theorem derives_zMod_pos_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x : Int) {y : Int} (hy : 0 < y) (out : T B Γ zOptTy) :
    Derives C I hs (zModJ (encodeZ x) (encodeZ y) out) ↔ out = encodeZOpt (some (Int.emod x y)) := by
  rw [derives_zMod_iff X M C hadm hclean, ite_eq_right (by omega : y ≠ 0),
      Int.fmod_eq_emod_of_nonneg x (by omega)]; rfl

/-- Algebraic floored-modulo specification: whenever `y ≠ 0`, `zMod x y` yields the unique `r` with
`x = y * Int.fdiv x y + r` and `r` strictly bounded on the side of `y`. -/
theorem derives_zMod_floored_spec (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x : Int) {y : Int} (hy : y ≠ 0) {out : T B Γ zOptTy}
    (hder : Derives C I hs (zModJ (encodeZ x) (encodeZ y) out)) :
    ∃ r : Int, out = encodeZOpt (some r) ∧
      x = y * Int.fdiv x y + r ∧
      (0 < y → 0 ≤ r ∧ r < y) ∧
      (y < 0 → y < r ∧ r ≤ 0) := by
  have hout := (derives_zMod_iff X M C hadm hclean x y out).mp hder
  rw [ite_eq_right hy] at hout
  refine ⟨Int.fmod x y, hout, (Int.mul_fdiv_add_fmod x y).symm, fun hpos => ?_, fun hneg => ?_⟩
  · exact ⟨Int.fmod_nonneg_of_pos x hpos, Int.fmod_lt_of_pos x hpos⟩
  · rw [Int.fmod_eq_emod]
    have hnot : ¬(0 ≤ y) := by omega
    simp only [hnot, false_or, Int.dvd_iff_emod_eq_zero]
    have h0 : 0 ≤ x % y := Int.emod_nonneg x hy
    have hlt : x % y < -y := by
      have := Int.emod_lt_abs x hy
      have habs : |y| = -y := abs_of_neg hneg
      linarith
    by_cases hdiv : x % y = 0
    · simp [hdiv]; omega
    · simp [hdiv]; omega

theorem derives_zExactDiv_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (out : T B Γ zOptTy) :
    Derives C I hs (zExactDivJ (encodeZ x) (encodeZ y) out) ↔
      out = encodeZOpt (if y ≠ 0 ∧ y ∣ x then some (x / y) else none) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zExactDiv (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 32 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZOpt X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zAnd_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (c : T B Γ zTy) :
    Derives C I hs (zAndJ (encodeZ x) (encodeZ y) c) ↔ c = encodeZ (Int.land x y) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zAnd (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 33 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zOr_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (c : T B Γ zTy) :
    Derives C I hs (zOrJ (encodeZ x) (encodeZ y) c) ↔ c = encodeZ (Int.lor x y) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zOr (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 34 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_zXor_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (c : T B Γ zTy) :
    Derives C I hs (zXorJ (encodeZ x) (encodeZ y) c) ↔ c = encodeZ (Int.xor x y) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zXor (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 35 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree c) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

/-- Two's-complement bit-for-bit soundness of `zAnd`, `zOr`, and `zXor` for all `x, y : ℤ`. -/
theorem derives_bitwise_testBit (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) {cAnd cOr cXor : T B Γ zTy}
    (hAnd : Derives C I hs (zAndJ (encodeZ x) (encodeZ y) cAnd))
    (hOr : Derives C I hs (zOrJ (encodeZ x) (encodeZ y) cOr))
    (hXor : Derives C I hs (zXorJ (encodeZ x) (encodeZ y) cXor)) :
    ∃ zAnd zOr zXor : Int,
      cAnd = encodeZ zAnd ∧ cOr = encodeZ zOr ∧ cXor = encodeZ zXor ∧
      ∀ k : Nat,
        zAnd.testBit k = (x.testBit k && y.testBit k) ∧
        zOr.testBit k = (x.testBit k || y.testBit k) ∧
        zXor.testBit k = Bool.xor (x.testBit k) (y.testBit k) := by
  exact ⟨Int.land x y, Int.lor x y, Int.xor x y,
    (derives_zAnd_iff X M C hadm hclean x y cAnd).mp hAnd,
    (derives_zOr_iff X M C hadm hclean x y cOr).mp hOr,
    (derives_zXor_iff X M C hadm hclean x y cXor).mp hXor,
    fun k => ⟨Int.testBit_land x y k, Int.testBit_lor x y k, Int.testBit_lxor x y k⟩⟩

theorem derives_zShiftL_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (out : T B Γ zOptTy) :
    Derives C I hs (zShiftLJ (encodeZ x) (encodeZ y) out) ↔
      out = encodeZOpt (if y < 0 then none else some (x <<< y)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zShiftL (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 36 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZOpt X M] at htree
  exact (coding numbers X M).tree_injective htree

/-- For non-negative shift counts `k : ℕ`, `zShiftL x k` computes `x * 2 ^ k`. -/
theorem derives_zShiftL_nonneg_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x : Int) (k : Nat) (out : T B Γ zOptTy) :
    Derives C I hs (zShiftLJ (encodeZ x) (encodeZ (k : Int)) out) ↔
      out = encodeZOpt (some (x * (2 : Int) ^ k)) := by
  rw [derives_zShiftL_iff X M C hadm hclean, ite_eq_right (by omega : ¬((k : Int) < 0)),
      Int.shiftLeft_eq_mul_pow]
  norm_cast

theorem derives_zShiftR_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (out : T B Γ zOptTy) :
    Derives C I hs (zShiftRJ (encodeZ x) (encodeZ y) out) ↔
      out = encodeZOpt (if y < 0 then none else some (x >>> y)) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zShiftR (allGroupsClosed_derives X M C) x y⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 37 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree (encodeZ y : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree out) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x y (tree_encodeZ X M x) (tree_encodeZ X M y)
  rw [← tree_encodeZOpt X M] at htree
  exact (coding numbers X M).tree_injective htree

/-- For non-negative shift counts `k : ℕ`, `zShiftR x k` computes arithmetic right shift `⌊x / 2 ^ k⌋`. -/
theorem derives_zShiftR_nonneg_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x : Int) (k : Nat) (out : T B Γ zOptTy) :
    Derives C I hs (zShiftRJ (encodeZ x) (encodeZ (k : Int)) out) ↔
      out = encodeZOpt (some (Int.fdiv x ((2 : Int) ^ k))) := by
  rw [derives_zShiftR_iff X M C hadm hclean, ite_eq_right (by omega : ¬((k : Int) < 0)),
      int_shiftRight_eq_fdiv]

theorem derives_zBitLen_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x : Int) (out : T B Γ zTy) :
    Derives C I hs (zBitLenJ (encodeZ x) out) ↔ out = encodeZ (x.natAbs.size : Int) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_zBitLen (allGroupsClosed_derives X M C) x⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 38 [])
    (.cons 0 ((coding numbers X M).tree (encodeZ x : T B Γ zTy))
    (.cons 0 ((coding numbers X M).tree out) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h x (tree_encodeZ X M x)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

/-! ### Flat-Byte Text Operations (4 judgments) -/

theorem derives_textLenDigits_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (s : List UInt8) (n : T B Γ digitsTy) :
    Derives C I hs (textLenDigitsJ (encodeText s) n) ↔ n = numeral s.length := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_textLenDigits (allGroupsClosed_derives X M C) s⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 39 [])
    (.cons 0 ((coding numbers X M).tree (encodeText s : T B Γ textTy))
    (.cons 0 ((coding numbers X M).tree n) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h s (tree_encodeText X M s)
  rw [← tree_numeral X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_textAppend_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (s₁ s₂ : List UInt8) (r : T B Γ textTy) :
    Derives C I hs (textAppendJ (encodeText s₁) (encodeText s₂) r) ↔ r = encodeText (s₁ ++ s₂) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_textAppend (allGroupsClosed_derives X M C) s₁ s₂⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 40 [])
    (.cons 0 ((coding numbers X M).tree (encodeText s₁ : T B Γ textTy))
    (.cons 0 ((coding numbers X M).tree (encodeText s₂ : T B Γ textTy))
    (.cons 0 ((coding numbers X M).tree r) .nil)))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h s₁ s₂ (tree_encodeText X M s₁) (tree_encodeText X M s₂)
  rw [← tree_encodeText X M] at htree
  exact (coding numbers X M).tree_injective htree

theorem derives_textDifferent_terms_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (a b : T B Γ textTy) :
    Derives C I hs (textDifferentJ a b) ↔ a ≠ b := by
  refine ⟨fun hder => ?_, fun hne => (allGroupsClosed_derives X M C).g7.textDiff a b (derives_apart_of_ne X M C hadm hne)⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 41 [])
    (.cons 0 ((coding numbers X M).tree a) (.cons 0 ((coding numbers X M).tree b) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  exact fun heq => h (congrArg (coding numbers X M).tree heq)

theorem derives_textDifferent_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (s₁ s₂ : List UInt8) :
    Derives C I hs (textDifferentJ (encodeText s₁) (encodeText s₂)) ↔ s₁ ≠ s₂ :=
  (derives_textDifferent_terms_iff X M C hadm hclean _ _).trans
    ⟨fun h hs => h (congrArg encodeText hs), fun h heq => h (encodeText_injective heq)⟩

theorem derives_textLen_iff (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (s : List UInt8) (z : T B Γ zTy) :
    Derives C I hs (textLenJ (encodeText s) z) ↔ z = encodeZ (s.length : Int) := by
  refine ⟨fun hder => ?_, fun h => h ▸ closed_textLen (allGroupsClosed_derives X M C) s⟩
  have h := holdsTree_of_derives X M C hadm hclean hder
  change HoldsTree (.node (.judgment 42 [])
    (.cons 0 ((coding numbers X M).tree (encodeText s : T B Γ textTy))
    (.cons 0 ((coding numbers X M).tree z) .nil))) at h
  simp only [HoldsTree, HoldsDecl, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h
  have htree := h s (tree_encodeText X M s)
  rw [← tree_encodeZ X M] at htree
  exact (coding numbers X M).tree_injective htree

/-! ### Explicit Determinism & Totality Corollaries -/

theorem zAdd_unique (hadm : AdmissibleLaws X M I) (hclean : Clean hs) (x y : Int) {c₁ c₂ : T B Γ zTy}
    (h1 : Derives C I hs (zAddJ (encodeZ x) (encodeZ y) c₁))
    (h2 : Derives C I hs (zAddJ (encodeZ x) (encodeZ y) c₂)) : c₁ = c₂ := by
  rw [(derives_zAdd_iff X M C hadm hclean x y c₁).mp h1,
      (derives_zAdd_iff X M C hadm hclean x y c₂).mp h2]

theorem zMod_unique (hadm : AdmissibleLaws X M I) (hclean : Clean hs) (x y : Int) {o₁ o₂ : T B Γ zOptTy}
    (h1 : Derives C I hs (zModJ (encodeZ x) (encodeZ y) o₁))
    (h2 : Derives C I hs (zModJ (encodeZ x) (encodeZ y) o₂)) : o₁ = o₂ := by
  rw [(derives_zMod_iff X M C hadm hclean x y o₁).mp h1,
      (derives_zMod_iff X M C hadm hclean x y o₂).mp h2]

theorem zExactDiv_unique (hadm : AdmissibleLaws X M I) (hclean : Clean hs) (x y : Int) {o₁ o₂ : T B Γ zOptTy}
    (h1 : Derives C I hs (zExactDivJ (encodeZ x) (encodeZ y) o₁))
    (h2 : Derives C I hs (zExactDivJ (encodeZ x) (encodeZ y) o₂)) : o₁ = o₂ := by
  rw [(derives_zExactDiv_iff X M C hadm hclean x y o₁).mp h1,
      (derives_zExactDiv_iff X M C hadm hclean x y o₂).mp h2]

theorem textAppend_unique (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (s₁ s₂ : List UInt8) {r₁ r₂ : T B Γ textTy}
    (h1 : Derives C I hs (textAppendJ (encodeText s₁) (encodeText s₂) r₁))
    (h2 : Derives C I hs (textAppendJ (encodeText s₁) (encodeText s₂) r₂)) : r₁ = r₂ := by
  rw [(derives_textAppend_iff X M C hadm hclean s₁ s₂ r₁).mp h1,
      (derives_textAppend_iff X M C hadm hclean s₁ s₂ r₂).mp h2]

/-- Summary theorem: every total public signed integer and text judgment of `BinArithText.module`
has a unique canonical derivable answer under `ApartLaw` (and under `EqualityLaw ⊔ ApartLaw`). -/
theorem public_judgments_total_and_unique (hadm : AdmissibleLaws X M I) (hclean : Clean hs)
    (x y : Int) (s₁ s₂ : List UInt8) :
    (∃! c, Derives C I hs (zNegateJ (encodeZ x) c)) ∧
    (∃! c, Derives C I hs (zAddJ (encodeZ x) (encodeZ y) c)) ∧
    (∃! c, Derives C I hs (zSubJ (encodeZ x) (encodeZ y) c)) ∧
    (∃! c, Derives C I hs (zMulJ (encodeZ x) (encodeZ y) c)) ∧
    (∃! b, Derives C I hs (zLessJ (encodeZ x) (encodeZ y) b)) ∧
    (∃! o, Derives C I hs (zModJ (encodeZ x) (encodeZ y) o)) ∧
    (∃! o, Derives C I hs (zExactDivJ (encodeZ x) (encodeZ y) o)) ∧
    (∃! c, Derives C I hs (zAndJ (encodeZ x) (encodeZ y) c)) ∧
    (∃! c, Derives C I hs (zOrJ (encodeZ x) (encodeZ y) c)) ∧
    (∃! c, Derives C I hs (zXorJ (encodeZ x) (encodeZ y) c)) ∧
    (∃! o, Derives C I hs (zShiftLJ (encodeZ x) (encodeZ y) o)) ∧
    (∃! o, Derives C I hs (zShiftRJ (encodeZ x) (encodeZ y) o)) ∧
    (∃! c, Derives C I hs (zBitLenJ (encodeZ x) c)) ∧
    (∃! r, Derives C I hs (textAppendJ (encodeText s₁) (encodeText s₂) r)) ∧
    (∃! z, Derives C I hs (textLenJ (encodeText s₁) z)) := by
  refine ⟨⟨_, (derives_zNegate_iff X M C hadm hclean x _).mpr rfl, fun _ h => (derives_zNegate_iff X M C hadm hclean x _).mp h⟩,
          ⟨_, (derives_zAdd_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zAdd_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zSub_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zSub_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zMul_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zMul_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zLess_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zLess_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zMod_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zMod_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zExactDiv_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zExactDiv_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zAnd_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zAnd_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zOr_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zOr_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zXor_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zXor_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zShiftL_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zShiftL_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zShiftR_iff X M C hadm hclean x y _).mpr rfl, fun _ h => (derives_zShiftR_iff X M C hadm hclean x y _).mp h⟩,
          ⟨_, (derives_zBitLen_iff X M C hadm hclean x _).mpr rfl, fun _ h => (derives_zBitLen_iff X M C hadm hclean x _).mp h⟩,
          ⟨_, (derives_textAppend_iff X M C hadm hclean s₁ s₂ _).mpr rfl, fun _ h => (derives_textAppend_iff X M C hadm hclean s₁ s₂ _).mp h⟩,
          ⟨_, (derives_textLen_iff X M C hadm hclean s₁ _).mpr rfl, fun _ h => (derives_textLen_iff X M C hadm hclean s₁ _).mp h⟩⟩

/-! ### Positive & Negative Examples -/

/-- Positive example: floored modulo `(-7) mod 3 = 2`, `7 mod (-3) = -2`, `(-7) mod (-3) = -1`. -/
example :
    Derives C ApartLaw ([] : Facts Judged B Γ) (zModJ (encodeZ (-7)) (encodeZ 3) (encodeZOpt (some 2))) ∧
    Derives C ApartLaw ([] : Facts Judged B Γ) (zModJ (encodeZ 7) (encodeZ (-3)) (encodeZOpt (some (-2)))) ∧
    Derives C ApartLaw ([] : Facts Judged B Γ) (zModJ (encodeZ (-7)) (encodeZ (-3)) (encodeZOpt (some (-1)))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (derives_zMod_iff X M C (admissible_apartLaw X M) clean_nil (-7) 3 _).mpr (congrArg encodeZOpt (by decide))
  · exact (derives_zMod_iff X M C (admissible_apartLaw X M) clean_nil 7 (-3) _).mpr (congrArg encodeZOpt (by decide))
  · exact (derives_zMod_iff X M C (admissible_apartLaw X M) clean_nil (-7) (-3) _).mpr (congrArg encodeZOpt (by decide))

/-- Positive example: arithmetic right shift `(-5) >>> 1 = -3` and two's-complement `(-1) &&& 6 = 6`. -/
example :
    Derives C ApartLaw ([] : Facts Judged B Γ) (zShiftRJ (encodeZ (-5)) (encodeZ 1) (encodeZOpt (some (-3)))) ∧
    Derives C ApartLaw ([] : Facts Judged B Γ) (zAndJ (encodeZ (-1)) (encodeZ 6) (encodeZ 6)) := by
  refine ⟨?_, ?_⟩
  · exact (derives_zShiftR_iff X M C (admissible_apartLaw X M) clean_nil (-5) 1 _).mpr (congrArg encodeZOpt (by decide))
  · exact (derives_zAnd_iff X M C (admissible_apartLaw X M) clean_nil (-1) 6 _).mpr (by
      have hld : Nat.ldiff 6 0 = 6 := by
        rw [← digitwiseOp_ldiff_left, digitwiseOp, digitwise_at_zero]; rfl
      change encodeZ (6 : Int) = encodeZ (Int.ofNat (Nat.ldiff 6 0))
      rw [hld]; rfl)

/-- Positive example: exact division succeeds on multiples and returns `zNone` on non-multiples or zero. -/
example :
    Derives C ApartLaw ([] : Facts Judged B Γ) (zExactDivJ (encodeZ (-12)) (encodeZ 3) (encodeZOpt (some (-4)))) ∧
    Derives C ApartLaw ([] : Facts Judged B Γ) (zExactDivJ (encodeZ 7) (encodeZ 3) (encodeZOpt none)) ∧
    Derives C ApartLaw ([] : Facts Judged B Γ) (zExactDivJ (encodeZ 7) (encodeZ 0) (encodeZOpt none)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (derives_zExactDiv_iff X M C (admissible_apartLaw X M) clean_nil (-12) 3 _).mpr (congrArg encodeZOpt (by decide))
  · exact (derives_zExactDiv_iff X M C (admissible_apartLaw X M) clean_nil 7 3 _).mpr (congrArg encodeZOpt (by decide))
  · exact (derives_zExactDiv_iff X M C (admissible_apartLaw X M) clean_nil 7 0 _).mpr (congrArg encodeZOpt (by decide))

/-- Negative examples: partiality of `previous` at 0 and `difference` when `a < b`, irreflexivity of
`zDifferent` and `textDifferent`, and rejection of wrong arithmetic answers. -/
example (c : T B Γ digitsTy) :
    ¬ Derives C ApartLaw ([] : Facts Judged B Γ) (previousJ (numeral 0) c) ∧
    ¬ Derives C ApartLaw ([] : Facts Judged B Γ) (differenceJ (numeral 3) (numeral 5) c) ∧
    ¬ Derives C ApartLaw ([] : Facts Judged B Γ) (zDifferentJ (encodeZ 5) (encodeZ 5)) ∧
    ¬ Derives C ApartLaw ([] : Facts Judged B Γ) (textDifferentJ (encodeText [65]) (encodeText [65])) ∧
    ¬ Derives C ApartLaw ([] : Facts Judged B Γ) (zAddJ (encodeZ 2) (encodeZ 3) (encodeZ 6)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact ((derives_previous_iff X M C (admissible_apartLaw X M) clean_nil 0 c).mp h).1 rfl
  · intro h; exact absurd ((derives_difference_iff X M C (admissible_apartLaw X M) clean_nil 3 5 c).mp h).1 (by decide)
  · intro h; exact (derives_zDifferent_iff X M C (admissible_apartLaw X M) clean_nil 5 5).mp h rfl
  · intro h; exact (derives_textDifferent_iff X M C (admissible_apartLaw X M) clean_nil [65] [65]).mp h rfl
  · intro h
    have heq := encodeZ_injective ((derives_zAdd_iff X M C (admissible_apartLaw X M) clean_nil 2 3 _).mp h)
    omega

end Adequacy

end Mettapedia.Languages.MeTTa.BinArithTextAdequacy
