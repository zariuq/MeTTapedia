module

public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice01
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice02
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice03
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice04
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice05
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice06
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice07
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice08
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice09
public import Mettapedia.Languages.HOLLight.RuleModuleSourceSlice10
public import Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness

@[expose] public section

/-!
# End-to-End Source-Bound Soundness of `HOLLightKernel.module` (All 792 Rows, All 318 Heads)

Assembles all ten disjoint row-soundness slices covering **all 792 rewrite rules** and **all 318
judgment heads** of the literal `#module_file`-loaded
`Mettapedia/metta/gslt/module/HOLLightKernel.module` (zero hand-copied rules, zero `True`
catch-alls — `HLHeadSound` ends in `| _, _, _ => False`), and connects `ModuleReading`'s
`Derives`, T1 set-store closure (`SetStoreClosure.closure`), and disciplined terminal executions
(`ModuleReading.Runs`) directly to:

1. `RuleModuleKernelSoundness.CheckRel`,
2. `RuleModuleKernelSoundness.holModule_check_derives_rule` (general host policy → OpenTheory),
3. `RuleModuleKernelSoundness.holModule_sealed_sound_and_consistent`,
   `holModule_sealed_never_emits_false`, and `holModule_sealed_never_emits_defined_false`,
4. `RuleModuleStandardSoundness.holModule_standard_sound_and_consistent`,
   `holModule_standard_never_emits_false`, and `holModule_standard_never_emits_defined_false`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.Languages.HOLLight.RuleModuleSourceSoundness

open Mettapedia.Logic
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleAlphaOrder
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness
open Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness
open Mettapedia.Languages.HOLLight.RuleModuleSourceDefs
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice01
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice02
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice03
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice04
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice05
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice06
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice07
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice08
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice09
open Mettapedia.Languages.HOLLight.RuleModuleSourceSlice10
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax
  (consequence Discipline DisciplinedStep TerminalWith Determinate)

/-! ## Section 1: Complete 792-Row Coverage and Full-Module Row Soundness -/

/-- Concatenation of all 10 slice index lists covering every row `0..791`. -/
def all792Idxs : List (Fin hlRows.length) :=
  slice01Idxs ++ slice02Idxs ++ slice03Idxs ++ slice04Idxs ++ slice05Idxs ++
  slice06Idxs ++ slice07Idxs ++ slice08Idxs ++ slice09Idxs ++ slice10Idxs

/-- Pure-`Nat` kernel certificate that every row index `i : Fin 792` belongs to one of the 10 slices. -/
theorem hl_all_792_covered : ∀ i : Fin hlRows.length, i ∈ all792Idxs :=
  coversAllFin_of_bool (by decide +kernel)

/-- Every single rewrite rule of the literal `#module_file`-loaded `HOLLightKernel.module`
(all 792/792 rows, all 318/318 heads, non-permissive `False` catch-all) satisfies `RowSound`. -/
theorem hl_all_rows_sound :
    ∀ i : Fin hlRows.length, RowSound hlEvalCon HLHeadSound ∅ (hlRule i) := by
  intro i
  have hmem := hl_all_792_covered i
  simp only [all792Idxs, List.mem_append] at hmem
  rcases hmem with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
  · exact slice01_rows_sound i h1
  · exact slice02_rows_sound i h2
  · exact slice03_rows_sound i h3
  · exact slice04_rows_sound i h4
  · exact slice05_rows_sound i h5
  · exact slice06_rows_sound i h6
  · exact slice07_rows_sound i h7
  · exact slice08_rows_sound i h8
  · exact slice09_rows_sound i h9
  · exact slice10_rows_sound i h10

/-! ## Section 2: Ground Encoders for `hl:check` Inputs (`Policy`, `Decoded`) -/

abbrev HLTerm := FTerm (Fin hlRows.length)

def encNib : Nib → HLTerm
  | .x0 => mkApp "hl:x0" [] | .x1 => mkApp "hl:x1" [] | .x2 => mkApp "hl:x2" [] | .x3 => mkApp "hl:x3" []
  | .x4 => mkApp "hl:x4" [] | .x5 => mkApp "hl:x5" [] | .x6 => mkApp "hl:x6" [] | .x7 => mkApp "hl:x7" []
  | .x8 => mkApp "hl:x8" [] | .x9 => mkApp "hl:x9" [] | .xa => mkApp "hl:xa" [] | .xb => mkApp "hl:xb" []
  | .xc => mkApp "hl:xc" [] | .xd => mkApp "hl:xd" [] | .xe => mkApp "hl:xe" [] | .xf => mkApp "hl:xf" []

def encByte : Byte → HLTerm
  | .byte hi lo => mkApp "hl:byte" [encNib hi, encNib lo]

def encStr : Str → HLTerm
  | .nnil => mkApp "hl:nnil" []
  | .ncons x xs => mkApp "hl:ncons" [encByte x, encStr xs]

def encBNat : BNat → HLTerm
  | .nz => mkApp "hl:nz" []
  | .nb0 n => mkApp "hl:nb0" [encBNat n]
  | .nb1 n => mkApp "hl:nb1" [encBNat n]

def encIds : Ids → HLTerm
  | .nil => mkApp "hl:ids-nil" []
  | .cons x xs => mkApp "hl:ids-cons" [encBNat x, encIds xs]

def encIdPairs : IdPairs → HLTerm
  | .nil => mkApp "hl:idp-nil" []
  | .cons a b xs => mkApp "hl:idp-cons" [encBNat a, encBNat b, encIdPairs xs]

def encPolicy : Policy → HLTerm
  | .openPol => mkApp "hl:open" []
  | .standard => mkApp "hl:standard" []
  | .sealed => mkApp "hl:sealed" []

def encMode : Mode → HLTerm
  | .strict => mkApp "hl:strict" []
  | .probe => mkApp "hl:probe" []

def encHeader : Header → HLTerm
  | .ok pol mode => mkApp "hl:header" [encPolicy pol, encMode mode]
  | .malformed => mkApp "hl:header-malformed" []

def encReason : Reason → HLTerm
  | .mkTypeUndeclared => mkApp "hl:r-mk-type-undeclared" []
  | .mkTypeArity => mkApp "hl:r-mk-type-arity" []
  | .mkConstUndeclared => mkApp "hl:r-mk-const-undeclared" []
  | .constNotInstance => mkApp "hl:r-const-not-instance" []
  | .mkAbsNotVar => mkApp "hl:r-mk-abs-not-var" []
  | .mkCombTypes => mkApp "hl:r-mk-comb-types" []
  | .vsubstBad => mkApp "hl:r-vsubst-bad" []
  | .trans => mkApp "hl:r-trans" []
  | .mkCombNotEqs => mkApp "hl:r-mk-comb-not-eqs" []
  | .mkCombRuleTypes => mkApp "hl:r-mk-comb-rule-types" []
  | .abs => mkApp "hl:r-abs" []
  | .beta => mkApp "hl:r-beta" []
  | .assume => mkApp "hl:r-assume" []
  | .eqMp => mkApp "hl:r-eq-mp" []
  | .typeExists => mkApp "hl:r-type-exists" []
  | .constExists => mkApp "hl:r-const-exists" []
  | .axiomNotBool => mkApp "hl:r-axiom-not-bool" []
  | .defShape => mkApp "hl:r-def-shape" []
  | .defAlreadyConst => mkApp "hl:r-def-already-const" []
  | .defNotClosed => mkApp "hl:r-def-not-closed" []
  | .defTyvars => mkApp "hl:r-def-tyvars" []
  | .tydefConsts => mkApp "hl:r-tydef-consts" []
  | .tydefHyps => mkApp "hl:r-tydef-hyps" []
  | .tydefNotComb => mkApp "hl:r-tydef-not-comb" []
  | .tydefNotClosed => mkApp "hl:r-tydef-not-closed" []
  | .tydefTypeExists => mkApp "hl:r-tydef-type-exists" []
  | .axiomPolicy => mkApp "hl:r-axiom-policy" []
  | .futureRef => mkApp "hl:r-future-ref" []
  | .droppedRef => mkApp "hl:r-dropped-ref" []
  | .expect => mkApp "hl:r-expect" []
  | .badValue => mkApp "hl:r-bad-value" []
  | .badMagic => mkApp "hl:bad-magic" []
  | .badVersion => mkApp "hl:bad-version" []
  | .badHeader => mkApp "hl:bad-header" []
  | .truncated => mkApp "hl:truncated" []
  | .badInteger => mkApp "hl:bad-integer" []
  | .badOpcode => mkApp "hl:bad-opcode" []
  | .trailingBytes => mkApp "hl:trailing-bytes" []
  | .checksumMismatch => mkApp "hl:checksum-mismatch" []
  | .countMismatch => mkApp "hl:count-mismatch" []
  | .limitExceeded => mkApp "hl:limit-exceeded" []
  | .missingEnd => mkApp "hl:missing-end" []
  | .decoderOutOfMemory => mkApp "hl:decoder-out-of-memory" []
  | .decoderOther => mkApp "hl:decoder-other" []

def encTerminal : Terminal → HLTerm
  | .ok => mkApp "hl:end-ok" []
  | .malformed r => mkApp "hl:end-malformed" [encReason r]

def encRecord : Record → HLTerm
  | .name s => mkApp "holr:NAME" [encStr s]
  | .tyvar n => mkApp "holr:TYVAR" [encBNat n]
  | .tyapp n args => mkApp "holr:TYAPP" [encBNat n, encIds args]
  | .var n y => mkApp "holr:VAR" [encBNat n, encBNat y]
  | .const n y => mkApp "holr:CONST" [encBNat n, encBNat y]
  | .comb a b => mkApp "holr:COMB" [encBNat a, encBNat b]
  | .abs a b => mkApp "holr:ABS" [encBNat a, encBNat b]
  | .refl t => mkApp "holr:REFL" [encBNat t]
  | .trans a b => mkApp "holr:TRANS" [encBNat a, encBNat b]
  | .mkComb a b => mkApp "holr:MK_COMB" [encBNat a, encBNat b]
  | .absRule t h => mkApp "holr:ABS_RULE" [encBNat t, encBNat h]
  | .beta t => mkApp "holr:BETA" [encBNat t]
  | .assume t => mkApp "holr:ASSUME" [encBNat t]
  | .eqMp a b => mkApp "holr:EQ_MP" [encBNat a, encBNat b]
  | .deductAntisym a b => mkApp "holr:DEDUCT_ANTISYM_RULE" [encBNat a, encBNat b]
  | .instType ps h => mkApp "holr:INST_TYPE" [encIdPairs ps, encBNat h]
  | .inst ps h => mkApp "holr:INST" [encIdPairs ps, encBNat h]
  | .newType n k => mkApp "holr:NEW_TYPE" [encBNat n, encBNat k]
  | .newConstant n y => mkApp "holr:NEW_CONSTANT" [encBNat n, encBNat y]
  | .newAxiom t => mkApp "holr:NEW_AXIOM" [encBNat t]
  | .newDefinition t => mkApp "holr:NEW_DEFINITION" [encBNat t]
  | .newTypedef nt na nr h => mkApp "holr:NEW_TYPEDEF" [encBNat nt, encBNat na, encBNat nr, encBNat h]
  | .policy u => mkApp "holr:POLICY" [encBNat u]
  | .expect h ts t => mkApp "holr:EXPECT" [encBNat h, encIds ts, encBNat t]
  | .expectAlpha h ts t => mkApp "holr:EXPECT_ALPHA" [encBNat h, encIds ts, encBNat t]
  | .expectAxioms h hs => mkApp "holr:EXPECT_AXIOMS" [encBNat h, encIds hs]
  | .expectRefused => mkApp "holr:EXPECT_REFUSED" []
  | .label h n => mkApp "holr:LABEL" [encBNat h, encBNat n]
  | .emit h => mkApp "holr:EMIT" [encBNat h]
  | .dropType i => mkApp "holr:DROP_TYPE" [encBNat i]
  | .dropTerm i => mkApp "holr:DROP_TERM" [encBNat i]
  | .dropThm i => mkApp "holr:DROP_THM" [encBNat i]

def encRecords : Records → HLTerm
  | .nil => mkApp "hl:rnil" []
  | .cons r rs => mkApp "hl:rcons" [encRecord r, encRecords rs]

def encDecoded (d : Decoded) : HLTerm :=
  mkApp "hl:decoded" [encRecords d.records, encHeader d.header, encTerminal d.terminal]

/-- Ground call term `"hl:check"(host, decoded)` fed into `HOLLightKernel.module`. -/
def hlCheckCall (host : Policy) (d : Decoded) : HLTerm :=
  mkApp "hl:check" [encPolicy host, encDecoded d]

theorem evalTerm_encNib (n : Nib) : evalTerm hlEvalCon (encNib n) = some (.nib n) := by
  cases n <;> rfl

theorem evalTerm_encByte (b : Byte) : evalTerm hlEvalCon (encByte b) = some (.byte b) := by
  cases b with | byte hi lo =>
    simp only [encByte, evalTerm_mkApp, List.map_cons, List.map_nil, evalTerm_encNib,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem evalTerm_encStr (s : Str) : evalTerm hlEvalCon (encStr s) = some (.str s) := by
  induction s with
  | nnil => rfl
  | ncons x xs ih =>
    simp only [encStr, evalTerm_mkApp, List.map_cons, List.map_nil, evalTerm_encByte, ih,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem evalTerm_encBNat (n : BNat) : evalTerm hlEvalCon (encBNat n) = some (.bnat n) := by
  induction n with
  | nz => rfl
  | nb0 n ih =>
    simp only [encBNat, evalTerm_mkApp, List.map_cons, List.map_nil, ih,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl
  | nb1 n ih =>
    simp only [encBNat, evalTerm_mkApp, List.map_cons, List.map_nil, ih,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem evalTerm_encIds (xs : Ids) : evalTerm hlEvalCon (encIds xs) = some (.ids xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encIds, evalTerm_mkApp, List.map_cons, List.map_nil, evalTerm_encBNat, ih,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem evalTerm_encIdPairs (ps : IdPairs) : evalTerm hlEvalCon (encIdPairs ps) = some (.idPairs ps) := by
  induction ps with
  | nil => rfl
  | cons a b xs ih =>
    simp only [encIdPairs, evalTerm_mkApp, List.map_cons, List.map_nil, evalTerm_encBNat, ih,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem evalTerm_encPolicy (p : Policy) : evalTerm hlEvalCon (encPolicy p) = some (.policy p) := by
  cases p <;> rfl

theorem evalTerm_encMode (m : Mode) : evalTerm hlEvalCon (encMode m) = some (.mode m) := by
  cases m <;> rfl

theorem evalTerm_encHeader (h : Header) : evalTerm hlEvalCon (encHeader h) = some (.header h) := by
  cases h with
  | ok pol mode =>
    simp only [encHeader, evalTerm_mkApp, List.map_cons, List.map_nil, evalTerm_encPolicy, evalTerm_encMode,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl
  | malformed => rfl

theorem evalTerm_encReason (r : Reason) : evalTerm hlEvalCon (encReason r) = some (.reason r) := by
  cases r <;> rfl

theorem evalTerm_encTerminal (t : Terminal) : evalTerm hlEvalCon (encTerminal t) = some (.terminal t) := by
  cases t with
  | ok => rfl
  | malformed r =>
    simp only [encTerminal, evalTerm_mkApp, List.map_cons, List.map_nil, evalTerm_encReason,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem evalTerm_encRecord (r : Record) : evalTerm hlEvalCon (encRecord r) = some (.record r) := by
  cases r <;>
    (simp only [encRecord, evalTerm_mkApp, List.map_cons, List.map_nil,
       evalTerm_encStr, evalTerm_encBNat, evalTerm_encIds, evalTerm_encIdPairs,
       sequenceOption_cons_some, sequenceOption_nil]; rfl)

theorem evalTerm_encRecords (rs : Records) : evalTerm hlEvalCon (encRecords rs) = some (.records rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [encRecords, evalTerm_mkApp, List.map_cons, List.map_nil, evalTerm_encRecord, ih,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem evalTerm_encDecoded (d : Decoded) : evalTerm hlEvalCon (encDecoded d) = some (.decoded d) := by
  cases d with | mk rs h t =>
    simp only [encDecoded, evalTerm_mkApp, List.map_cons, List.map_nil,
      evalTerm_encRecords, evalTerm_encHeader, evalTerm_encTerminal,
      sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem encNib_isGround (n : Nib) : (encNib n).isGround := by
  cases n <;> simp [encNib, isGround_mkApp]

theorem encByte_isGround (b : Byte) : (encByte b).isGround := by
  cases b with | byte hi lo =>
    simp only [encByte, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encNib_isGround hi; exact encNib_isGround lo

theorem encStr_isGround (s : Str) : (encStr s).isGround := by
  induction s with
  | nnil => simp [encStr, isGround_mkApp]
  | ncons x xs ih =>
    simp only [encStr, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encByte_isGround x; exact ih

theorem encBNat_isGround (n : BNat) : (encBNat n).isGround := by
  induction n with
  | nz => simp [encBNat, isGround_mkApp]
  | nb0 n ih => simp [encBNat, isGround_mkApp, ih]
  | nb1 n ih => simp [encBNat, isGround_mkApp, ih]

theorem encIds_isGround (xs : Ids) : (encIds xs).isGround := by
  induction xs with
  | nil => simp [encIds, isGround_mkApp]
  | cons x xs ih =>
    simp only [encIds, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encBNat_isGround x; exact ih

theorem encIdPairs_isGround (ps : IdPairs) : (encIdPairs ps).isGround := by
  induction ps with
  | nil => simp [encIdPairs, isGround_mkApp]
  | cons a b xs ih =>
    simp only [encIdPairs, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    · exact encBNat_isGround a
    · exact encBNat_isGround b
    · exact ih

theorem encPolicy_isGround (p : Policy) : (encPolicy p).isGround := by
  cases p <;> simp [encPolicy, isGround_mkApp]

theorem encMode_isGround (m : Mode) : (encMode m).isGround := by
  cases m <;> simp [encMode, isGround_mkApp]

theorem encHeader_isGround (h : Header) : (encHeader h).isGround := by
  cases h with
  | ok pol mode =>
    simp only [encHeader, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encPolicy_isGround pol; exact encMode_isGround mode
  | malformed => simp [encHeader, isGround_mkApp]

theorem encReason_isGround (r : Reason) : (encReason r).isGround := by
  cases r <;> simp [encReason, isGround_mkApp]

theorem encTerminal_isGround (t : Terminal) : (encTerminal t).isGround := by
  cases t with
  | ok => simp [encTerminal, isGround_mkApp]
  | malformed r => simp [encTerminal, isGround_mkApp, encReason_isGround]

theorem encRecord_isGround (r : Record) : (encRecord r).isGround := by
  cases r <;>
    simp [encRecord, isGround_mkApp, encStr_isGround, encBNat_isGround, encIds_isGround, encIdPairs_isGround]

theorem encRecords_isGround (rs : Records) : (encRecords rs).isGround := by
  induction rs with
  | nil => simp [encRecords, isGround_mkApp]
  | cons r rs ih =>
    simp only [encRecords, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encRecord_isGround r; exact ih

theorem encDecoded_isGround (d : Decoded) : (encDecoded d).isGround := by
  simp only [encDecoded, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  · exact encRecords_isGround d.records
  · exact encHeader_isGround d.header
  · exact encTerminal_isGround d.terminal

theorem hlCheckCall_isGround (host : Policy) (d : Decoded) : (hlCheckCall host d).isGround := by
  simp only [hlCheckCall, isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact encPolicy_isGround host
  · exact encDecoded_isGround d

/-! ## Section 3: Source-Bound `hl:check` → `CheckRel` Bridge (`Derives`, T1 Closure, Disciplined Runs) -/

private theorem checkRel_of_callSound {host : Policy} {d : Decoded} {w : HLTerm}
    (hcall : CallSound hlEvalCon HLHeadSound (hlCheckCall host d) w) :
    ∃ v : Verdict, evalTerm hlEvalCon w = some (.verdict v) ∧ CheckRel host d v := by
  have hspec := (callSound_mkApp_iff (evalCon := hlEvalCon) (HeadSound := HLHeadSound)
    "hl:check" [encPolicy host, encDecoded d] w).mp hcall
  have hseq : sequenceOption ([encPolicy host, encDecoded d].map (evalTerm hlEvalCon)) =
      some [.policy host, .decoded d] := by
    simp [evalTerm_encPolicy, evalTerm_encDecoded]
  exact hspec [.policy host, .decoded d] hseq host d rfl

/-- **Source-Bound `Derives` Bridge**: Every derivation of `"hl:check"(host, decoded) ~> w` in the
literal 792-row `HOLLightKernel.module` decodes to a verdict `v` satisfying `CheckRel host decoded v`. -/
theorem hlModule_source_check_derives_sound (host : Policy) (d : Decoded) {w : HLTerm}
    (hder : Derives hlRule ∅ (hlCheckCall host d) w) :
    ∃ v : Verdict, evalTerm hlEvalCon w = some (.verdict v) ∧ CheckRel host d v :=
  checkRel_of_callSound (derives_sound_of_rows hl_all_rows_sound hder)

/-- **Source-Bound T1 Set-Store Closure Bridge**: Every `valueRow ("hl:check"(host, decoded)) w`
in the `ModuleReading` T1 set-store closure of the literal 792-row `HOLLightKernel.module` decodes
to a verdict `v` satisfying `CheckRel host decoded v`. -/
theorem hlModule_source_check_closure_sound (host : Policy) (d : Decoded)
    {C₀ w : HLTerm} (hGround : C₀.isGround)
    (hIn : valueRow (hlCheckCall host d) w ∈
      SetStoreClosure.closure (consequence (P := reading hlRule)) (seed C₀ (∅ : Finset (FAtom (Fin hlRows.length))))) :
    ∃ v : Verdict, evalTerm hlEvalCon w = some (.verdict v) ∧ CheckRel host d v :=
  checkRel_of_callSound
    (closure_sound_of_rows hl_allRangeRestricted
      (by simpa only [Finset.coe_empty] using hl_all_rows_sound)
      hGround (by intro a ha; exact (Finset.notMem_empty a ha).elim) hIn)

/-- **Source-Bound Disciplined-Run Bridge**: Every `valueRow ("hl:check"(host, decoded)) w` in
any disciplined terminal execution of the literal 792-row `HOLLightKernel.module` decodes to a
verdict `v` satisfying `CheckRel host decoded v`. -/
theorem hlModule_source_check_terminal_run_sound
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (host : Policy) (d : Decoded) {C₀ w : HLTerm} (hGround : C₀.isGround)
    {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule))
      (seed C₀ (∅ : Finset (FAtom (Fin hlRows.length)))) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    (hIn : valueRow (hlCheckCall host d) w ∈ after) :
    ∃ v : Verdict, evalTerm hlEvalCon w = some (.verdict v) ∧ CheckRel host d v :=
  checkRel_of_callSound
    (terminal_run_sound_of_rows discipline timing hl_allRangeRestricted
      (by simpa only [Finset.coe_empty] using hl_all_rows_sound)
      hGround (by intro a ha; exact (Finset.notMem_empty a ha).elim)
      run terminal uniquePolicy hIn)

/-- Acceptance extraction: if `hl:check` derives `w` decoding to `.accepted nr emitted`, then
`CheckRel host d (.accepted nr emitted)` holds. -/
theorem hlModule_source_check_accepted_of_derives (host : Policy) (d : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall host d) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    CheckRel host d (.accepted nr emitted) := by
  obtain ⟨v, hv, hchk⟩ := hlModule_source_check_derives_sound host d hder
  have heq : v = .accepted nr emitted := by
    have h1 := Option.some.inj (hv.symm.trans heval)
    cases h1; rfl
  rwa [heq] at hchk

theorem hlModule_source_check_accepted_of_terminal_run
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (host : Policy) (d : Decoded) {C₀ w : HLTerm} {nr : BNat} {emitted : Thms}
    (hGround : C₀.isGround) {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule))
      (seed C₀ (∅ : Finset (FAtom (Fin hlRows.length)))) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    (hIn : valueRow (hlCheckCall host d) w ∈ after)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    CheckRel host d (.accepted nr emitted) := by
  obtain ⟨v, hv, hchk⟩ :=
    hlModule_source_check_terminal_run_sound discipline timing host d hGround run terminal uniquePolicy hIn
  have heq : v = .accepted nr emitted := by
    have h1 := Option.some.inj (hv.symm.trans heval)
    cases h1; rfl
  rwa [heq] at hchk

/-! ## Section 4: End-to-End Soundness, Consistency, and Non-Emission of Falsity from `#module_file` -/

/-- **End-to-End General Replay Soundness from `#module_file`**: Whenever the literal 792-row
`HOLLightKernel.module` accepts `(host, decoded)` under `Derives`, every emitted theorem derives in
`HOLLight.Rule P` and `OpenTheory.PolicyPrimitiveRule P` for an explicit policy `P` admitted by `host`. -/
theorem hlModule_source_check_derives_rule (ρ : SymEnv) (host : Policy) (decoded : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall host decoded) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∃ (P : AxiomPolicy) (finalThy : Thy),
      (∀ s, P s → AdmittedSource ρ host s) ∧
      ∀ th ∈ thmsToList emitted,
        WThm ρ finalThy th ∧
        ∃ T : OpenTheory.Theorem,
          toOTSequent? ρ th = some T.sequent ∧
          Mettapedia.Logic.Derives (HOLLight.Rule P) T ∧
          Mettapedia.Logic.Derives (PolicyPrimitiveRule P) T :=
  holModule_check_derives_rule ρ host decoded
    (hlModule_source_check_accepted_of_derives host decoded hder heval)

/-- **End-to-End Sealed Soundness & Consistency from `#module_file` (`Derives`)**. -/
theorem hlModule_source_sealed_sound_and_consistent (decoded : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall .sealed decoded) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hist : ExtendedHistory ContextControls.coreContext final records schemas),
      SymEnvNameAligned ρ ∧
      (∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (UniversalDefinitionHistory.schemaBackground schemas) seq) ∧
      (∀ (other : TypeFamilySemantics.OperatorFamilies.{0}) (assignment : TypeFamilySemantics.Assignment.{0}),
        let M := ExtendedHistory.model corePrimitives hist other assignment
        M.FullDomains ∧
        (∀ formula ∈ UniversalDefinitionHistory.schemaBackground schemas, M.models formula) ∧
        (∀ th ∈ thmsToList emitted, th.asl = .tmnil →
          ∀ seq formula, toOTSequent? ρ th = some seq →
            TranslatesCompositionally [] seq.concl.term .prop formula →
            M.models formula)) ∧
      ¬ HOL.ClosedTheorySet.Provable (UniversalDefinitionHistory.schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) :=
  holModule_sealed_sound_and_consistent decoded
    (hlModule_source_check_accepted_of_derives .sealed decoded hder heval)

/-- **End-to-End Sealed Non-Emission of Falsity from `#module_file` (`Derives`)**. -/
theorem hlModule_source_sealed_never_emits_false (decoded : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall .sealed decoded) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∀ th ∈ thmsToList emitted, th.asl = .tmnil →
      th.concl ≠ holFalse ∧
      namedOrder [] th.concl holFalse ≠ some .eq ∧
      th.concl ≠ holFalseRedex ∧
      namedOrder [] th.concl holFalseRedex ≠ some .eq :=
  holModule_sealed_never_emits_false decoded
    (hlModule_source_check_accepted_of_derives .sealed decoded hder heval)

/-- **End-to-End Sealed Non-Emission of Defined Falsity from `#module_file` (`Derives`)**. -/
theorem hlModule_source_sealed_never_emits_defined_false (decoded : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall .sealed decoded) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted)))
    {f : HTerm} {thEq thF : HThm}
    (hmemEq : thEq ∈ thmsToList emitted) (haslEq : thEq.asl = .tmnil)
    (hconclEq : thEq.concl = mkEqDirect' boolTy f holFalse ∨
                thEq.concl = mkEqDirect' boolTy f holFalseRedex)
    (hmemF : thF ∈ thmsToList emitted) (haslF : thF.asl = .tmnil)
    (hconclF : namedOrder [] thF.concl f = some .eq) : False :=
  holModule_sealed_never_emits_defined_false decoded
    (hlModule_source_check_accepted_of_derives .sealed decoded hder heval)
    hmemEq haslEq hconclEq hmemF haslF hconclF

/-- **End-to-End Sealed Soundness & Consistency from `#module_file` (Disciplined Terminal Run)**. -/
theorem hlModule_source_sealed_terminal_run_sound_and_consistent
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (decoded : Decoded) {C₀ w : HLTerm} {nr : BNat} {emitted : Thms}
    (hGround : C₀.isGround) {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule))
      (seed C₀ (∅ : Finset (FAtom (Fin hlRows.length)))) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    (hIn : valueRow (hlCheckCall .sealed decoded) w ∈ after)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hist : ExtendedHistory ContextControls.coreContext final records schemas),
      SymEnvNameAligned ρ ∧
      (∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (UniversalDefinitionHistory.schemaBackground schemas) seq) ∧
      (∀ (other : TypeFamilySemantics.OperatorFamilies.{0}) (assignment : TypeFamilySemantics.Assignment.{0}),
        let M := ExtendedHistory.model corePrimitives hist other assignment
        M.FullDomains ∧
        (∀ formula ∈ UniversalDefinitionHistory.schemaBackground schemas, M.models formula) ∧
        (∀ th ∈ thmsToList emitted, th.asl = .tmnil →
          ∀ seq formula, toOTSequent? ρ th = some seq →
            TranslatesCompositionally [] seq.concl.term .prop formula →
            M.models formula)) ∧
      ¬ HOL.ClosedTheorySet.Provable (UniversalDefinitionHistory.schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) :=
  holModule_sealed_sound_and_consistent decoded
    (hlModule_source_check_accepted_of_terminal_run discipline timing .sealed decoded
      hGround run terminal uniquePolicy hIn heval)

/-- **End-to-End Sealed Non-Emission of Falsity from `#module_file` (Disciplined Terminal Run)**. -/
theorem hlModule_source_sealed_terminal_run_never_emits_false
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (decoded : Decoded) {C₀ w : HLTerm} {nr : BNat} {emitted : Thms}
    (hGround : C₀.isGround) {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule))
      (seed C₀ (∅ : Finset (FAtom (Fin hlRows.length)))) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    (hIn : valueRow (hlCheckCall .sealed decoded) w ∈ after)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∀ th ∈ thmsToList emitted, th.asl = .tmnil →
      th.concl ≠ holFalse ∧
      namedOrder [] th.concl holFalse ≠ some .eq ∧
      th.concl ≠ holFalseRedex ∧
      namedOrder [] th.concl holFalseRedex ≠ some .eq :=
  holModule_sealed_never_emits_false decoded
    (hlModule_source_check_accepted_of_terminal_run discipline timing .sealed decoded
      hGround run terminal uniquePolicy hIn heval)

/-- **End-to-End Standard-Policy Soundness & Consistency from `#module_file` (`Derives`)**. -/
theorem hlModule_source_standard_sound_and_consistent (decoded : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall .standard decoded) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hasInd : Bool)
      (hist : StandardHistory ContextControls.coreContext final records schemas hasInd),
      StdSymEnvAligned ρ ∧
      (∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (UniversalDefinitionHistory.schemaBackground schemas) seq) ∧
      (∀ (assignment : TypeFamilySemantics.Assignment.{0}),
        let M := StandardHistory.model corePrimitives hist assignment
        M.FullDomains ∧
        M.HasExtensionalChoiceInfinity indBase ∧
        (∀ formula ∈ UniversalDefinitionHistory.schemaBackground schemas, M.models formula) ∧
        (∀ th ∈ thmsToList emitted, th.asl = .tmnil →
          ∀ seq formula, toOTSequent? ρ th = some seq →
            TranslatesCompositionally [] seq.concl.term .prop formula →
            M.models formula)) ∧
      ¬ HOL.ClosedTheorySet.Provable (UniversalDefinitionHistory.schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) :=
  holModule_standard_sound_and_consistent decoded
    (hlModule_source_check_accepted_of_derives .standard decoded hder heval)

/-- **End-to-End Standard-Policy Non-Emission of Falsity from `#module_file` (`Derives`)**. -/
theorem hlModule_source_standard_never_emits_false (decoded : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall .standard decoded) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∀ th ∈ thmsToList emitted, th.asl = .tmnil →
      th.concl ≠ holFalse ∧
      namedOrder [] th.concl holFalse ≠ some .eq ∧
      th.concl ≠ holFalseRedex ∧
      namedOrder [] th.concl holFalseRedex ≠ some .eq :=
  holModule_standard_never_emits_false decoded
    (hlModule_source_check_accepted_of_derives .standard decoded hder heval)

/-- **End-to-End Standard-Policy Non-Emission of Defined Falsity from `#module_file` (`Derives`)**. -/
theorem hlModule_source_standard_never_emits_defined_false (decoded : Decoded)
    {w : HLTerm} {nr : BNat} {emitted : Thms}
    (hder : Derives hlRule ∅ (hlCheckCall .standard decoded) w)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted)))
    {f : HTerm} {thEq thF : HThm}
    (hmemEq : thEq ∈ thmsToList emitted) (haslEq : thEq.asl = .tmnil)
    (hconclEq : thEq.concl = mkEqDirect' boolTy f holFalse ∨
                thEq.concl = mkEqDirect' boolTy f holFalseRedex)
    (hmemF : thF ∈ thmsToList emitted) (haslF : thF.asl = .tmnil)
    (hconclF : namedOrder [] thF.concl f = some .eq) : False :=
  holModule_standard_never_emits_defined_false decoded
    (hlModule_source_check_accepted_of_derives .standard decoded hder heval)
    hmemEq haslEq hconclEq hmemF haslF hconclF

/-- **End-to-End Standard-Policy Soundness & Consistency from `#module_file` (Disciplined Terminal Run)**. -/
theorem hlModule_source_standard_terminal_run_sound_and_consistent
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (decoded : Decoded) {C₀ w : HLTerm} {nr : BNat} {emitted : Thms}
    (hGround : C₀.isGround) {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule))
      (seed C₀ (∅ : Finset (FAtom (Fin hlRows.length)))) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    (hIn : valueRow (hlCheckCall .standard decoded) w ∈ after)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hasInd : Bool)
      (hist : StandardHistory ContextControls.coreContext final records schemas hasInd),
      StdSymEnvAligned ρ ∧
      (∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (UniversalDefinitionHistory.schemaBackground schemas) seq) ∧
      (∀ (assignment : TypeFamilySemantics.Assignment.{0}),
        let M := StandardHistory.model corePrimitives hist assignment
        M.FullDomains ∧
        M.HasExtensionalChoiceInfinity indBase ∧
        (∀ formula ∈ UniversalDefinitionHistory.schemaBackground schemas, M.models formula) ∧
        (∀ th ∈ thmsToList emitted, th.asl = .tmnil →
          ∀ seq formula, toOTSequent? ρ th = some seq →
            TranslatesCompositionally [] seq.concl.term .prop formula →
            M.models formula)) ∧
      ¬ HOL.ClosedTheorySet.Provable (UniversalDefinitionHistory.schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) :=
  holModule_standard_sound_and_consistent decoded
    (hlModule_source_check_accepted_of_terminal_run discipline timing .standard decoded
      hGround run terminal uniquePolicy hIn heval)

/-- **End-to-End Standard-Policy Non-Emission of Falsity from `#module_file` (Disciplined Terminal Run)**. -/
theorem hlModule_source_standard_terminal_run_never_emits_false
    (discipline : Discipline) (timing : SetStore.AskTiming)
    (decoded : Decoded) {C₀ w : HLTerm} {nr : BNat} {emitted : Thms}
    (hGround : C₀.isGround) {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule))
      (seed C₀ (∅ : Finset (FAtom (Fin hlRows.length)))) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    (hIn : valueRow (hlCheckCall .standard decoded) w ∈ after)
    (heval : evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted))) :
    ∀ th ∈ thmsToList emitted, th.asl = .tmnil →
      th.concl ≠ holFalse ∧
      namedOrder [] th.concl holFalse ≠ some .eq ∧
      th.concl ≠ holFalseRedex ∧
      namedOrder [] th.concl holFalseRedex ≠ some .eq :=
  holModule_standard_never_emits_false decoded
    (hlModule_source_check_accepted_of_terminal_run discipline timing .standard decoded
      hGround run terminal uniquePolicy hIn heval)

/-! ## Section 5: Positive and Negative Controls Directly on `#module_file` -/

private def mkSubst (f : ℕ → HLTerm) : FSubst (Fin hlRows.length) := f

private theorem applyTerm_id (t : HLTerm) :
    (mkSubst fun n => .var n).applyTerm t = t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | app f ts ih =>
    rw [Mettapedia.Logic.LP.Subst.applyTerm_app]
    congr 1; funext i; exact ih i

private theorem applyTerm_mkApp0 (θ : FSubst (Fin hlRows.length)) (h : String) :
    θ.applyTerm (mkApp h []) = mkApp h [] := by
  simp only [applyTerm_mkApp, List.map_nil]

/-- Positive control 1: real rule #790 (`"check-header-malformed"`) in the literal 792-row
`HOLLightKernel.module` derives `"hl:malformed"("hl:bad-magic"(), "hl:nz"())` from a malformed
header, and `hlModule_source_check_derives_sound` confirms the verdict. -/
theorem positive_source_check_malformed :
    Derives hlRule ∅
      (hlCheckCall .sealed ⟨.nil, .malformed, .malformed .badMagic⟩)
      (mkApp "hl:malformed" [mkApp "hl:bad-magic" [], mkApp "hl:nz" []]) := by
  let θ : FSubst (Fin hlRows.length) := fun
    | 0 => encPolicy .sealed
    | 1 => encRecords .nil
    | 2 => encReason .badMagic
    | n => .var n
  have hrule : hlRule (hlIdx 790) =
      ModuleRule.mk
        (mkApp "hl:check" [.var 0, mkApp "hl:decoded" [.var 1, mkApp "hl:header-malformed" [], mkApp "hl:end-malformed" [.var 2]]])
        []
        (mkApp "hl:malformed" [.var 2, mkApp "hl:nz" []]) := rfl
  have hlhs : θ.applyTerm (hlRule (hlIdx 790)).lhs =
      hlCheckCall .sealed ⟨.nil, .malformed, .malformed .badMagic⟩ := by
    rw [hrule]; dsimp only
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]
    rfl
  have hrhs : θ.applyTerm (hlRule (hlIdx 790)).rhs =
      mkApp "hl:malformed" [mkApp "hl:bad-magic" [], mkApp "hl:nz" []] := by
    rw [hrule]; dsimp only
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]
    rfl
  rw [← hlhs, ← hrhs]
  exact Derives.rule (hlIdx 790) θ (by intro _ _ hm; rw [hrule] at hm; cases hm)
    (by intro _ hm; rw [hrule] at hm; cases hm)

private theorem hlRule_eq_6 :
    hlRule (hlIdx 6) = ⟨mkApp "hl:ord-is-eq" [mkApp "hl:eq" []], [], mkApp "hl:yes" []⟩ := rfl
private theorem hlRule_eq_47 :
    hlRule (hlIdx 47) = ⟨mkApp "hl:cmp-nat" [mkApp "hl:nz" [], mkApp "hl:nz" []], [], mkApp "hl:eq" []⟩ := rfl
private theorem hlRule_eq_73 :
    hlRule (hlIdx 73) = ⟨mkApp "hl:nm-bool" [], [], encStr nmBool⟩ := rfl
private theorem hlRule_eq_74 :
    hlRule (hlIdx 74) = ⟨mkApp "hl:nm-fun" [], [], encStr nmFun⟩ := rfl
private theorem hlRule_eq_75 :
    hlRule (hlIdx 75) = ⟨mkApp "hl:nm-eq" [], [], encStr nmEq⟩ := rfl
private theorem hlRule_eq_76 :
    hlRule (hlIdx 76) = ⟨mkApp "hl:nm-A" [], [], encStr nmA⟩ := rfl
private theorem hlRule_eq_102 :
    hlRule (hlIdx 102) =
      ⟨mkApp "hl:bool-ty" [], [.call (mkApp "hl:nm-bool" []) (.var 0)], mkApp "hl:Tyapp" [.var 0, mkApp "hl:tynil" []]⟩ := rfl
private theorem hlRule_eq_103 :
    hlRule (hlIdx 103) =
      ⟨mkApp "hl:aty" [], [.call (mkApp "hl:nm-A" []) (.var 0)], mkApp "hl:Tyvar" [.var 0]⟩ := rfl
private theorem hlRule_eq_104 :
    hlRule (hlIdx 104) =
      ⟨mkApp "hl:mk-fun-ty" [.var 0, .var 1], [.call (mkApp "hl:nm-fun" []) (.var 2)],
       mkApp "hl:Tyapp" [.var 2, mkApp "hl:tycons" [.var 0, mkApp "hl:tycons" [.var 1, mkApp "hl:tynil" []]]]⟩ := rfl
private theorem hlRule_eq_448 :
    hlRule (hlIdx 448) =
      ⟨mkApp "hl:initial-theory" [],
       [.call (mkApp "hl:nm-bool" []) (.var 0),
        .call (mkApp "hl:nm-fun" []) (.var 1),
        .call (mkApp "hl:nm-eq" []) (.var 2),
        .call (mkApp "hl:aty" []) (.var 3),
        .call (mkApp "hl:bool-ty" []) (.var 4),
        .call (mkApp "hl:mk-fun-ty" [.var 3, .var 4]) (.var 5),
        .call (mkApp "hl:mk-fun-ty" [.var 3, .var 5]) (.var 6)],
       mkApp "hl:Theory" [
         mkApp "hl:tc-cons" [.var 0, mkApp "hl:nz" [],
           mkApp "hl:tc-cons" [.var 1, mkApp "hl:nb0" [mkApp "hl:nb1" [mkApp "hl:nz" []]], mkApp "hl:tc-nil" []]],
         mkApp "hl:cc-cons" [.var 2, .var 6, mkApp "hl:cc-nil" []],
         mkApp "hl:thnil" [], mkApp "hl:thnil" []]⟩ := rfl
private theorem hlRule_eq_506 :
    hlRule (hlIdx 506) = ⟨mkApp "hl:policy-max" [mkApp "hl:sealed" [], .var 0], [], mkApp "hl:sealed" []⟩ := rfl
private theorem hlRule_eq_513 :
    hlRule (hlIdx 513) =
      ⟨mkApp "hl:initial-std" [],
       [.call (mkApp "hl:nm-bool" []) (.var 0),
        .call (mkApp "hl:nm-fun" []) (.var 1),
        .call (mkApp "hl:nm-eq" []) (.var 2)],
       mkApp "hl:std" [
         mkApp "hl:ss-cons" [.var 0, mkApp "hl:ss-cons" [.var 1, mkApp "hl:ss-nil" []]],
         mkApp "hl:ss-cons" [.var 2, mkApp "hl:ss-nil" []]]⟩ := rfl
private theorem hlRule_eq_583 :
    hlRule (hlIdx 583) = ⟨mkApp "hl:empty-table" [], [], mkApp "hl:table" [mkApp "hl:nz" [], mkApp "hl:tleaf" []]⟩ := rfl
private theorem hlRule_eq_584 :
    hlRule (hlIdx 584) =
      ⟨mkApp "hl:initial-replay" [.var 0, .var 1],
       [.call (mkApp "hl:initial-theory" []) (.var 2),
        .call (mkApp "hl:initial-std" []) (.var 3),
        .call (mkApp "hl:empty-table" []) (.var 4)],
       mkApp "hl:replay" [
         mkApp "hl:kern" [.var 2, .var 0, .var 3],
         mkApp "hl:tables" [.var 4, .var 4, .var 4, .var 4],
         mkApp "hl:book" [.var 1, mkApp "hl:no" [], mkApp "hl:thnil" [], mkApp "hl:lb-nil" [], mkApp "hl:nz" [], mkApp "hl:nz" []]]⟩ := rfl
private theorem hlRule_eq_780 :
    hlRule (hlIdx 780) =
      ⟨mkApp "hl:run" [.var 0, mkApp "hl:rnil" [], mkApp "hl:end-ok" []],
       [.call (mkApp "hl:finish" [.var 0]) (.var 1)], .var 1⟩ := rfl
private theorem hlRule_eq_785 :
    hlRule (hlIdx 785) =
      ⟨mkApp "hl:finish" [mkApp "hl:replay" [.var 0, .var 1, mkApp "hl:book" [.var 2, .var 3, .var 4, .var 5, .var 6, .var 7]]],
       [.call (mkApp "hl:cmp-nat" [.var 7, mkApp "hl:nz" []]) (.var 8),
        .call (mkApp "hl:ord-is-eq" [.var 8]) (.var 9),
        .call (mkApp "hl:finish-k" [.var 9, .var 6, .var 7, .var 4]) (.var 10)],
       .var 10⟩ := rfl
private theorem hlRule_eq_786 :
    hlRule (hlIdx 786) =
      ⟨mkApp "hl:finish-k" [mkApp "hl:yes" [], .var 0, .var 1, .var 2],
       [.call (mkApp "hl:thms-rev" [.var 2, mkApp "hl:thnil" []]) (.var 3)],
       mkApp "hl:accepted" [.var 0, .var 3]⟩ := rfl
private theorem hlRule_eq_788 :
    hlRule (hlIdx 788) = ⟨mkApp "hl:thms-rev" [mkApp "hl:thnil" [], .var 0], [], .var 0⟩ := rfl
private theorem hlRule_eq_791 :
    hlRule (hlIdx 791) =
      ⟨mkApp "hl:check" [.var 0, mkApp "hl:decoded" [.var 1, mkApp "hl:header" [.var 2, .var 3], .var 4]],
       [.call (mkApp "hl:policy-max" [.var 0, .var 2]) (.var 5),
        .call (mkApp "hl:initial-replay" [.var 5, .var 3]) (.var 6),
        .call (mkApp "hl:run" [.var 6, .var 1, .var 4]) (.var 7)],
       .var 7⟩ := rfl

/-- Positive control 2: real 20-step derivation in the literal 792-row `HOLLightKernel.module`
(exercising `check`, `policy-max`, `initial-replay`, `initial-theory`, `initial-std`, `empty-table`,
`run-nil-ok`, `finish`, `cmp-nat-zz`, `ord-is-eq-eq`, `finish-k-yes`, `thms-rev-nil`) showing that
`hl:check` genuinely accepts a valid empty sealed HOLR v1 stream with verdict
`"hl:accepted"("hl:nz"(), "hl:thnil"())`. -/
theorem positive_source_check_empty_sealed_accepted :
    Derives hlRule ∅
      (hlCheckCall .sealed ⟨.nil, .ok .sealed .strict, .ok⟩)
      (mkApp "hl:accepted" [mkApp "hl:nz" [], mkApp "hl:thnil" []]) := by
  let tBool : HLTerm := encStr nmBool
  let tFun : HLTerm := encStr nmFun
  let tEq : HLTerm := encStr nmEq
  let tA : HLTerm := encStr nmA
  let tBoolTy : HLTerm := mkApp "hl:Tyapp" [tBool, mkApp "hl:tynil" []]
  let tAty : HLTerm := mkApp "hl:Tyvar" [tA]
  let tAB : HLTerm := mkApp "hl:Tyapp" [tFun, mkApp "hl:tycons" [tAty, mkApp "hl:tycons" [tBoolTy, mkApp "hl:tynil" []]]]
  let tEqTy : HLTerm := mkApp "hl:Tyapp" [tFun, mkApp "hl:tycons" [tAty, mkApp "hl:tycons" [tAB, mkApp "hl:tynil" []]]]
  let tInitThy : HLTerm := mkApp "hl:Theory" [
    mkApp "hl:tc-cons" [tBool, mkApp "hl:nz" [],
      mkApp "hl:tc-cons" [tFun, mkApp "hl:nb0" [mkApp "hl:nb1" [mkApp "hl:nz" []]], mkApp "hl:tc-nil" []]],
    mkApp "hl:cc-cons" [tEq, tEqTy, mkApp "hl:cc-nil" []],
    mkApp "hl:thnil" [], mkApp "hl:thnil" []]
  let tInitStd : HLTerm := mkApp "hl:std" [
    mkApp "hl:ss-cons" [tBool, mkApp "hl:ss-cons" [tFun, mkApp "hl:ss-nil" []]],
    mkApp "hl:ss-cons" [tEq, mkApp "hl:ss-nil" []]]
  let tEmptyTab : HLTerm := mkApp "hl:table" [mkApp "hl:nz" [], mkApp "hl:tleaf" []]
  let tKern : HLTerm := mkApp "hl:kern" [tInitThy, mkApp "hl:sealed" [], tInitStd]
  let tTabs : HLTerm := mkApp "hl:tables" [tEmptyTab, tEmptyTab, tEmptyTab, tEmptyTab]
  let tBook : HLTerm := mkApp "hl:book" [mkApp "hl:strict" [], mkApp "hl:no" [],
    mkApp "hl:thnil" [], mkApp "hl:lb-nil" [], mkApp "hl:nz" [], mkApp "hl:nz" []]
  let tInitRep : HLTerm := mkApp "hl:replay" [tKern, tTabs, tBook]
  let tAcc : HLTerm := mkApp "hl:accepted" [mkApp "hl:nz" [], mkApp "hl:thnil" []]
  -- Helpers for firing a single rule `i` with substitution `θ`
  have step0Id : ∀ (i : Fin hlRows.length) (C w : HLTerm),
      hlRule i = ⟨C, [], w⟩ → Derives hlRule ∅ C w := by
    intro i C w hr
    let θid : FSubst (Fin hlRows.length) := mkSubst fun n => .var n
    have h1 : Derives hlRule ∅ (θid.applyTerm (hlRule i).lhs) (θid.applyTerm (hlRule i).rhs) :=
      Derives.rule i θid
        (by intro _ _ hm; rw [hr] at hm; cases hm) (by intro _ hm; rw [hr] at hm; cases hm)
    rw [hr] at h1; dsimp only at h1; rwa [applyTerm_id, applyTerm_id] at h1
  have step0 : ∀ (i : Fin hlRows.length) (θ : FSubst (Fin hlRows.length)) (lhs rhs C w : HLTerm),
      hlRule i = ⟨lhs, [], rhs⟩ → θ.applyTerm lhs = C → θ.applyTerm rhs = w →
      Derives hlRule ∅ C w := by
    intro i θ lhs rhs C w hr hl hrh
    have h1 : Derives hlRule ∅ (θ.applyTerm (hlRule i).lhs) (θ.applyTerm (hlRule i).rhs) :=
      Derives.rule i θ
        (by intro _ _ hm; rw [hr] at hm; cases hm) (by intro _ hm; rw [hr] at hm; cases hm)
    rw [hr] at h1; dsimp only at h1; rwa [hl, hrh] at h1
  have step1 : ∀ (i : Fin hlRows.length) (θ : FSubst (Fin hlRows.length))
      (lhs s1 t1 rhs C w C1 w1 : HLTerm),
      hlRule i = ⟨lhs, [.call s1 t1], rhs⟩ →
      θ.applyTerm lhs = C → θ.applyTerm rhs = w →
      θ.applyTerm s1 = C1 → θ.applyTerm t1 = w1 →
      Derives hlRule ∅ C1 w1 → Derives hlRule ∅ C w := by
    intro i θ lhs s1 t1 rhs C w C1 w1 hr hl hrh hs1 ht1 d1
    have h1 : Derives hlRule ∅ (θ.applyTerm (hlRule i).lhs) (θ.applyTerm (hlRule i).rhs) := by
      refine Derives.rule i θ ?_ (by intro _ hm; rw [hr] at hm; simp only [List.mem_singleton, reduceCtorEq] at hm)
      intro src tgt hm; rw [hr] at hm; dsimp only at hm
      simp only [List.mem_singleton, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; rwa [hs1, ht1]
    rw [hr] at h1; dsimp only at h1; rwa [hl, hrh] at h1
  have step3 : ∀ (i : Fin hlRows.length) (θ : FSubst (Fin hlRows.length))
      (lhs s1 t1 s2 t2 s3 t3 rhs C w C1 w1 C2 w2 C3 w3 : HLTerm),
      hlRule i = ⟨lhs, [.call s1 t1, .call s2 t2, .call s3 t3], rhs⟩ →
      θ.applyTerm lhs = C → θ.applyTerm rhs = w →
      θ.applyTerm s1 = C1 → θ.applyTerm t1 = w1 →
      θ.applyTerm s2 = C2 → θ.applyTerm t2 = w2 →
      θ.applyTerm s3 = C3 → θ.applyTerm t3 = w3 →
      Derives hlRule ∅ C1 w1 → Derives hlRule ∅ C2 w2 → Derives hlRule ∅ C3 w3 →
      Derives hlRule ∅ C w := by
    intro i θ lhs s1 t1 s2 t2 s3 t3 rhs C w C1 w1 C2 w2 C3 w3 hr hl hrh hs1 ht1 hs2 ht2 hs3 ht3 d1 d2 d3
    have h1 : Derives hlRule ∅ (θ.applyTerm (hlRule i).lhs) (θ.applyTerm (hlRule i).rhs) := by
      refine Derives.rule i θ ?_
        (by intro _ hm; rw [hr] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm)
      intro src tgt hm; rw [hr] at hm; dsimp only at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [hs1, ht1]
      · rwa [hs2, ht2]
      · rwa [hs3, ht3]
    rw [hr] at h1; dsimp only at h1; rwa [hl, hrh] at h1
  have step7 : ∀ (i : Fin hlRows.length) (θ : FSubst (Fin hlRows.length))
      (lhs s1 t1 s2 t2 s3 t3 s4 t4 s5 t5 s6 t6 s7 t7 rhs C w
       C1 w1 C2 w2 C3 w3 C4 w4 C5 w5 C6 w6 C7 w7 : HLTerm),
      hlRule i = ⟨lhs, [.call s1 t1, .call s2 t2, .call s3 t3, .call s4 t4, .call s5 t5, .call s6 t6, .call s7 t7], rhs⟩ →
      θ.applyTerm lhs = C → θ.applyTerm rhs = w →
      θ.applyTerm s1 = C1 → θ.applyTerm t1 = w1 →
      θ.applyTerm s2 = C2 → θ.applyTerm t2 = w2 →
      θ.applyTerm s3 = C3 → θ.applyTerm t3 = w3 →
      θ.applyTerm s4 = C4 → θ.applyTerm t4 = w4 →
      θ.applyTerm s5 = C5 → θ.applyTerm t5 = w5 →
      θ.applyTerm s6 = C6 → θ.applyTerm t6 = w6 →
      θ.applyTerm s7 = C7 → θ.applyTerm t7 = w7 →
      Derives hlRule ∅ C1 w1 → Derives hlRule ∅ C2 w2 → Derives hlRule ∅ C3 w3 →
      Derives hlRule ∅ C4 w4 → Derives hlRule ∅ C5 w5 → Derives hlRule ∅ C6 w6 →
      Derives hlRule ∅ C7 w7 → Derives hlRule ∅ C w := by
    intro i θ lhs s1 t1 s2 t2 s3 t3 s4 t4 s5 t5 s6 t6 s7 t7 rhs C w
      C1 w1 C2 w2 C3 w3 C4 w4 C5 w5 C6 w6 C7 w7 hr hl hrh
      hs1 ht1 hs2 ht2 hs3 ht3 hs4 ht4 hs5 ht5 hs6 ht6 hs7 ht7 d1 d2 d3 d4 d5 d6 d7
    have h1 : Derives hlRule ∅ (θ.applyTerm (hlRule i).lhs) (θ.applyTerm (hlRule i).rhs) := by
      refine Derives.rule i θ ?_
        (by intro _ hm; rw [hr] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm)
      intro src tgt hm; rw [hr] at hm; dsimp only at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [hs1, ht1]
      · rwa [hs2, ht2]
      · rwa [hs3, ht3]
      · rwa [hs4, ht4]
      · rwa [hs5, ht5]
      · rwa [hs6, ht6]
      · rwa [hs7, ht7]
    rw [hr] at h1; dsimp only at h1; rwa [hl, hrh] at h1
  -- 0-premise leaves
  have dNmBool : Derives hlRule ∅ (mkApp "hl:nm-bool" []) tBool :=
    step0Id (hlIdx 73) _ _ hlRule_eq_73
  have dNmFun : Derives hlRule ∅ (mkApp "hl:nm-fun" []) tFun :=
    step0Id (hlIdx 74) _ _ hlRule_eq_74
  have dNmEq : Derives hlRule ∅ (mkApp "hl:nm-eq" []) tEq :=
    step0Id (hlIdx 75) _ _ hlRule_eq_75
  have dNmA : Derives hlRule ∅ (mkApp "hl:nm-A" []) tA :=
    step0Id (hlIdx 76) _ _ hlRule_eq_76
  have dEmptyTab : Derives hlRule ∅ (mkApp "hl:empty-table" []) tEmptyTab :=
    step0Id (hlIdx 583) _ _ hlRule_eq_583
  have dPolMax : Derives hlRule ∅ (mkApp "hl:policy-max" [mkApp "hl:sealed" [], mkApp "hl:sealed" []]) (mkApp "hl:sealed" []) :=
    step0 (hlIdx 506) (mkSubst fun | 0 => mkApp "hl:sealed" [] | n => .var n)
      _ _ _ _ hlRule_eq_506
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _)
  have dCmpZZ : Derives hlRule ∅ (mkApp "hl:cmp-nat" [mkApp "hl:nz" [], mkApp "hl:nz" []]) (mkApp "hl:eq" []) :=
    step0Id (hlIdx 47) _ _ hlRule_eq_47
  have dOrdEq : Derives hlRule ∅ (mkApp "hl:ord-is-eq" [mkApp "hl:eq" []]) (mkApp "hl:yes" []) :=
    step0Id (hlIdx 6) _ _ hlRule_eq_6
  have dThmsRev : Derives hlRule ∅ (mkApp "hl:thms-rev" [mkApp "hl:thnil" [], mkApp "hl:thnil" []]) (mkApp "hl:thnil" []) :=
    step0 (hlIdx 788) (mkSubst fun | 0 => mkApp "hl:thnil" [] | n => .var n)
      _ _ _ _ hlRule_eq_788
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
  -- Compound steps
  have dBoolTy : Derives hlRule ∅ (mkApp "hl:bool-ty" []) tBoolTy :=
    step1 (hlIdx 102) (mkSubst fun | 0 => tBool | n => .var n)
      _ _ _ _ _ _ _ _ hlRule_eq_102 (applyTerm_mkApp0 _ _)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _) rfl dNmBool
  have dAty : Derives hlRule ∅ (mkApp "hl:aty" []) tAty :=
    step1 (hlIdx 103) (mkSubst fun | 0 => tA | n => .var n)
      _ _ _ _ _ _ _ _ hlRule_eq_103 (applyTerm_mkApp0 _ _)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _) rfl dNmA
  have dMkAB : Derives hlRule ∅ (mkApp "hl:mk-fun-ty" [tAty, tBoolTy]) tAB :=
    step1 (hlIdx 104) (mkSubst fun | 0 => tAty | 1 => tBoolTy | 2 => tFun | n => .var n)
      _ _ _ _ _ _ _ _ hlRule_eq_104
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _) rfl dNmFun
  have dMkEqTy : Derives hlRule ∅ (mkApp "hl:mk-fun-ty" [tAty, tAB]) tEqTy :=
    step1 (hlIdx 104) (mkSubst fun | 0 => tAty | 1 => tAB | 2 => tFun | n => .var n)
      _ _ _ _ _ _ _ _ hlRule_eq_104
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _) rfl dNmFun
  have dInitThy : Derives hlRule ∅ (mkApp "hl:initial-theory" []) tInitThy :=
    step7 (hlIdx 448)
      (mkSubst fun | 0 => tBool | 1 => tFun | 2 => tEq | 3 => tAty | 4 => tBoolTy | 5 => tAB | 6 => tEqTy | n => .var n)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlRule_eq_448
      (applyTerm_mkApp0 _ _)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _) rfl (applyTerm_mkApp0 _ _) rfl (applyTerm_mkApp0 _ _) rfl
      (applyTerm_mkApp0 _ _) rfl (applyTerm_mkApp0 _ _) rfl
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
      dNmBool dNmFun dNmEq dAty dBoolTy dMkAB dMkEqTy
  have dInitStd : Derives hlRule ∅ (mkApp "hl:initial-std" []) tInitStd :=
    step3 (hlIdx 513) (mkSubst fun | 0 => tBool | 1 => tFun | 2 => tEq | n => .var n)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlRule_eq_513
      (applyTerm_mkApp0 _ _)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _) rfl (applyTerm_mkApp0 _ _) rfl (applyTerm_mkApp0 _ _) rfl
      dNmBool dNmFun dNmEq
  have dInitRep : Derives hlRule ∅ (mkApp "hl:initial-replay" [mkApp "hl:sealed" [], mkApp "hl:strict" []]) tInitRep :=
    step3 (hlIdx 584)
      (mkSubst fun | 0 => mkApp "hl:sealed" [] | 1 => mkApp "hl:strict" [] | 2 => tInitThy | 3 => tInitStd | 4 => tEmptyTab | n => .var n)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlRule_eq_584
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (applyTerm_mkApp0 _ _) rfl (applyTerm_mkApp0 _ _) rfl (applyTerm_mkApp0 _ _) rfl
      dInitThy dInitStd dEmptyTab
  have dFinK : Derives hlRule ∅
      (mkApp "hl:finish-k" [mkApp "hl:yes" [], mkApp "hl:nz" [], mkApp "hl:nz" [], mkApp "hl:thnil" []]) tAcc :=
    step1 (hlIdx 786)
      (mkSubst fun | 0 => mkApp "hl:nz" [] | 1 => mkApp "hl:nz" [] | 2 => mkApp "hl:thnil" [] | 3 => mkApp "hl:thnil" [] | n => .var n)
      _ _ _ _ _ _ _ _ hlRule_eq_786
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl)
      rfl dThmsRev
  have dFin : Derives hlRule ∅ (mkApp "hl:finish" [tInitRep]) tAcc :=
    step3 (hlIdx 785)
      (mkSubst (fun
        | 0 => tKern | 1 => tTabs | 2 => mkApp "hl:strict" [] | 3 => mkApp "hl:no" []
        | 4 => mkApp "hl:thnil" [] | 5 => mkApp "hl:lb-nil" [] | 6 => mkApp "hl:nz" [] | 7 => mkApp "hl:nz" []
        | 8 => mkApp "hl:eq" [] | 9 => mkApp "hl:yes" [] | 10 => tAcc | n => .var n))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlRule_eq_785
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
      dCmpZZ dOrdEq dFinK
  have dRun : Derives hlRule ∅ (mkApp "hl:run" [tInitRep, mkApp "hl:rnil" [], mkApp "hl:end-ok" []]) tAcc :=
    step1 (hlIdx 780) (mkSubst fun | 0 => tInitRep | 1 => tAcc | n => .var n)
      _ _ _ _ _ _ _ _ hlRule_eq_780
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
      (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl dFin
  exact step3 (hlIdx 791)
    (mkSubst (fun
      | 0 => mkApp "hl:sealed" [] | 1 => mkApp "hl:rnil" [] | 2 => mkApp "hl:sealed" []
      | 3 => mkApp "hl:strict" [] | 4 => mkApp "hl:end-ok" [] | 5 => mkApp "hl:sealed" []
      | 6 => tInitRep | 7 => tAcc | n => .var n))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlRule_eq_791
    (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
    (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
    (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
    (by simp only [applyTerm_mkApp, List.map_cons, List.map_nil, Mettapedia.Logic.LP.Subst.applyTerm_var]; rfl) rfl
    dPolMax dInitRep dRun

/-- Negative control 1: the literal 792-row `HOLLightKernel.module` can NEVER accept a malformed
header stream (proved end-to-end through `hlModule_source_check_accepted_of_derives`). -/
theorem negative_source_check_malformed_not_accepted :
    ¬ ∃ (w : HLTerm) (nr : BNat) (emitted : Thms),
        Derives hlRule ∅ (hlCheckCall .sealed ⟨.nil, .malformed, .malformed .badMagic⟩) w ∧
        evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted)) := by
  rintro ⟨w, nr, emitted, hder, heval⟩
  have hchk := hlModule_source_check_accepted_of_derives .sealed
    ⟨.nil, .malformed, .malformed .badMagic⟩ hder heval
  cases hchk

/-- Negative control 2: NO stream accepted by `hl:check` under `.sealed` in the literal 792-row
`HOLLightKernel.module` can EVER emit hypothesis-free `holFalse` or `holFalseRedex` (or anything
α-equivalent). -/
theorem negative_source_sealed_cannot_emit_false (d : Decoded) :
    ¬ ∃ (w : HLTerm) (nr : BNat) (emitted : Thms),
        Derives hlRule ∅ (hlCheckCall .sealed d) w ∧
        evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted)) ∧
        ∃ th ∈ thmsToList emitted, th.asl = .tmnil ∧
          (th.concl = holFalse ∨ namedOrder [] th.concl holFalse = some .eq ∨
           th.concl = holFalseRedex ∨ namedOrder [] th.concl holFalseRedex = some .eq) := by
  rintro ⟨w, nr, emitted, hder, heval, th, hmem, hasl, hbad⟩
  have hno := hlModule_source_sealed_never_emits_false d hder heval th hmem hasl
  rcases hbad with h1 | h2 | h3 | h4
  · exact hno.1 h1
  · exact hno.2.1 h2
  · exact hno.2.2.1 h3
  · exact hno.2.2.2 h4

/-- Negative control 3: NO stream accepted by `hl:check` under `.standard` in the literal 792-row
`HOLLightKernel.module` can EVER emit hypothesis-free `holFalse` or `holFalseRedex` (or anything
α-equivalent). -/
theorem negative_source_standard_cannot_emit_false (d : Decoded) :
    ¬ ∃ (w : HLTerm) (nr : BNat) (emitted : Thms),
        Derives hlRule ∅ (hlCheckCall .standard d) w ∧
        evalTerm hlEvalCon w = some (.verdict (.accepted nr emitted)) ∧
        ∃ th ∈ thmsToList emitted, th.asl = .tmnil ∧
          (th.concl = holFalse ∨ namedOrder [] th.concl holFalse = some .eq ∨
           th.concl = holFalseRedex ∨ namedOrder [] th.concl holFalseRedex = some .eq) := by
  rintro ⟨w, nr, emitted, hder, heval, th, hmem, hasl, hbad⟩
  have hno := hlModule_source_standard_never_emits_false d hder heval th hmem hasl
  rcases hbad with h1 | h2 | h3 | h4
  · exact hno.1 h1
  · exact hno.2.1 h2
  · exact hno.2.2.1 h3
  · exact hno.2.2.2 h4

#print axioms hl_all_792_covered
#print axioms hl_all_rows_sound
#print axioms hlModule_source_check_derives_sound
#print axioms hlModule_source_check_closure_sound
#print axioms hlModule_source_check_terminal_run_sound
#print axioms hlModule_source_check_derives_rule
#print axioms hlModule_source_sealed_sound_and_consistent
#print axioms hlModule_source_sealed_never_emits_false
#print axioms hlModule_source_sealed_never_emits_defined_false
#print axioms hlModule_source_sealed_terminal_run_sound_and_consistent
#print axioms hlModule_source_sealed_terminal_run_never_emits_false
#print axioms hlModule_source_standard_sound_and_consistent
#print axioms hlModule_source_standard_never_emits_false
#print axioms hlModule_source_standard_never_emits_defined_false
#print axioms hlModule_source_standard_terminal_run_sound_and_consistent
#print axioms hlModule_source_standard_terminal_run_never_emits_false
#print axioms positive_source_check_malformed
#print axioms positive_source_check_empty_sealed_accepted
#print axioms negative_source_check_malformed_not_accepted
#print axioms negative_source_sealed_cannot_emit_false
#print axioms negative_source_standard_cannot_emit_false

end Mettapedia.Languages.HOLLight.RuleModuleSourceSoundness
