module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InstalledSignatures
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexControls
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public import Mettapedia.Languages.Lean.Spec.CheckDeclControls
public import Mettapedia.Languages.Lean.Spec.SafeFragment
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Linked canonical group replay for `Eq`, `Iff`, and `Nonempty` from empty theories

This module discharges the empty-theory reference admission steps for Lean's
three canonical inductive groups (`Eq`, `Iff`, `Nonempty`) across both kernel
editions (`Revision.v438` and `Revision.v436`), deriving safe signatures,
`Revision.Grows`, `Theory.Valid` (`.v438`), `EnvClosed` and `SafeClosed`
(`.v436`), visibility across `.v438`'s `hideProofs`, safety (`constAllowed .safe`),
and freshness from empty theories without assuming any intermediate invariants,
and connects them directly to the four policy-derived canonical admission steps
(`DeclareQuotient`, `propext`, `Quot.sound`, `Classical.choice`):

* **`.v438` linked replay (`Revision.Step` / `Revision.History` from `Theory.empty`)**:
  reuses `Controls.eqNew` and `HistoryControls.equality` directly for `Eq`
  (without restating `Eq` formation), defines the `.v438` `Request`s `iffNew`
  (`dataRecord`, matching `Block.blockInfos StdAxioms.iffDecl false`) and
  `nonemptyNew` (`propOnly`, reflecting Lean 4.38's impredicative `Prop`-only
  recursor on `Nonempty`), proves all admission steps under `specPolicyOf .sealed`
  (hence under every `Spec.AxiomPolicy`), derives `Valid`, `Grows`, `SafeEqDecl`,
  `IffInstalled`, `NonemptyInstalled`, visibility, and freshness, and chains
  `PolicyCorrespondence.mixed_session_v438` to obtain a complete 7-step
  `Revision.History` from `Theory.empty` (plus minimal per-axiom histories and
  an explicit `InstalledSignatures.PubPrefix` whose `Revision.Grows` and `Valid`
  obligations are discharged from `Theory.empty`).
* **`.v436` linked replay (`TypedDeclStep.addInductive` / `TypedEnvExt` from `Env.empty`)**:
  replays `eqDecl`, `StdAxioms.iffDecl`, and `CheckDeclControls.nonemptyDecl`
  from `(Env.empty, fun _ => False)` under `specPolicyOf .sealed` for both
  `ProjGuardPolicy` modes, derives `EnvClosed`, `SafeClosed`, `SafeEqDecl`,
  `IffInstalled`, `NonemptyInstalled`, and freshness, and chains
  `PolicyCorrespondence.mixed_session_v436` to obtain a complete 7-step
  `TypedEnvExt` from `(Env.empty, fun _ => False)` (plus minimal per-axiom
  replays).
* **Authored-program formation and layout (`IndexControls.formation` + `IndexArticle.first`)**:
  reuses `IndexControls.formation` directly for `Eq` and proves the parallel
  selected-program formation and layout theorems `iff_formation` and
  `nonempty_formation` via `IndexArticle.first` (both have empty index
  questions `some []`), linking all three canonical groups from the selected
  program and ordinary prefix.
* **Separating controls**:
  refuses duplicate canonical group admission, missing prerequisites (`propext`
  without `Iff`, `Classical.choice` without `Nonempty`, `DeclareQuotient`
  without `Eq`), and inadmissible `.v438` feature requests (`dataRecord` on
  `Nonempty` versus `Iff`) across both editions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation
open ParametricSource (ParameterTerms)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme Policy policy admitted)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level head value saying assumed declared atLevel zeroAt sortAt prop)
open Elimination (oneAt)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open Ordinary (From params)
open DeclarationOrder (Library Allows)
open Files (Names Issued)
open QuotientMembers (soundType)
open QuotientReduction (EqAllowedAt)
open QuotientAdmission (nameConst u0 eqScheme eqHeader eqFamily SafeEqDecl
  quotient_step_v438 quotient_step_v436 quotSound_step_v438 quotSound_step_v436)
open PropextAdmission (iffScheme iffHeader iffFamily propextType propext_step_v438 propext_step_v436)
open ChoiceAdmission (nonemptyScheme nonemptyHeader nonemptyFamily choiceType
  choice_step_v438 choice_step_v436)
open PolicyCorrespondence (specPolicyOf sessionPolicyOf PolicyLe
  derived_perm_propext derived_perm_choice derived_perm_sound derived_perm_quotient)
open InstalledSignatures (visible_of_induct visible_of_ctor)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace CanonicalGroupReplay

/-- `CheckDeclControls.nonemptyDecl` and `InstalledSignatures.nonemptyDecl` are definitionally equal. -/
theorem nonemptyDecl_eq : CheckDeclControls.nonemptyDecl = InstalledSignatures.nonemptyDecl := rfl

/-- `specPolicyOf .sealed` is below every `Spec.AxiomPolicy`. -/
theorem sealed_le_any (α : AxiomPolicy) : PolicyLe (specPolicyOf .sealed) α where
  unsafeMono h := nomatch h
  partialMono h := nomatch h
  axiomMono _ _ h := False.elim (List.not_mem_nil h.2.2)
  canonicalMono _ := rfl

/-! ## 1. `.v438` linked canonical group replay from `Theory.empty` -/

section Replay438

open Revision
open Revision.Controls (eqNew dataRecord propOnly eq_unchanged)
open Revision.Layout (Request data)

/-- `.v438` request for `Iff` (`StdAxioms.iffDecl`) with its canonical propositional-record
features (`dataRecord`: large elimination, projections, and structure eta). -/
def iffNew : Request :=
  ⟨StdAxioms.iffDecl, false, some [dataRecord], data StdAxioms.iffDecl false,
    [(Recursors.declared dataRecord).record StdAxioms.iffDecl false 0]⟩

/-- `.v438` request for `Nonempty` (`CheckDeclControls.nonemptyDecl`) with its canonical
impredicative `Prop`-only recursor (`propOnly`: no large elimination, projections, or eta). -/
def nonemptyNew : Request :=
  ⟨CheckDeclControls.nonemptyDecl, false, some [propOnly], data CheckDeclControls.nonemptyDecl false,
    [(Recursors.declared propOnly).record CheckDeclControls.nonemptyDecl false 0]⟩

theorem eqNew_records_eq : eqNew.records = Block.blockInfos eqDecl false := rfl

theorem iffNew_records_eq : iffNew.records = Block.blockInfos StdAxioms.iffDecl false := rfl

theorem nonemptyNew_names_eq :
    nonemptyNew.records.map ConstInfo.name =
      [nonemptyName, nonemptyIntroName, Lean4Lean.recName nonemptyName] := rfl

theorem nonemptyNew_nodup : (nonemptyNew.records.map ConstInfo.name).Nodup := by
  rw [nonemptyNew_names_eq]
  simp [nonemptyName, nonemptyIntroName, Lean4Lean.recName]

/-- Linked `.v438` theory states built from `Theory.empty`:
`Theory.empty → tEq → tEqIff → tAll`, plus standalone `Theory.empty → tNonempty`. -/
def tEq : Revision.Theory := addFamily Revision.Theory.empty eqNew
def tEqIff : Revision.Theory := addFamily tEq iffNew
def tAll : Revision.Theory := addFamily tEqIff nonemptyNew
def tNonempty : Revision.Theory := addFamily Revision.Theory.empty nonemptyNew

theorem tEq_env_eq :
    tEq.env = (Block.blockInfos eqDecl false).foldl Env.extend Env.empty := rfl

theorem tEqIff_env_eq :
    tEqIff.env = (Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend tEq.env := rfl

theorem tAll_env_eq :
    tAll.env = nonemptyNew.records.foldl Env.extend tEqIff.env := rfl

theorem tNonempty_env_eq :
    tNonempty.env = nonemptyNew.records.foldl Env.extend Env.empty := rfl

/-- `eqNew` passes `Core.checkBlock` under `specPolicyOf .sealed` by reusing
`HistoryControls.equality` directly (both policies have `allowUnsafe = false`, and
`Core.checkBlock` reads no other policy field). -/
theorem eq_checkBlock_sealed :
    Core.checkBlock (specPolicyOf .sealed) Revision.Theory.empty [] 60 eqNew = true :=
  HistoryControls.equality

private theorem tEq_eq_K :
    tEq = { tEq with env := eqNew.records.foldl Check.extendN Env.empty } :=
  congrArg (fun E => { tEq with env := E }) (by
    change tEq.env = _
    rw [tEq_env_eq, ← eqNew_records_eq, ← Check.extendN_eq])

private theorem tEqIff_eq_K :
    tEqIff = { tEqIff with
      env := iffNew.records.foldl Check.extendN (eqNew.records.foldl Check.extendN Env.empty) } :=
  congrArg (fun E => { tEqIff with env := E }) (by
    change tEqIff.env = _
    rw [tEqIff_env_eq, ← iffNew_records_eq, tEq_env_eq, ← eqNew_records_eq, ← Check.extendN_eq])

private theorem tAll_eq_K :
    tAll = { tAll with
      env := nonemptyNew.records.foldl Check.extendN
        (iffNew.records.foldl Check.extendN (eqNew.records.foldl Check.extendN Env.empty)) } :=
  congrArg (fun E => { tAll with env := E }) (by
    change tAll.env = _
    rw [tAll_env_eq, tEqIff_env_eq, ← iffNew_records_eq, tEq_env_eq, ← eqNew_records_eq,
      ← Check.extendN_eq])

set_option maxHeartbeats 1500000 in
theorem iff_checkBlock_sealed :
    Core.checkBlock (specPolicyOf .sealed) tEq [] 60 iffNew = true := by
  rw [tEq_eq_K]
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem nonempty_after_eqIff_checkBlock_sealed :
    Core.checkBlock (specPolicyOf .sealed) tEqIff [] 60 nonemptyNew = true := by
  rw [tEqIff_eq_K]
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem nonempty_empty_checkBlock_sealed :
    Core.checkBlock (specPolicyOf .sealed) Revision.Theory.empty [] 60 nonemptyNew = true := by
  decide +kernel

/-- Real `.v438` admission step `Theory.empty → tEq` for any `AxiomPolicy`. -/
theorem step_eq_v438 (α : AxiomPolicy) : Revision.Step α Revision.Theory.empty tEq :=
  (sealed_le_any α).step
    (Core.block_sound Theory.init (eqL := []) (fun _ m => nomatch m) eq_checkBlock_sealed)

/-- Real `.v438` admission step `tEq → tEqIff` for any `AxiomPolicy`. -/
theorem step_iff_v438 (α : AxiomPolicy) : Revision.Step α tEq tEqIff := by
  have hValEq : tEq.Valid := ((step_eq_v438 (specPolicyOf .sealed)).preserves Theory.init).2
  exact (sealed_le_any α).step
    (Core.block_sound hValEq (eqL := []) (fun _ m => nomatch m) iff_checkBlock_sealed)

/-- Real `.v438` admission step `tEqIff → tAll` for any `AxiomPolicy`. -/
theorem step_nonempty_v438 (α : AxiomPolicy) : Revision.Step α tEqIff tAll := by
  have hValEq : tEq.Valid := ((step_eq_v438 (specPolicyOf .sealed)).preserves Theory.init).2
  have hValEqIff : tEqIff.Valid := ((step_iff_v438 (specPolicyOf .sealed)).preserves hValEq).2
  exact (sealed_le_any α).step
    (Core.block_sound hValEqIff (eqL := []) (fun _ m => nomatch m)
      nonempty_after_eqIff_checkBlock_sealed)

/-- Real `.v438` standalone admission step `Theory.empty → tNonempty` for any `AxiomPolicy`. -/
theorem step_nonempty_empty_v438 (α : AxiomPolicy) : Revision.Step α Revision.Theory.empty tNonempty :=
  (sealed_le_any α).step
    (Core.block_sound Theory.init (eqL := []) (fun _ m => nomatch m) nonempty_empty_checkBlock_sealed)

/-- Safe `Nonempty` lookups from folding `nonemptyNew.records` onto any environment `E`. -/
theorem nonemptyNew_installed (E : Env) :
    NonemptyInstalled (nonemptyNew.records.foldl Env.extend E) := by
  have hInd : (nonemptyNew.records.foldl Env.extend E).lookup nonemptyName =
      some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false false) := by
    refine (Env.lookup_foldl_extend_of_mem (E := E) nonemptyNew_nodup
      (ci := Block.typeInfo CheckDeclControls.nonemptyDecl false
        (CheckDeclControls.nonemptyDecl.types.head (by simp [CheckDeclControls.nonemptyDecl])))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self)))).trans ?_
    rfl
  have hIntro : (nonemptyNew.records.foldl Env.extend E).lookup nonemptyIntroName =
      some (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType nonemptyName 0 1 1 false) := by
    refine (Env.lookup_foldl_extend_of_mem (E := E) nonemptyNew_nodup
      (ci := Block.ctorInfo CheckDeclControls.nonemptyDecl false 0
        ⟨nonemptyIntroName, [.sort (.param 0)],
          [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], []⟩)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
        (f := fun p : Nat × Spec.Constructor =>
          Block.ctorInfo CheckDeclControls.nonemptyDecl false p.1 p.2)
        (a := (0, ⟨nonemptyIntroName, [.sort (.param 0)],
          [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], []⟩))
        (by simp [CheckDeclControls.nonemptyDecl, InductDecl.ctors, InductDecl.norig]))))).trans ?_
    rfl
  exact ⟨hInd, hIntro⟩

private theorem lookup_none_tEq {nm : Name}
    (h1 : nm ∉ [eqName, eqReflName, Lean4Lean.recName eqName]) :
    tEq.env.lookup nm = none := by
  rw [tEq_env_eq, Env.lookup_foldl_extend_of_not_mem (by rw [Spec.eq_names]; exact h1)]
  rfl

private theorem lookup_none_tEqIff {nm : Name}
    (h1 : nm ∉ [eqName, eqReflName, Lean4Lean.recName eqName])
    (h2 : nm ∉ [iffName, iffIntroName, Lean4Lean.recName iffName]) :
    tEqIff.env.lookup nm = none := by
  rw [tEqIff_env_eq, Env.lookup_foldl_extend_of_not_mem (by rw [StdAxioms.iff_names]; exact h2)]
  exact lookup_none_tEq h1

private theorem lookup_none_tAll {nm : Name}
    (h1 : nm ∉ [eqName, eqReflName, Lean4Lean.recName eqName])
    (h2 : nm ∉ [iffName, iffIntroName, Lean4Lean.recName iffName])
    (h3 : nm ∉ [nonemptyName, nonemptyIntroName, Lean4Lean.recName nonemptyName]) :
    tAll.env.lookup nm = none := by
  rw [tAll_env_eq, Env.lookup_foldl_extend_of_not_mem (by rw [nonemptyNew_names_eq]; exact h3)]
  exact lookup_none_tEqIff h1 h2

private theorem lookup_none_tNonempty {nm : Name}
    (h3 : nm ∉ [nonemptyName, nonemptyIntroName, Lean4Lean.recName nonemptyName]) :
    tNonempty.env.lookup nm = none := by
  rw [tNonempty_env_eq, Env.lookup_foldl_extend_of_not_mem (by rw [nonemptyNew_names_eq]; exact h3)]
  rfl

/-- **Minimal `.v438` `Eq` replay from `Theory.empty`**:
derives `History`, `Valid`, `Grows`, `SafeEqDecl`, `EqAllowedAt _ .safe`, `quotInit = false`,
and freshness of all quotient constants and `Quot.sound`. -/
theorem replay_eq_v438 (α : AxiomPolicy) :
    History α tEq ∧
    tEq.Valid ∧
    Grows Theory.empty tEq ∧
    SafeEqDecl tEq.env ∧
    EqAllowedAt tEq .safe ∧
    tEq.env.quotInit = false ∧
    (∀ ci ∈ tEq.revision.quotientConstants, tEq.env.lookup ci.name = none) ∧
    tEq.env.lookup quotSoundName = none := by
  have hStep := step_eq_v438 α
  have hHist : History α tEq := .step .empty hStep
  obtain ⟨hGrows, hValid⟩ := hStep.preserves Theory.init
  have hEq : SafeEqDecl tEq.env := InstalledSignatures.eq_block_safeEqDecl Spec.eq_nodup
  have hFreshQ : ∀ ci ∈ tEq.revision.quotientConstants, tEq.env.lookup ci.name = none := by
    intro ci hci
    rw [hValid.revision] at hci
    simp only [Revision.quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl | rfl <;>
      exact lookup_none_tEq (by
        simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
          eqName, eqReflName, Lean4Lean.recName])
  have hFreshS : tEq.env.lookup quotSoundName = none :=
    lookup_none_tEq (by simp [quotSoundName, eqName, eqReflName, Lean4Lean.recName])
  exact ⟨hHist, hValid, hGrows, hEq, hEq.eqAllowed .safe, rfl, hFreshQ, hFreshS⟩

/-- **Minimal `.v438` `Eq → Iff` replay from `Theory.empty`**:
derives `History`, `Valid`, `Grows`, `SafeEqDecl`, `IffInstalled`, and `propext` freshness. -/
theorem replay_eq_iff_v438 (α : AxiomPolicy) :
    History α tEqIff ∧
    tEqIff.Valid ∧
    Grows Theory.empty tEqIff ∧
    Grows tEq tEqIff ∧
    SafeEqDecl tEqIff.env ∧
    IffInstalled tEqIff.env ∧
    tEqIff.env.lookup propextName = none := by
  obtain ⟨hHist1, hVal1, hG1, hEq1, _, _, _, _⟩ := replay_eq_v438 α
  have hStep2 := step_iff_v438 α
  obtain ⟨hG2, hVal2⟩ := hStep2.preserves hVal1
  have hEq2 : SafeEqDecl tEqIff.env := hEq1.mono hG2.names
  have hIff2 : IffInstalled tEqIff.env := InstalledSignatures.iff_block_installed StdAxioms.iff_nodup
  have hFreshP : tEqIff.env.lookup propextName = none :=
    lookup_none_tEqIff
      (by simp [propextName, eqName, eqReflName, Lean4Lean.recName])
      (by simp [propextName, iffName, iffIntroName, Lean4Lean.recName])
  exact ⟨.step hHist1 hStep2, hVal2, hG1.trans hG2, hG2, hEq2, hIff2, hFreshP⟩

/-- **Minimal `.v438` `Nonempty` replay from `Theory.empty`**:
derives `History`, `Valid`, `Grows`, `NonemptyInstalled`, and `Classical.choice` freshness. -/
theorem replay_nonempty_v438 (α : AxiomPolicy) :
    History α tNonempty ∧
    tNonempty.Valid ∧
    Grows Theory.empty tNonempty ∧
    NonemptyInstalled tNonempty.env ∧
    tNonempty.env.lookup choiceName = none := by
  have hStep := step_nonempty_empty_v438 α
  obtain ⟨hG, hVal⟩ := hStep.preserves Theory.init
  have hNe : NonemptyInstalled tNonempty.env := nonemptyNew_installed Env.empty
  have hFreshC : tNonempty.env.lookup choiceName = none :=
    lookup_none_tNonempty (by simp [choiceName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
  exact ⟨.step .empty hStep, hVal, hG, hNe, hFreshC⟩

/-- **Full linked `.v438` replay of `Eq`, `Iff`, and `Nonempty` from `Theory.empty`**:
derives `History`, `Valid`, `Grows`, all three safe installed signatures (`SafeEqDecl`,
`IffInstalled`, `NonemptyInstalled`), `EqAllowedAt _ .safe`, visibility across `.v438`'s
`hideProofs`, safety (`constAllowed .safe`), `quotInit = false`, and freshness of all
quotient constants and canonical axiom names (`propext`, `Quot.sound`, `Classical.choice`). -/
theorem replay_groups_v438 (α : AxiomPolicy) :
    History α tAll ∧
    Relation.ReflTransGen (Revision.Step α) Revision.Theory.empty tAll ∧
    tAll.Valid ∧
    Grows Revision.Theory.empty tAll ∧
    SafeEqDecl tAll.env ∧
    EqAllowedAt tAll .safe ∧
    IffInstalled tAll.env ∧
    NonemptyInstalled tAll.env ∧
    (tAll.visible.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) ∧
     tAll.visible.lookup iffName =
      some (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName] false false false) ∧
     tAll.visible.lookup nonemptyName =
      some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false false)) ∧
    tAll.env.quotInit = false ∧
    (∀ ci ∈ tAll.revision.quotientConstants, tAll.env.lookup ci.name = none) ∧
    tAll.env.lookup propextName = none ∧
    tAll.env.lookup quotSoundName = none ∧
    tAll.env.lookup choiceName = none := by
  obtain ⟨hHist2, hVal2, hG12, _, hEq2, hIff2, _⟩ := replay_eq_iff_v438 α
  have hStep1 := step_eq_v438 α
  have hStep2 := step_iff_v438 α
  have hStep3 := step_nonempty_v438 α
  obtain ⟨hG3, hVal3⟩ := hStep3.preserves hVal2
  have hEq3 : SafeEqDecl tAll.env := hEq2.mono hG3.names
  have hIff3 : IffInstalled tAll.env := ⟨hG3.names.lookup hIff2.1, hG3.names.lookup hIff2.2⟩
  have hNe3 : NonemptyInstalled tAll.env := nonemptyNew_installed tEqIff.env
  have hSeq : Relation.ReflTransGen (Revision.Step α) Revision.Theory.empty tAll :=
    .tail (.tail (.tail .refl hStep1) hStep2) hStep3
  have hVisEq : tAll.visible.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) :=
    (visible_of_induct (hG3.names.lookup
      (((step_iff_v438 α).preserves ((hStep1.preserves Theory.init).2)).1.names.lookup
        (InstalledSignatures.eq_block_lookup_induct Spec.eq_nodup)))).1
  have hVisIff := (visible_of_induct hIff3.1).1
  have hVisNe := (visible_of_induct hNe3.1).1
  have hFreshQ : ∀ ci ∈ tAll.revision.quotientConstants, tAll.env.lookup ci.name = none := by
    intro ci hci
    rw [hVal3.revision] at hci
    simp only [Revision.quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl | rfl <;>
      exact lookup_none_tAll
        (by simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
          eqName, eqReflName, Lean4Lean.recName])
        (by simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
          iffName, iffIntroName, Lean4Lean.recName])
        (by simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
          nonemptyName, nonemptyIntroName, Lean4Lean.recName])
  have hFreshP : tAll.env.lookup propextName = none :=
    lookup_none_tAll
      (by simp [propextName, eqName, eqReflName, Lean4Lean.recName])
      (by simp [propextName, iffName, iffIntroName, Lean4Lean.recName])
      (by simp [propextName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
  have hFreshS : tAll.env.lookup quotSoundName = none :=
    lookup_none_tAll
      (by simp [quotSoundName, eqName, eqReflName, Lean4Lean.recName])
      (by simp [quotSoundName, iffName, iffIntroName, Lean4Lean.recName])
      (by simp [quotSoundName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
  have hFreshC : tAll.env.lookup choiceName = none :=
    lookup_none_tAll
      (by simp [choiceName, eqName, eqReflName, Lean4Lean.recName])
      (by simp [choiceName, iffName, iffIntroName, Lean4Lean.recName])
      (by simp [choiceName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
  exact ⟨.step hHist2 hStep3, hSeq, hVal3, hG12.trans hG3, hEq3, hEq3.eqAllowed .safe,
    hIff3, hNe3, ⟨hVisEq, hVisIff, hVisNe⟩, rfl, hFreshQ, hFreshP, hFreshS, hFreshC⟩

end Replay438

/-! ## 2. Connecting `.v438` replay from `Theory.empty` to the four policy steps -/

section PolicyConnection438

open Revision

/-- **Complete 7-step `.v438` replay from `Theory.empty`** (`Eq`, `Iff`, `Nonempty`,
`DeclareQuotient`, `propext`, `Quot.sound`, `Classical.choice`):
takes ONLY the three local authored axiom admissions `Allows C pP`, `Allows C pS`,
`Allows C pC` (plus any `pQ : Policy`) — with ZERO assumed `Valid`, `Grows`, installed
signatures, or manual `Spec` policies — and derives `Revision.History`, `Valid`,
`Grows Theory.empty _`, installed signatures, `quotEqn`, and automatic lifting into
`Spec.AxiomPolicy.standard` whenever `.open ∉ [pQ, pP, pS, pC]`. -/
theorem full_replay_v438 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {oldP oldS oldC : Library N} {pQ pP pS pC : Policy}
    {iP eP : T (Names N) (params 0) head}
    {qS eS : T (Names N) (params 1) head} {uS vS : T (Names N) (params 1) level}
    {nC : T (Names N) (params 1) head} {uC : T (Names N) (params 1) level}
    (yesP : Allows C pP oldP (LevelTransport.publish (n := 0) (saying (propextType iP eP) assumed)))
    (yesS : Allows C pS oldS (LevelTransport.publish (n := 1) (saying (soundType qS eS uS vS) assumed)))
    (yesC : Allows C pC oldC (LevelTransport.publish (n := 1) (saying (choiceType nC uC) assumed))) :
    let ps := [pQ, pP, pS, pC]
    let t4 := Revision.addQuotient tAll
    let t5 := t4.append [.axiomInfo propextName 0 canonicalPropextType false]
    let t6 := t5.append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]
    let t7 := t6.append [.axiomInfo choiceName 1 canonicalChoiceType false]
    History (sessionPolicyOf ps) t7 ∧
    t7.Valid ∧
    Grows Theory.empty t7 ∧
    SafeEqDecl t7.env ∧
    IffInstalled t7.env ∧
    NonemptyInstalled t7.env ∧
    Revision.v438.Installed t7.env ∧
    t7.equations quotEqn ∧
    (.open ∉ ps → History AxiomPolicy.standard t7) := by
  intro ps t4 t5 t6 t7
  obtain ⟨hHist3, _, hVal3, hG03, hEq3, _, hIff3, hNe3, _, hUninit, hFreshQ, hFreshP, hFreshS, hFreshC⟩ :=
    replay_groups_v438 (sessionPolicyOf ps)
  obtain ⟨hSteps, hVal7, hG37, hStdSteps⟩ :=
    PolicyCorrespondence.mixed_session_v438 C yesP yesS yesC hVal3 hEq3 hIff3 hNe3
      hUninit hFreshQ hFreshP hFreshS hFreshC
  obtain ⟨hHist7, _⟩ := hHist3.transport hSteps
  have hRdy : tAll.revision.Ready tAll.env := hEq3.ready tAll.revision hUninit hFreshQ
  have hQStep := (quotient_step_v438 hVal3 hEq3 hUninit hFreshQ).2.2.2.2.1 (sessionPolicyOf ps)
  have hVal4 : t4.Valid := (hQStep.preserves hVal3).2
  have hG47 : Grows t4 t7 := by
    have hL2 : Revision.Step (sessionPolicyOf ps) t4 t5 :=
      (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).step
        (propext_step_v438 hVal4 (hEq3.mono hRdy.grows)
          ⟨hRdy.grows.lookup hIff3.1, hRdy.grows.lookup hIff3.2⟩
          (by
            change (tAll.revision.install tAll.env).lookup propextName = none
            rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
            · exact hFreshP
            · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, propextName,
                quotName, quotMkName, quotLiftName, quotIndName])
          (derived_perm_propext C yesP).2.1).2.1
    have hG45 : Grows t4 t5 := (hL2.preserves hVal4).1
    have hVal5 : t5.Valid := (hL2.preserves hVal4).2
    have hInst5 : t5.revision.Installed t5.env := by
      rw [← hG45.revision]; exact hRdy.installed.mono hG45.names
    have hEqA5 : EqAllowedAt t5 .safe := (hEq3.mono (hRdy.grows.trans hG45.names)).eqAllowed .safe
    have hRev5 : t5.revision = .v438 := hVal5.revision
    obtain ⟨uS', hTyS⟩ := QuotientAdmission.soundType_typed hInst5 hEqA5
    rw [hRev5] at hTyS hInst5
    have hFreshS5 : t5.env.lookup quotSoundName = none := by
      change (t4.env.extend _).lookup quotSoundName = none
      rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, quotSoundName, propextName])]
      change (tAll.revision.install tAll.env).lookup quotSoundName = none
      rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
      · exact hFreshS
      · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, quotSoundName,
          quotName, quotMkName, quotLiftName, quotIndName]
    have hL3 : Revision.Step (sessionPolicyOf ps) t5 t6 :=
      (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).step
        (.single hFreshS5
          (by simp [ConstInfo.name, isQuotFamily, quotSoundName, quotName, quotMkName, quotLiftName, quotIndName])
          (.assumption (derived_perm_sound C yesS).2.1
            (fun _ => by rw [Revision.canonical, ite_eq_left rfl, hRev5]; exact ⟨rfl, rfl, hInst5⟩)
            (QuotientAdmission.soundType_levelWF .v438) hTyS))
    have hG56 : Grows t5 t6 := (hL3.preserves hVal5).1
    have hVal6 : t6.Valid := (hL3.preserves hVal5).2
    have hNe6 : NonemptyInstalled t6.env :=
      ChoiceAdmission.NonemptyInstalled.mono
        (ChoiceAdmission.NonemptyInstalled.mono (ChoiceAdmission.NonemptyInstalled.mono hNe3 hRdy.grows) hG45.names)
        hG56.names
    have hFreshC6 : t6.env.lookup choiceName = none := by
      change (t5.env.extend _).lookup choiceName = none
      rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, quotSoundName])]
      change (t4.env.extend _).lookup choiceName = none
      rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, propextName])]
      change (tAll.revision.install tAll.env).lookup choiceName = none
      rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
      · exact hFreshC
      · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, choiceName,
          quotName, quotMkName, quotLiftName, quotIndName]
    have hL4 : Revision.Step (sessionPolicyOf ps) t6 t7 :=
      (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := ps) (by simp [ps])).step
        (choice_step_v438 hVal6 hNe6 hFreshC6 (derived_perm_choice C yesC).2.1).2.1
    exact hG45.trans (hG56.trans (hL4.preserves hVal6).1)
  have hInst4 : Revision.v438.Installed t4.env := by
    have h := hRdy.installed
    rw [hVal3.revision] at h
    exact h
  have hQuotLaw4 : t4.equations quotEqn := by
    have hReg : t4.registered .quotient quotEqn := .inr ⟨rfl, List.mem_cons_self⟩
    exact ⟨.quotient, hReg, hVal4.active hReg⟩
  refine ⟨hHist7, hVal7, hG03.trans hG37, hEq3.mono hG37.names,
    ⟨hG37.names.lookup hIff3.1, hG37.names.lookup hIff3.2⟩,
    ChoiceAdmission.NonemptyInstalled.mono hNe3 hG37.names,
    hInst4.mono hG47.names, hG47.laws hQuotLaw4, ?_⟩
  intro hNotOpen
  exact ((replay_groups_v438 AxiomPolicy.standard).1.transport (hStdSteps hNotOpen)).1

/-- **Minimal `.v438` replay for `DeclareQuotient` + `Quot.sound` from `Theory.empty`**
(`Theory.empty → tEq → addQuotient tEq → append [Quot.sound]`), driven by local `Allows C pS`. -/
theorem quotient_and_sound_replay_v438 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {oldS : Library N} {pS : Policy}
    {qS eS : T (Names N) (params 1) head} {uS vS : T (Names N) (params 1) level}
    (yesS : Allows C pS oldS (LevelTransport.publish (n := 1) (saying (soundType qS eS uS vS) assumed))) :
    let tQ := Revision.addQuotient tEq
    let tQS := tQ.append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]
    History (specPolicyOf pS) tQS ∧
    tQS.Valid ∧
    Grows Theory.empty tQS ∧
    Revision.v438.Installed tQS.env ∧
    (pS ≠ .open → History AxiomPolicy.standard tQS) := by
  intro tQ tQS
  obtain ⟨hCase, hPermS, _⟩ := derived_perm_sound C yesS
  obtain ⟨hHist1, hVal1, hG01, hEq1, _, hUninit, hFreshQ, hFreshS⟩ :=
    replay_eq_v438 (specPolicyOf pS)
  obtain ⟨_, hInstQ, hEqAQ, _, hStpQAll, hValQ, _⟩ :=
    quotient_step_v438 hVal1 hEq1 hUninit hFreshQ
  have hStpQ := hStpQAll (specPolicyOf pS)
  have hG1Q : Grows tEq tQ := (hStpQ.preserves hVal1).1
  have hFreshSQ : tQ.env.lookup quotSoundName = none := by
    change (tEq.revision.install tEq.env).lookup quotSoundName = none
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact hFreshS
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, quotSoundName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hRevQ : tQ.revision = .v438 := hValQ.revision
  obtain ⟨uS', hTyS⟩ := QuotientAdmission.soundType_typed hInstQ hEqAQ
  rw [hRevQ] at hTyS hInstQ
  have hStpS : Revision.Step (specPolicyOf pS) tQ tQS :=
    .single hFreshSQ
      (by simp [ConstInfo.name, isQuotFamily, quotSoundName, quotName, quotMkName, quotLiftName, quotIndName])
      (.assumption hPermS
        (fun _ => by rw [Revision.canonical, ite_eq_left rfl, hRevQ]; exact ⟨rfl, rfl, hInstQ⟩)
        (QuotientAdmission.soundType_levelWF .v438) hTyS)
  obtain ⟨hGQS, hValQS⟩ := hStpS.preserves hValQ
  have hHistQS : History (specPolicyOf pS) tQS := .step (.step hHist1 hStpQ) hStpS
  refine ⟨hHistQS, hValQS, hG01.trans (hG1Q.trans hGQS), hInstQ.mono hGQS.names, ?_⟩
  intro hNotOpen
  have hP : pS = .sound := hCase.resolve_right hNotOpen
  subst hP
  have hLe : PolicyLe (specPolicyOf .sound) AxiomPolicy.standard :=
    (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := [.sound]) (by simp)).trans
      ((PolicyCorrespondence.sessionPolicyOf_le_standard_iff [.sound]).mpr (by simp))
  exact hLe.history hHistQS

/-- **Minimal `.v438` replay for `propext` from `Theory.empty`**
(`Theory.empty → tEq → tEqIff → append [propext]`), driven by local `Allows C pP`. -/
theorem propext_replay_v438 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {oldP : Library N} {pP : Policy}
    {iP eP : T (Names N) (params 0) head}
    (yesP : Allows C pP oldP (LevelTransport.publish (n := 0) (saying (propextType iP eP) assumed))) :
    let tP := tEqIff.append [.axiomInfo propextName 0 canonicalPropextType false]
    History (specPolicyOf pP) tP ∧
    tP.Valid ∧
    Grows Theory.empty tP ∧
    (pP ≠ .open → History AxiomPolicy.standard tP) := by
  intro tP
  obtain ⟨hCase, hPermP, _⟩ := derived_perm_propext C yesP
  obtain ⟨hHist2, hVal2, hG02, _, hEq2, hIff2, hFreshP⟩ := replay_eq_iff_v438 (specPolicyOf pP)
  obtain ⟨_, hStpP, hValP⟩ := propext_step_v438 hVal2 hEq2 hIff2 hFreshP hPermP
  have hGP : Grows tEqIff tP := (hStpP.preserves hVal2).1
  have hHistP : History (specPolicyOf pP) tP := .step hHist2 hStpP
  refine ⟨hHistP, hValP, hG02.trans hGP, ?_⟩
  intro hNotOpen
  have hP : pP = .propext := hCase.resolve_right hNotOpen
  subst hP
  have hLe : PolicyLe (specPolicyOf .propext) AxiomPolicy.standard :=
    (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := [.propext]) (by simp)).trans
      ((PolicyCorrespondence.sessionPolicyOf_le_standard_iff [.propext]).mpr (by simp))
  exact hLe.history hHistP

/-- **Minimal `.v438` replay for `Classical.choice` from `Theory.empty`**
(`Theory.empty → tNonempty → append [Classical.choice]`), driven by local `Allows C pC`. -/
theorem choice_replay_v438 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    {oldC : Library N} {pC : Policy}
    {nC : T (Names N) (params 1) head} {uC : T (Names N) (params 1) level}
    (yesC : Allows C pC oldC (LevelTransport.publish (n := 1) (saying (choiceType nC uC) assumed))) :
    let tC := tNonempty.append [.axiomInfo choiceName 1 canonicalChoiceType false]
    History (specPolicyOf pC) tC ∧
    tC.Valid ∧
    Grows Theory.empty tC ∧
    (pC ≠ .open → History AxiomPolicy.standard tC) := by
  intro tC
  obtain ⟨hCase, hPermC, _⟩ := derived_perm_choice C yesC
  obtain ⟨hHist1, hVal1, hG01, hNe1, hFreshC⟩ := replay_nonempty_v438 (specPolicyOf pC)
  obtain ⟨_, hStpC, hValC⟩ := choice_step_v438 hVal1 hNe1 hFreshC hPermC
  have hGC : Grows tNonempty tC := (hStpC.preserves hVal1).1
  have hHistC : History (specPolicyOf pC) tC := .step hHist1 hStpC
  refine ⟨hHistC, hValC, hG01.trans hGC, ?_⟩
  intro hNotOpen
  have hP : pC = .choose := hCase.resolve_right hNotOpen
  subst hP
  have hLe : PolicyLe (specPolicyOf .choose) AxiomPolicy.standard :=
    (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := [.choose]) (by simp)).trans
      ((PolicyCorrespondence.sessionPolicyOf_le_standard_iff [.choose]).mpr (by simp))
  exact hLe.history hHistC

/-- **Discharging `InstalledSignatures.PubPrefix` directly from `Theory.empty`**:
every `Revision.Grows` and `Theory.Valid` obligation of `InstalledSignatures.propext_from_prefix_v438`
is satisfied by `replay_eq_iff_v438` (never assumed). -/
theorem pubPrefix_propext_from_empty_v438 {N : Type}
    {M : Places N} {env : ArticleEncoding.Vocabulary N}
    {external : Name → N} {refer : N → Name}
    (C : GuardedPremises.Interpretation (Names N))
    {eqSym iffSym : N} (hNeq : iffSym ≠ eqSym) {etaFlag : Bool} {p : Policy}
    {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    {D_e : T (Names N) (params 0) elimination} {s : T (Names N) (params 0) recTy}
    (aligned : ArticleEncoding.Faithful M external env)
    (yes : Allows C p
      [(iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s), (eqSym, eqScheme E r)]
      (LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed))) :
    let st₀ : InstalledSignatures.PrefixState N := ⟨[], fun _ => none, Revision.Theory.empty⟩
    let stF : InstalledSignatures.PrefixState N :=
      ⟨[(iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s), (eqSym, eqScheme E r)],
        fun _ => none, tEqIff⟩
    InstalledSignatures.PubPrefix M env external refer st₀ stF ∧
    (p = .propext ∨ p = .open) ∧
    Revision.Step (specPolicyOf p) tEqIff
      (tEqIff.append [.axiomInfo propextName 0 canonicalPropextType false]) ∧
    (tEqIff.append [.axiomInfo propextName 0 canonicalPropextType false]).Valid := by
  intro st₀ stF
  obtain ⟨_, hVal2, _, hG12, _, _, hFreshP⟩ := replay_eq_iff_v438 (specPolicyOf p)
  have hG01 : Grows Revision.Theory.empty tEq := (replay_eq_v438 (specPolicyOf p)).2.2.1
  let st1 : InstalledSignatures.PrefixState N := ⟨[(eqSym, eqScheme E r)], fun _ => none, tEq⟩
  have hEqFresh : ∀ ci ∈ Block.blockInfos eqDecl false, Revision.Theory.empty.env.lookup ci.name = none :=
    fun _ _ => rfl
  have hIffFresh : ∀ ci ∈ Block.blockInfos StdAxioms.iffDecl false, tEq.env.lookup ci.name = none :=
    StdAxioms.iff_fresh
  have ⟨hRenderEq, hRowsEq, hBlkEq⟩ := InstalledSignatures.eqDecl_exports_eqScheme (env 1)
    (InstalledSignatures.faithful_universe_zero aligned 1)
    (InstalledSignatures.faithful_universe_param0 aligned) E r
  have ⟨hRenderIff, hRowsIff, hBlkIff⟩ := InstalledSignatures.iffDecl_exports_iffScheme (env 0)
    (InstalledSignatures.faithful_universe_zero aligned 0) etaFlag D_e s
  have hFreshSym1 : eqSym ∉ st₀.old.map Prod.fst := fun h => nomatch h
  have hFreshSym2 : iffSym ∉ st1.old.map Prod.fst := by
    change iffSym ∉ [eqSym]
    simp [hNeq]
  have hStep1 : InstalledSignatures.PubStep M env external refer st₀ st1 := by
    change InstalledSignatures.PubStep M env external refer st₀
      ⟨(eqSym, eqScheme E r) :: st₀.old, st₀.table, tEq⟩
    rw [← hBlkEq]
    exact .inductiveBlock hFreshSym1 hEqFresh Spec.eq_nodup hRenderEq hRowsEq tEq_env_eq hG01
  have hStep2 : InstalledSignatures.PubStep M env external refer st1 stF := by
    change InstalledSignatures.PubStep M env external refer st1
      ⟨(iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s) :: st1.old, st1.table, tEqIff⟩
    rw [← hBlkIff]
    exact .inductiveBlock hFreshSym2 hIffFresh StdAxioms.iff_nodup
      hRenderIff hRowsIff tEqIff_env_eq hG12
  have hPref : InstalledSignatures.PubPrefix M env external refer st₀ stF :=
    .tail (.tail .refl hStep1) hStep2
  obtain ⟨hCase, _, _, hStpP, hValP⟩ := InstalledSignatures.propext_from_prefix_v438
    (M := M) (env := env) (external := external) (refer := refer)
    (st₀ := st₀) (stE1 := st₀) (stE2 := st1) (stI1 := st1) (stI2 := stF) (stF := stF)
    (E := E) (r := r) (D_e := D_e) (s := s)
    C aligned .refl hFreshSym1 hEqFresh tEq_env_eq hG01 rfl .refl hFreshSym2 hIffFresh
    tEqIff_env_eq hG12 rfl .refl hVal2 hFreshP yes
  exact ⟨hPref, hCase, hStpP, hValP⟩

end PolicyConnection438

/-! ## 3. `.v436` linked canonical group replay from `(Env.empty, fun _ => False)` -/

section Replay436

open Check

/-- The three canonical inductive declarations in `.v436`. -/
def eqGroup436 : List Check.Decl := [.inductDecl false eqDecl]
def eqIffGroup436 : List Check.Decl := [.inductDecl false eqDecl, .inductDecl false StdAxioms.iffDecl]
def nonemptyGroup436 : List Check.Decl := [.inductDecl false CheckDeclControls.nonemptyDecl]
def groups436 : List Check.Decl :=
  [.inductDecl false eqDecl,
   .inductDecl false StdAxioms.iffDecl,
   .inductDecl false CheckDeclControls.nonemptyDecl]

theorem eqGroup436_checked (pg : ProjGuardPolicy) :
    checkDecls true pg (specPolicyOf .sealed) 12 [] false [] eqGroup436 = true := by
  cases pg <;> decide +kernel

theorem eqIffGroup436_checked (pg : ProjGuardPolicy) :
    checkDecls true pg (specPolicyOf .sealed) 12 [] false [] eqIffGroup436 = true := by
  cases pg <;> decide +kernel

theorem nonemptyGroup436_checked (pg : ProjGuardPolicy) :
    checkDecls true pg (specPolicyOf .sealed) 12 [] false [] nonemptyGroup436 = true := by
  cases pg <;> decide +kernel

theorem groups436_checked (pg : ProjGuardPolicy) :
    checkDecls true pg (specPolicyOf .sealed) 12 [] false [] groups436 = true := by
  cases pg <;> decide +kernel

/-- Resulting `.v436` environment and equation sets from `(Env.empty, fun _ => False)`. -/
def stEq436 : Spec.Env × (Spec.Equation → Prop) := Check.Decl.envs eqGroup436 (Env.empty, fun _ => False)
def stEqIff436 : Spec.Env × (Spec.Equation → Prop) := Check.Decl.envs eqIffGroup436 (Env.empty, fun _ => False)
def stNonempty436 : Spec.Env × (Spec.Equation → Prop) := Check.Decl.envs nonemptyGroup436 (Env.empty, fun _ => False)
def stAll436 : Spec.Env × (Spec.Equation → Prop) := Check.Decl.envs groups436 (Env.empty, fun _ => False)

theorem stAll436_env_eq :
    stAll436.1 =
      (Block.blockInfos CheckDeclControls.nonemptyDecl false).foldl Env.extend
        ((Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend
          ((Block.blockInfos eqDecl false).foldl Env.extend Env.empty)) := rfl

/-- **Full linked `.v436` replay of `Eq`, `Iff`, and `Nonempty` from `(Env.empty, fun _ => False)`**:
derives `TypedEnvExt`, `EnvClosed`, `SafeClosed`, `SafeEqDecl`, `IffInstalled`,
`NonemptyInstalled`, `quotInit = false`, and freshness for both `ProjGuardPolicy` modes and
any `AxiomPolicy`. -/
theorem replay_groups_v436 (pg : ProjGuardPolicy) (α : AxiomPolicy) :
    TypedEnvExt true pg α (Env.empty, fun _ => False) stAll436 ∧
    EnvClosed stAll436.1 stAll436.2 ∧
    SafeClosed stAll436.1 stAll436.2 ∧
    SafeEqDecl stAll436.1 ∧
    IffInstalled stAll436.1 ∧
    NonemptyInstalled stAll436.1 ∧
    stAll436.1.quotInit = false ∧
    (∀ ci ∈ Revision.v436.quotientConstants, stAll436.1.lookup ci.name = none) ∧
    stAll436.1.lookup propextName = none ∧
    stAll436.1.lookup quotSoundName = none ∧
    stAll436.1.lookup choiceName = none := by
  have hExtSealed : TypedEnvExt true pg (specPolicyOf .sealed) (Env.empty, fun _ => False) stAll436 :=
    checkDecls_sound (fun _ h => by cases h) (groups436_checked pg)
  have hExt : TypedEnvExt true pg α (Env.empty, fun _ => False) stAll436 :=
    (sealed_le_any α).typedEnvExt hExtSealed
  have hCl : EnvClosed stAll436.1 stAll436.2 := hExt.envClosed envClosed_empty
  have hSafe : SafeClosed stAll436.1 stAll436.2 := hExt.safeClosed_of_empty
  obtain ⟨⟨hEq, hIff, hNe, hUninit, hFreshP, hFreshS, hFreshC⟩, _, _, _, _⟩ :=
    InstalledSignatures.controls_prefix pg
  have hFreshQ : ∀ ci ∈ Revision.v436.quotientConstants, stAll436.1.lookup ci.name = none := by
    intro ci hci
    change ci ∈ quotInfos at hci
    simp only [quotInfos, List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl | rfl <;> (
      rw [stAll436_env_eq,
        Env.lookup_foldl_extend_of_not_mem (by
          rw [nonemptyDecl_eq, InstalledSignatures.nonempty_names]
          simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
            nonemptyName, nonemptyIntroName, Lean4Lean.recName]),
        Env.lookup_foldl_extend_of_not_mem (by
          rw [StdAxioms.iff_names]
          simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
            iffName, iffIntroName, Lean4Lean.recName]),
        Env.lookup_foldl_extend_of_not_mem (by
          rw [Spec.eq_names]
          simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
            eqName, eqReflName, Lean4Lean.recName])]
      rfl)
  exact ⟨hExt, hCl, hSafe, hEq, hIff, hNe, hUninit, hFreshQ, hFreshP, hFreshS, hFreshC⟩

/-- **Complete 7-step `.v436` replay from `(Env.empty, fun _ => False)`** (`Eq`, `Iff`, `Nonempty`,
`DeclareQuotient`, `propext`, `Quot.sound`, `Classical.choice`):
takes ONLY the three local authored admissions `Allows C pP`, `Allows C pS`, `Allows C pC`
(plus any `pQ : Policy`) — with ZERO assumed `EnvClosed`, installed signatures, or manual
`Spec` policies — and derives `TypedEnvExt`, `EnvClosed`, `SafeClosed`, installed signatures,
and automatic lifting to `AxiomPolicy.standard` whenever `.open ∉ [pQ, pP, pS, pC]`. -/
theorem full_replay_v436 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (pg : ProjGuardPolicy)
    {oldP oldS oldC : Library N} {pQ pP pS pC : Policy}
    {iP eP : T (Names N) (params 0) head}
    {qS eS : T (Names N) (params 1) head} {uS vS : T (Names N) (params 1) level}
    {nC : T (Names N) (params 1) head} {uC : T (Names N) (params 1) level}
    (yesP : Allows C pP oldP (LevelTransport.publish (n := 0) (saying (propextType iP eP) assumed)))
    (yesS : Allows C pS oldS (LevelTransport.publish (n := 1) (saying (soundType qS eS uS vS) assumed)))
    (yesC : Allows C pC oldC (LevelTransport.publish (n := 1) (saying (choiceType nC uC) assumed))) :
    let ps := [pQ, pP, pS, pC]
    let eqs' := fun df => stAll436.2 df ∨ df = quotEqn
    let E4 := Revision.install .v436 stAll436.1
    let E5 := E4.extend (.axiomInfo propextName 0 canonicalPropextType false)
    let E6 := E5.extend (.axiomInfo quotSoundName 1 (Revision.v436.soundType) false)
    let E7 := E6.extend (.axiomInfo choiceName 1 canonicalChoiceType false)
    TypedEnvExt true pg (sessionPolicyOf ps) (Env.empty, fun _ => False) (E7, eqs') ∧
    EnvClosed E7 eqs' ∧
    SafeClosed E7 eqs' ∧
    SafeEqDecl E7 ∧
    IffInstalled E7 ∧
    NonemptyInstalled E7 ∧
    (.open ∉ ps → TypedEnvExt true pg AxiomPolicy.standard (Env.empty, fun _ => False) (E7, eqs')) := by
  intro ps eqs' E4 E5 E6 E7
  obtain ⟨hExt3, hCl3, _, hEq3, hIff3, hNe3, hUninit, hFreshQ, hFreshP, hFreshS, hFreshC⟩ :=
    replay_groups_v436 pg (sessionPolicyOf ps)
  obtain ⟨hExt37, hCl7, hStd37⟩ :=
    PolicyCorrespondence.mixed_session_v436 C yesP yesS yesC hCl3 hEq3 hIff3 hNe3
      hUninit hFreshQ hFreshP hFreshS hFreshC
  have hExt07 : TypedEnvExt true pg (sessionPolicyOf ps) (Env.empty, fun _ => False) (E7, eqs') :=
    hExt3.trans hExt37
  have hSafe7 : SafeClosed E7 eqs' := hExt07.safeClosed_of_empty
  have hRdy : Revision.v436.Ready stAll436.1 := hEq3.ready .v436 hUninit hFreshQ
  have hFreshP4 : E4.lookup propextName = none := by
    dsimp only [E4]
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact hFreshP
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, propextName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hFreshS5 : E5.lookup quotSoundName = none := by
    dsimp only [E5, E4]
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, quotSoundName, propextName]),
      Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact hFreshS
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, quotSoundName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hFreshC6 : E6.lookup choiceName = none := by
    dsimp only [E6, E5, E4]
    rw [Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, quotSoundName]),
      Env.lookup_extend_ne _ _ (by simp [ConstInfo.name, choiceName, propextName]),
      Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · exact hFreshC
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, choiceName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hLe37 : stAll436.1.LE E7 :=
    hRdy.grows.trans ((Env.LE.extend hFreshP4).trans ((Env.LE.extend hFreshS5).trans (Env.LE.extend hFreshC6)))
  refine ⟨hExt07, hCl7, hSafe7, hEq3.mono hLe37,
    ⟨hLe37.lookup hIff3.1, hLe37.lookup hIff3.2⟩,
    ChoiceAdmission.NonemptyInstalled.mono hNe3 hLe37, ?_⟩
  intro hNotOpen
  exact (replay_groups_v436 pg AxiomPolicy.standard).1.trans (hStd37 hNotOpen)

/-- **Minimal `.v436` replay for `DeclareQuotient` + `Quot.sound` from `(Env.empty, fun _ => False)`**
(`Eq`, `DeclareQuotient`, `Quot.sound`), driven by local `Allows C pS`. -/
theorem quotient_and_sound_replay_v436 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (pg : ProjGuardPolicy) {oldS : Library N} {pS : Policy}
    {qS eS : T (Names N) (params 1) head} {uS vS : T (Names N) (params 1) level}
    (yesS : Allows C pS oldS (LevelTransport.publish (n := 1) (saying (soundType qS eS uS vS) assumed))) :
    let eqs' := fun df => stEq436.2 df ∨ df = quotEqn
    let E_q := Revision.install .v436 stEq436.1
    let E_qs := E_q.extend (.axiomInfo quotSoundName 1 (Revision.v436.soundType) false)
    TypedEnvExt true pg (specPolicyOf pS) (Env.empty, fun _ => False) (E_qs, eqs') ∧
    EnvClosed E_qs eqs' ∧
    (pS ≠ .open → TypedEnvExt true pg AxiomPolicy.standard (Env.empty, fun _ => False) (E_qs, eqs')) := by
  intro eqs' E_q E_qs
  obtain ⟨hCase, hPermS, _⟩ := derived_perm_sound C yesS
  have hExt1 : TypedEnvExt true pg (specPolicyOf pS) (Env.empty, fun _ => False) stEq436 :=
    (sealed_le_any (specPolicyOf pS)).typedEnvExt
      (checkDecls_sound (fun _ h => by cases h) (eqGroup436_checked pg))
  have hCl1 : EnvClosed stEq436.1 stEq436.2 := hExt1.envClosed envClosed_empty
  have hEq1 : SafeEqDecl stEq436.1 := InstalledSignatures.eq_block_safeEqDecl Spec.eq_nodup
  have hFreshQ : ∀ ci ∈ Revision.v436.quotientConstants, stEq436.1.lookup ci.name = none := by
    intro ci hci
    change ci ∈ quotInfos at hci
    simp only [quotInfos, List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl | rfl <;> (
      change ((Block.blockInfos eqDecl false).foldl Env.extend Env.empty).lookup _ = none
      rw [Env.lookup_foldl_extend_of_not_mem (by
        rw [Spec.eq_names]
        simp [ConstInfo.name, quotName, quotMkName, quotLiftName, quotIndName,
          eqName, eqReflName, Lean4Lean.recName])]
      rfl)
  obtain ⟨_, _, hStpQ, _, _⟩ :=
    quotient_step_v436 (ext := true) (pg := pg) (policy := specPolicyOf pS) hCl1 hEq1 rfl hFreshQ
  have hFreshS : E_q.lookup quotSoundName = none := by
    dsimp only [E_q]
    rw [Revision.install, Env.lookup_foldl_extend_of_not_mem]
    · change ((Block.blockInfos eqDecl false).foldl Env.extend Env.empty).lookup quotSoundName = none
      rw [Env.lookup_foldl_extend_of_not_mem (by
        rw [Spec.eq_names]; simp [quotSoundName, eqName, eqReflName, Lean4Lean.recName])]
      rfl
    · simp [Revision.quotientConstants, quotInfos, ConstInfo.name, quotSoundName,
        quotName, quotMkName, quotLiftName, quotIndName]
  have hStpS :=
    quotSound_step_v436 (pg := pg) (policy := specPolicyOf pS) hCl1 hEq1 rfl hFreshQ hFreshS hPermS
  have hExtQS : TypedEnvExt true pg (specPolicyOf pS) (Env.empty, fun _ => False) (E_qs, eqs') :=
    .step (.step hExt1 hStpQ) hStpS
  have hClQS : EnvClosed E_qs eqs' := hExtQS.envClosed envClosed_empty
  refine ⟨hExtQS, hClQS, ?_⟩
  intro hNotOpen
  have hP : pS = .sound := hCase.resolve_right hNotOpen
  subst hP
  have hLe : PolicyLe (specPolicyOf .sound) AxiomPolicy.standard :=
    (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := [.sound]) (by simp)).trans
      ((PolicyCorrespondence.sessionPolicyOf_le_standard_iff [.sound]).mpr (by simp))
  exact hLe.typedEnvExt hExtQS

/-- **Minimal `.v436` replay for `propext` from `(Env.empty, fun _ => False)`** (`Eq`, `Iff`, `propext`). -/
theorem propext_replay_v436 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (pg : ProjGuardPolicy) {oldP : Library N} {pP : Policy}
    {iP eP : T (Names N) (params 0) head}
    (yesP : Allows C pP oldP (LevelTransport.publish (n := 0) (saying (propextType iP eP) assumed))) :
    let E_p := stEqIff436.1.extend (.axiomInfo propextName 0 canonicalPropextType false)
    TypedEnvExt true pg (specPolicyOf pP) (Env.empty, fun _ => False) (E_p, stEqIff436.2) ∧
    EnvClosed E_p stEqIff436.2 ∧
    (pP ≠ .open → TypedEnvExt true pg AxiomPolicy.standard (Env.empty, fun _ => False) (E_p, stEqIff436.2)) := by
  intro E_p
  obtain ⟨hCase, hPermP, _⟩ := derived_perm_propext C yesP
  have hExt2 : TypedEnvExt true pg (specPolicyOf pP) (Env.empty, fun _ => False) stEqIff436 :=
    (sealed_le_any (specPolicyOf pP)).typedEnvExt
      (checkDecls_sound (fun _ h => by cases h) (eqIffGroup436_checked pg))
  have hCl2 : EnvClosed stEqIff436.1 stEqIff436.2 := hExt2.envClosed envClosed_empty
  have hLeEqIff : ((Block.blockInfos eqDecl false).foldl Env.extend Env.empty).LE stEqIff436.1 :=
    Env.LE.foldl_extend StdAxioms.iff_fresh StdAxioms.iff_nodup
  have hEq2 : SafeEqDecl stEqIff436.1 :=
    (InstalledSignatures.eq_block_safeEqDecl Spec.eq_nodup).mono hLeEqIff
  have hIff2 : IffInstalled stEqIff436.1 := InstalledSignatures.iff_block_installed StdAxioms.iff_nodup
  have hFreshP : stEqIff436.1.lookup propextName = none := by
    change ((Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend
      ((Block.blockInfos eqDecl false).foldl Env.extend Env.empty)).lookup propextName = none
    rw [Env.lookup_foldl_extend_of_not_mem (by
          rw [StdAxioms.iff_names]; simp [propextName, iffName, iffIntroName, Lean4Lean.recName]),
      Env.lookup_foldl_extend_of_not_mem (by
          rw [Spec.eq_names]; simp [propextName, eqName, eqReflName, Lean4Lean.recName])]
    rfl
  obtain ⟨hStpP, hClP⟩ := propext_step_v436 (pg := pg) hCl2 hEq2 hIff2 hFreshP hPermP
  have hExtP : TypedEnvExt true pg (specPolicyOf pP) (Env.empty, fun _ => False) (E_p, stEqIff436.2) :=
    .step hExt2 hStpP
  refine ⟨hExtP, hClP, ?_⟩
  intro hNotOpen
  have hP : pP = .propext := hCase.resolve_right hNotOpen
  subst hP
  have hLe : PolicyLe (specPolicyOf .propext) AxiomPolicy.standard :=
    (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := [.propext]) (by simp)).trans
      ((PolicyCorrespondence.sessionPolicyOf_le_standard_iff [.propext]).mpr (by simp))
  exact hLe.typedEnvExt hExtP

/-- **Minimal `.v436` replay for `Classical.choice` from `(Env.empty, fun _ => False)`** (`Nonempty`, `Classical.choice`). -/
theorem choice_replay_v436 {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (pg : ProjGuardPolicy) {oldC : Library N} {pC : Policy}
    {nC : T (Names N) (params 1) head} {uC : T (Names N) (params 1) level}
    (yesC : Allows C pC oldC (LevelTransport.publish (n := 1) (saying (choiceType nC uC) assumed))) :
    let E_c := stNonempty436.1.extend (.axiomInfo choiceName 1 canonicalChoiceType false)
    TypedEnvExt true pg (specPolicyOf pC) (Env.empty, fun _ => False) (E_c, stNonempty436.2) ∧
    EnvClosed E_c stNonempty436.2 ∧
    (pC ≠ .open → TypedEnvExt true pg AxiomPolicy.standard (Env.empty, fun _ => False) (E_c, stNonempty436.2)) := by
  intro E_c
  obtain ⟨hCase, hPermC, _⟩ := derived_perm_choice C yesC
  have hExt1 : TypedEnvExt true pg (specPolicyOf pC) (Env.empty, fun _ => False) stNonempty436 :=
    (sealed_le_any (specPolicyOf pC)).typedEnvExt
      (checkDecls_sound (fun _ h => by cases h) (nonemptyGroup436_checked pg))
  have hCl1 : EnvClosed stNonempty436.1 stNonempty436.2 := hExt1.envClosed envClosed_empty
  have hNe1 : NonemptyInstalled stNonempty436.1 :=
    InstalledSignatures.nonempty_block_installed (InstalledSignatures.nonempty_nodup false)
  have hFreshC : stNonempty436.1.lookup choiceName = none := by
    change ((Block.blockInfos CheckDeclControls.nonemptyDecl false).foldl Env.extend Env.empty).lookup
      choiceName = none
    rw [Env.lookup_foldl_extend_of_not_mem (by
      rw [nonemptyDecl_eq, InstalledSignatures.nonempty_names]
      simp [choiceName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])]
    rfl
  obtain ⟨hStpC, hClC⟩ := choice_step_v436 (pg := pg) hCl1 hNe1 hFreshC hPermC
  have hExtC : TypedEnvExt true pg (specPolicyOf pC) (Env.empty, fun _ => False) (E_c, stNonempty436.2) :=
    .step hExt1 hStpC
  refine ⟨hExtC, hClC, ?_⟩
  intro hNotOpen
  have hP : pC = .choose := hCase.resolve_right hNotOpen
  subst hP
  have hLe : PolicyLe (specPolicyOf .choose) AxiomPolicy.standard :=
    (PolicyCorrespondence.specPolicyOf_le_sessionPolicyOf (ps := [.choose]) (by simp)).trans
      ((PolicyCorrespondence.sessionPolicyOf_le_standard_iff [.choose]).mpr (by simp))
  exact hLe.typedEnvExt hExtC

end Replay436

/-! ## 4. Authored-program formation and layout for `Eq`, `Iff`, and `Nonempty` -/

section AuthoredFormation

open OriginalArticle (Steps)

/-- **`Eq` formation and layout reused directly from `IndexControls.formation`**:
no formation proof for `Eq` is restated; this pairs `IndexControls.formation` directly with
the policy-independent `DeclareQuotient` step. -/
theorem eq_formation_reused {N : Type} [DecidableEq N] (M : Places N)
    {env : ArticleEncoding.Vocabulary N} {external : Name → N} {refer : N → Name}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    {first : N} {p : Policy} {start rest : Steps N p} {t : Revision.Theory}
    {α : AxiomPolicy} {constants : List ConstInfo}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : ArticleEncoding.Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (fresh : (t.append constants).env.lookup eqName = none)
    (run : Execution.Checks F p [] (start ++ .publish first (eqScheme E r) :: rest)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
      ∀ prior : InductDecl → Prop,
        Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
          (Revision.familyJ (Spec.FamilyAssignment.headers (t.append constants) eqDecl) .safe)
          eqDecl ∧ Spec.Block.LaidOut prior eqDecl :=
  IndexControls.formation env M ready aligned unique free compatible permitted original fresh run

/-- `ConstructorArticle.Input` for `StdAxioms.iffDecl`. -/
theorem iff_input {N : Type} (env : ArticleEncoding.Vocabulary N)
    {external : Name → N} {refer : N → Name} (etaFlag : Bool)
    (zero : (env 0).universeAt .zero = zeroAt noSorts) :
    ConstructorArticle.Input env external refer StdAxioms.iffDecl iffHeader [iffFamily etaFlag] := by
  have hRender : PublicHeader.render (env 0) StdAxioms.iffDecl = some ⟨_, iffHeader⟩ := by
    change some (Sigma.mk _ (FormationSpine.Header.parameter (sortAt noSorts ((env 0).universeAt .zero))
      (FormationSpine.Header.parameter (sortAt noSorts (Elimination.under ((env 0).universeAt .zero)))
        (FormationSpine.Header.former (sortAt noSorts (Elimination.under (Elimination.under ((env 0).universeAt .zero))))
          .stop)))) = some (Sigma.mk _ iffHeader)
    rw [zero]; rfl
  refine ⟨⟨by decide +kernel, ?_, ?_, hRender⟩, ?_, rfl, ⟨fun _ => some etaFlag, rfl⟩, ?_, ?_⟩
  · intro a ha
    change a ∈ [Spec.Expr.sort .zero, Spec.Expr.sort .zero] at ha
    rcases List.mem_cons.mp ha with rfl | m
    · exact ⟨trivial, trivial⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨trivial, trivial⟩
  · intro ty mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨trivial, trivial⟩
  · intro ty mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · intro p mem f hf
    obtain rfl := List.mem_singleton.mp mem
    rcases List.mem_cons.mp hf with rfl | m
    · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro p mem x hx
    obtain rfl := List.mem_singleton.mp mem
    exact nomatch hx

/-- `Iff` has no index arguments, so its `IndexArticle.questions` list is empty. -/
theorem iff_questions_empty {N : Type} (env : ArticleEncoding.Vocabulary N) :
    IndexArticle.questions StdAxioms.iffDecl env iffHeader = some [] := rfl

theorem iff_direct :
    ∀ q ∈ StdAxioms.iffDecl.ctors, Spec.ConstructorFormation.Pattern StdAxioms.iffDecl q.2 := by
  intro q h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Selected-program formation and layout for `Iff` (`StdAxioms.iffDecl`)** via
`IndexArticle.first`: no formation or index evidence is assumed. -/
theorem iff_formation {N : Type} [DecidableEq N] (M : Places N)
    {env : ArticleEncoding.Vocabulary N} {external : Name → N} {refer : N → Name}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {etaFlag : Bool} {D_e : T (Names N) (params 0) elimination} {s : T (Names N) (params 0) recTy}
    {first : N} {p : Policy} {start rest : Steps N p} {t : Revision.Theory}
    {α : AxiomPolicy} {constants : List ConstInfo}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : ArticleEncoding.Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (fresh : (t.append constants).env.lookup iffName = none)
    (run : Execution.Checks F p []
      (start ++ .publish first (iffScheme (ConstructorLookup.flag etaFlag) D_e s) :: rest)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
    ∃ choice : Spec.FieldUniverses.Assignment,
      Spec.Block.typeInfos (Spec.FieldUniverses.group choice StdAxioms.iffDecl) false =
        Spec.Block.typeInfos StdAxioms.iffDecl false ∧
      (∀ j c, Spec.Block.ctorInfo (Spec.FieldUniverses.group choice StdAxioms.iffDecl) false j
          (Spec.FieldUniverses.annotate choice c) =
        Spec.Block.ctorInfo StdAxioms.iffDecl false j c) ∧
      ∀ prior : InductDecl → Prop,
        Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
          (Revision.familyJ (Spec.FamilyAssignment.headers (t.append constants) StdAxioms.iffDecl) .safe)
          (Spec.FieldUniverses.group choice StdAxioms.iffDecl) ∧
        Spec.Block.LaidOut prior (Spec.FieldUniverses.group choice StdAxioms.iffDecl) := by
  have zero := InstalledSignatures.faithful_universe_zero aligned 0
  erw [← PropextAdmission.iffHeader_block_eq_scheme etaFlag D_e s] at run
  have clear : ∀ ci ∈ Spec.Block.typeInfos StdAxioms.iffDecl false,
      (t.append constants).env.lookup ci.name = none := by
    intro ci mem
    obtain rfl := List.mem_singleton.mp mem
    exact fresh
  have ans : IndexQuestions.Answered F (DeclarationOrder.after [] start)
      (IndexArticle.questions StdAxioms.iffDecl env iffHeader) :=
    ⟨[], iff_questions_empty env, fun _ h => nomatch h⟩
  obtain ⟨seq, choice, _, hTypes, hCtors, ok⟩ := IndexArticle.first (M := M) ready aligned unique free
    compatible permitted original (iff_input env etaFlag zero) iff_direct
    (by intro h; exact (Nat.lt_irrefl 1 h).elim) clear (List.nodup_singleton _) run ans
  exact ⟨seq, choice, hTypes, hCtors, ok⟩

/-- `ConstructorArticle.Input` for `CheckDeclControls.nonemptyDecl`. -/
theorem nonempty_input {N : Type} (env : ArticleEncoding.Vocabulary N)
    {external : Name → N} {refer : N → Name}
    (param : (env 1).universeAt (.param 0) = u0)
    (zero : (env 1).universeAt .zero = zeroAt noSorts) :
    ConstructorArticle.Input env external refer CheckDeclControls.nonemptyDecl
      nonemptyHeader [nonemptyFamily] := by
  have hRender : PublicHeader.render (env 1) CheckDeclControls.nonemptyDecl =
      some ⟨_, nonemptyHeader⟩ := by
    change some (Sigma.mk _ (FormationSpine.Header.parameter (sortAt noSorts ((env 1).universeAt (.param 0)))
      (FormationSpine.Header.former (sortAt noSorts (Elimination.under ((env 1).universeAt .zero)))
        .stop))) = some (Sigma.mk _ nonemptyHeader)
    rw [param, zero]; rfl
  refine ⟨⟨by decide +kernel, ?_, ?_, hRender⟩, ?_, rfl, ⟨fun _ => none, rfl⟩, ?_, ?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨Spec.param0_wf, trivial⟩
  · intro ty mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨trivial, trivial⟩
  · intro ty mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · intro p mem f hf
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨trivial, trivial⟩
  · intro p mem x hx
    obtain rfl := List.mem_singleton.mp mem
    exact nomatch hx

/-- `Nonempty` has no index arguments, so its `IndexArticle.questions` list is empty. -/
theorem nonempty_questions_empty {N : Type} (env : ArticleEncoding.Vocabulary N) :
    IndexArticle.questions CheckDeclControls.nonemptyDecl env nonemptyHeader = some [] := rfl

theorem nonempty_direct :
    ∀ q ∈ CheckDeclControls.nonemptyDecl.ctors,
      Spec.ConstructorFormation.Pattern CheckDeclControls.nonemptyDecl q.2 := by
  intro q h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Selected-program formation and layout for `Nonempty` (`CheckDeclControls.nonemptyDecl`)**
via `IndexArticle.first`: no formation or index evidence is assumed. -/
theorem nonempty_formation {N : Type} [DecidableEq N] (M : Places N)
    {env : ArticleEncoding.Vocabulary N} {external : Name → N} {refer : N → Name}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {E : T (Names N) (params 1) elimination} {r : T (Names N) (params 1) recTy}
    {first : N} {p : Policy} {start rest : Steps N p} {t : Revision.Theory}
    {α : AxiomPolicy} {constants : List ConstInfo}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : ArticleEncoding.Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (fresh : (t.append constants).env.lookup nonemptyName = none)
    (run : Execution.Checks F p []
      (start ++ .publish first (LevelTransport.publish (n := 1) (nonemptyScheme u0 E r)) :: rest)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
    ∃ choice : Spec.FieldUniverses.Assignment,
      Spec.Block.typeInfos (Spec.FieldUniverses.group choice CheckDeclControls.nonemptyDecl) false =
        Spec.Block.typeInfos CheckDeclControls.nonemptyDecl false ∧
      (∀ j c, Spec.Block.ctorInfo (Spec.FieldUniverses.group choice CheckDeclControls.nonemptyDecl) false j
          (Spec.FieldUniverses.annotate choice c) =
        Spec.Block.ctorInfo CheckDeclControls.nonemptyDecl false j c) ∧
      ∀ prior : InductDecl → Prop,
        Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
          (Revision.familyJ (Spec.FamilyAssignment.headers (t.append constants) CheckDeclControls.nonemptyDecl) .safe)
          (Spec.FieldUniverses.group choice CheckDeclControls.nonemptyDecl) ∧
        Spec.Block.LaidOut prior (Spec.FieldUniverses.group choice CheckDeclControls.nonemptyDecl) := by
  have param := InstalledSignatures.faithful_universe_param0 aligned
  have zero := InstalledSignatures.faithful_universe_zero aligned 1
  erw [← ChoiceAdmission.nonemptyHeader_block_eq_scheme E r] at run
  have clear : ∀ ci ∈ Spec.Block.typeInfos CheckDeclControls.nonemptyDecl false,
      (t.append constants).env.lookup ci.name = none := by
    intro ci mem
    obtain rfl := List.mem_singleton.mp mem
    exact fresh
  have ans : IndexQuestions.Answered F (DeclarationOrder.after [] start)
      (IndexArticle.questions CheckDeclControls.nonemptyDecl env nonemptyHeader) :=
    ⟨[], nonempty_questions_empty env, fun _ h => nomatch h⟩
  obtain ⟨seq, choice, _, hTypes, hCtors, ok⟩ := IndexArticle.first (M := M) ready aligned unique free
    compatible permitted original (nonempty_input env param zero) nonempty_direct
    (by intro h; exact (Nat.lt_irrefl 1 h).elim) clear (List.nodup_singleton _) run ans
  exact ⟨seq, choice, hTypes, hCtors, ok⟩

end AuthoredFormation

/-! ## 5. Separating positive and refusal controls across both editions -/

section Controls

open Revision
open Revision.Controls (eqNew dataRecord propOnly)
open Check

/-- Separating controls for canonical group replay across `.v438` and `.v436`:
1. **Duplicate-group refusals (`.v438`)**: re-submitting `eqNew` after `tEq`, `iffNew` after
   `tEqIff`, or `nonemptyNew` after `tAll` is refused by `Core.checkBlock`.
2. **Missing-prerequisite refusals (`.v438`)**:
   - `tEq` alone has `¬ IffInstalled tEq.env` (cannot admit `propext`),
   - `tEqIff` has `¬ NonemptyInstalled tEqIff.env` (cannot admit `Classical.choice`),
   - `tNonempty` alone has `¬ EqInstalled tNonempty.env` and `¬ Revision.v438.Ready tNonempty.env`
     (cannot admit `DeclareQuotient`).
3. **`.v438` feature-permission separation (`Nonempty` vs `Iff`)**: `Nonempty` refuses
   `dataRecord` (data field inside `Prop` forbids large elimination, projections, and eta),
   whereas `Iff` permits `dataRecord` (`Prop`-only fields).
4. **Missing-prerequisite refusals (`.v436`)**: `checkDecl` refuses `propext` after `eqDecl`
   alone, `Classical.choice` after `eqDecl + iffDecl`, and `DeclareQuotient` after `nonemptyDecl`
   alone, for both `ProjGuardPolicy` modes. -/
theorem controls_canonical_replay (pg : ProjGuardPolicy) :
    (Core.checkBlock AxiomPolicy.standard tEq [] 60 eqNew = false ∧
     Core.checkBlock AxiomPolicy.standard tEqIff [] 60 iffNew = false ∧
     Core.checkBlock AxiomPolicy.standard tAll [] 60 nonemptyNew = false) ∧
    (¬ IffInstalled tEq.env ∧
     ¬ NonemptyInstalled tEqIff.env ∧
     ¬ EqInstalled tNonempty.env ∧
     ¬ Revision.v438.Ready tNonempty.env) ∧
    (Features.decideBlock CheckDeclControls.nonemptyDecl [dataRecord] = false ∧
     Features.decideBlock StdAxioms.iffDecl [dataRecord] = true) ∧
    (checkDecl true pg .standard (envOf (Block.blockInfos eqDecl false).reverse false) [] [] 12
       (.axiomDecl propextName 0 canonicalPropextType false) = false ∧
     checkDecl true pg .standard
       (envOf (Block.blockInfos eqDecl false ++ Block.blockInfos StdAxioms.iffDecl false).reverse false)
       [] [] 12 (.axiomDecl choiceName 1 canonicalChoiceType false) = false ∧
     checkDecl true pg .standard
       (envOf (Block.blockInfos CheckDeclControls.nonemptyDecl false).reverse false) [] [] 12
       .quotDecl = false) := by
  refine ⟨⟨by rw [tEq_eq_K]; decide +kernel,
           by rw [tEqIff_eq_K]; decide +kernel,
           by rw [tAll_eq_K]; decide +kernel⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by cases pg <;> decide +kernel, by cases pg <;> decide +kernel, by cases pg <;> decide +kernel⟩⟩
  · intro hIff
    have hNone : tEq.env.lookup iffName = none :=
      lookup_none_tEq (by simp [iffName, eqName, eqReflName, Lean4Lean.recName])
    exact nomatch hNone.symm.trans hIff.1
  · intro hNe
    have hNone : tEqIff.env.lookup nonemptyName = none :=
      lookup_none_tEqIff
        (by simp [nonemptyName, eqName, eqReflName, Lean4Lean.recName])
        (by simp [nonemptyName, iffName, iffIntroName, Lean4Lean.recName])
    exact nomatch hNone.symm.trans hNe.1
  · intro ⟨_, _, _, _, _, _, _, _, hLook, _⟩
    have hNone : tNonempty.env.lookup eqName = none :=
      lookup_none_tNonempty (by simp [eqName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
    rw [hNone] at hLook
    cases hLook
  · intro hRdy
    have hNone : tNonempty.env.lookup eqName = none :=
      lookup_none_tNonempty (by simp [eqName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
    obtain ⟨_, _, _, _, _, _, _, _, hLook, _⟩ := hRdy.2.1
    rw [hNone] at hLook
    cases hLook

end Controls

end CanonicalGroupReplay
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
