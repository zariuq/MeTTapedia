module

public import Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice01
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice02
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice03
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice04
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice05
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice06
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice07
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice08
public import Mettapedia.Languages.Megalodon.RuleModuleSourceSlice09

@[expose] public section

/-!
# Full Source-Bound Soundness Capstone for `MegalodonKernel.module`

Assembles all 9 slices covering **every single one of the 773 rewrite rules** (and **all 164
judgment heads**, with `| _, _, _ => False` catch-all) of the literal
`Mettapedia/metta/gslt/module/MegalodonKernel.module` file loaded via `#module_file`
(reusing `RealizationSource.MegalodonKernel.module` and `IndexedReachabilityGuard` directly,
zero hand-copied rules), and transfers soundness end-to-end through `ModuleReading`:

1. **Full 773/773 Coverage & Polymorphic `RowSound`**:
   - `mg_all_773_covered : ∀ i : Fin mgRows.length, i ∈ all773Idxs` (`decide +kernel`).
   - `mg_all_rows_sound {Rel} : ∀ i : Fin mgRows.length, RowSound mgEvalCon MgHeadSound Rel (mgRule i)`,
     polymorphic over **any** host relation `Rel` (including any `"identity"` host oracle).
   - `mg_derives_sound`, `mg_closure_sound` (T1 set-store closure), and
     `mg_terminal_run_sound` (disciplined terminal runs).
2. **Direct `#module_file` Bridges**:
   - `mg_derives_thmCheckLazy`, `mg_derives_thmCheck`, `mg_derives_reachesTT` (reusing
     `IndexedReachabilityGuard.negative_excludes_reach` and `checked_realization_acyclic`).
   - All 8 indexed admission heads (`thy.select-param`, `thy.select-known`, `thy.admit-param`,
     `thy.admit-def`, `thy.admit-axiom`, `thy.admit-hole`, `thy.fill-hole`, `thy.admit-thm`)
     sound into `SearchFullAdmitStep`, lifting multi-step `SourceReachableThy` directly into
     `SearchFullReachableThy`.
3. **End-to-End Semantic Soundness & Consistency Directly from `#module_file`**:
   - Holds for every closed primitive profile, instantiated with zero remaining `PrimsClosed`
     assumption for **all 6 real profiles** (`egal`, `egalWithEps`, `hf`, `mizar`, `hoas`,
     `setmm`), for both `Derives` and disciplined T1 terminal runs.
4. **Positive & Negative Controls Directly on Literal `#module_file`**:
   - Positive control 1: literal multi-step `Derives` derivation showing `thm.check.lazy` accepts
     `∀ p : prop, p → p` in `FullIdxThy.empty egalPrims .nil`.
   - Positive control 2: literal multi-step `Derives` derivation showing `tm.reaches.tt` returns
     `bool.t` on a direct cycle.
   - Negative control 1: `thm.check.lazy` and `thm.check` NEVER accept `falseStmt = ∀ p : prop, p`
     in any `#module_file`-admitted theory with no axioms or open holes (for any host `Rel`).
   - Negative control 2: on the 2-definition cycle (`param X, def D := X`, realizing
     `X := D → False`), `thy.admit-def` CANNOT succeed via literal `#module_file` `Derives`,
     even when `Rel := Set.univ` accepts every `"identity"` query.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceSoundness

open Mettapedia.Logic.LP (Term Atom Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax
  (consequence Discipline DisciplinedStep TerminalWith Determinate)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore
  (AskTiming)
open Mettapedia.Languages.Megalodon.RealizationSource
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.KernelModel
open Mettapedia.Languages.Megalodon.KernelSemanticSoundness
open Mettapedia.Languages.Megalodon.IndexedReachabilityGuard
open Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims
open Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice01
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice02
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice03
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice04
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice05
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice06
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice07
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice08
open Mettapedia.Languages.Megalodon.RuleModuleSourceSlice09

universe w

abbrev MgTerm := FTerm (Fin mgRows.length)
abbrev MgAtom := FAtom (Fin mgRows.length)
abbrev MgSubst := FSubst (Fin mgRows.length)

/-! ## Section 1: Complete 773/773 Coverage, Full-Module Soundness, and T1 Transfer -/

/-- Concatenation of all 9 slice index lists (`0..772`, 773 rules). -/
def all773Idxs : List (Fin mgRows.length) :=
  slice01Idxs ++ slice02Idxs ++ slice03Idxs ++ slice04Idxs ++ slice05Idxs ++
  slice06Idxs ++ slice07Idxs ++ slice08Idxs ++ slice09Idxs

theorem all773Idxs_length : all773Idxs.length = 773 := by decide +kernel

/-- Kernel-checked certificate that `all773Idxs` covers every `i : Fin mgRows.length`. -/
theorem mg_all_773_covered : ∀ i : Fin mgRows.length, i ∈ all773Idxs :=
  coversAllFin_of_bool (by decide +kernel)

/-- **Full 773/773 Row Soundness**: every single rewrite rule of the literal `#module_file`-loaded
`MegalodonKernel.module` satisfies `RowSound mgEvalCon MgHeadSound Rel (mgRule i)` for any host
relation `Rel`. -/
theorem mg_all_rows_sound {Rel : Set MgAtom} :
    ∀ i : Fin mgRows.length, RowSound mgEvalCon MgHeadSound Rel (mgRule i) := by
  intro i
  have hmem := mg_all_773_covered i
  simp only [all773Idxs, List.mem_append] at hmem
  rcases hmem with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
  · exact slice01_rows_sound i h1
  · exact slice02_rows_sound i h2
  · exact slice03_rows_sound i h3
  · exact slice04_rows_sound i h4
  · exact slice05_rows_sound i h5
  · exact slice06_rows_sound i h6
  · exact slice07_rows_sound i h7
  · exact slice08_rows_sound i h8
  · exact slice09_rows_sound i h9

/-- **Full-Module `Derives` Soundness**: every derivation in the literal `#module_file`-loaded
`MegalodonKernel.module` satisfies `CallSound mgEvalCon MgHeadSound`. -/
theorem mg_derives_sound {Rel : Set MgAtom} {src tgt : MgTerm}
    (h : Derives mgRule Rel src tgt) :
    CallSound mgEvalCon MgHeadSound src tgt :=
  derives_sound_of_rows mg_all_rows_sound h

/-- **Full-Module T1 Set-Store Closure Soundness**: every `valueRow C w` in the `ModuleReading`
set-store closure of the literal `MegalodonKernel.module` satisfies `CallSound`. -/
theorem mg_closure_sound {Rel : Finset MgAtom} {C₀ C w : MgTerm}
    (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    (hIn : valueRow C w ∈
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure.closure
        (consequence (P := reading mgRule)) (seed C₀ Rel)) :
    CallSound mgEvalCon MgHeadSound C w :=
  closure_sound_of_rows mg_allRangeRestricted mg_all_rows_sound ground relGround hIn

/-- **Full-Module T1 Disciplined Terminal-Run Soundness**: every `valueRow C w` produced by any
disciplined terminal execution of `reading mgRule` satisfies `CallSound`. -/
theorem mg_terminal_run_sound (discipline : Discipline) (timing : AskTiming)
    {Rel : Finset MgAtom} {C₀ C w : MgTerm}
    (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset MgTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading mgRule)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading mgRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading mgRule) after)
    (hIn : valueRow C w ∈ after) :
    CallSound mgEvalCon MgHeadSound C w :=
  terminal_run_sound_of_rows discipline timing mg_allRangeRestricted mg_all_rows_sound
    ground relGround run terminal uniquePolicy hIn

/-! ## Section 2: Ground Term Encoders & `evalTerm` Inversion Lemmas -/

def encUNat : UNat → MgTerm
  | .z => mkApp "nat.z" []
  | .s n => mkApp "nat.s" [encUNat n]

theorem evalTerm_encUNat (n : UNat) : evalTerm mgEvalCon (encUNat n) = some (.nat n) := by
  induction n with
  | z => simp only [encUNat, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | s n ih =>
    simp only [encUNat, evalTerm_mkApp, List.map, ih, sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem encUNat_isGround (n : UNat) : (encUNat n).isGround := by
  induction n with
  | z => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | s n ih =>
    exact isGround_mkApp.mpr (by intro a h; simp only [List.mem_singleton] at h; exact h ▸ ih)

def encMBool : MBool → MgTerm
  | .t => mkApp "bool.t" []
  | .f => mkApp "bool.f" []

theorem evalTerm_encMBool (b : MBool) : evalTerm mgEvalCon (encMBool b) = some (.bool b) := by
  cases b <;> simp only [encMBool, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encMBool_isGround (b : MBool) : (encMBool b).isGround := by
  cases b <;> exact isGround_mkApp.mpr (by intro _ h; cases h)

def encName : Name → MgTerm
  | .nil => mkApp "nm.nil" []
  | .o n => mkApp "nm.o" [encName n]
  | .i n => mkApp "nm.i" [encName n]

theorem evalTerm_encName (n : Name) : evalTerm mgEvalCon (encName n) = some (.name n) := by
  induction n with
  | nil => simp only [encName, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | o n ih =>
    simp only [encName, evalTerm_mkApp, List.map, ih, sequenceOption_cons_some, sequenceOption_nil]
    rfl
  | i n ih =>
    simp only [encName, evalTerm_mkApp, List.map, ih, sequenceOption_cons_some, sequenceOption_nil]
    rfl

theorem encName_isGround (n : Name) : (encName n).isGround := by
  induction n with
  | nil => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | o n ih | i n ih =>
    exact isGround_mkApp.mpr (by intro a h; simp only [List.mem_singleton] at h; exact h ▸ ih)

def encNames : Names → MgTerm
  | .nil => mkApp "names.nil" []
  | .cons n rest => mkApp "names.cons" [encName n, encNames rest]

theorem evalTerm_encNames (l : Names) : evalTerm mgEvalCon (encNames l) = some (.names l) := by
  induction l with
  | nil => simp only [encNames, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons n rest ih =>
    simp only [encNames, evalTerm_mkApp, List.map, evalTerm_encName, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encNames_isGround (l : Names) : (encNames l).isGround := by
  induction l with
  | nil => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | cons n rest ih =>
    refine isGround_mkApp.mpr ?_
    intro a h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact encName_isGround n
    · exact ih

def encTp : Tp → MgTerm
  | .var i => mkApp "Tp.var" [encUNat i]
  | .prop => mkApp "Tp.prop" []
  | .base i => mkApp "Tp.base" [encUNat i]
  | .arr a b => mkApp "Tp.arr" [encTp a, encTp b]
  | .all a => mkApp "Tp.all" [encTp a]

theorem evalTerm_encTp (a : Tp) : evalTerm mgEvalCon (encTp a) = some (.tp a) := by
  induction a with
  | var i =>
    simp only [encTp, evalTerm_mkApp, List.map, evalTerm_encUNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | prop => simp only [encTp, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | base i =>
    simp only [encTp, evalTerm_mkApp, List.map, evalTerm_encUNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | arr a b iha ihb =>
    simp only [encTp, evalTerm_mkApp, List.map, iha, ihb,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | all a iha =>
    simp only [encTp, evalTerm_mkApp, List.map, iha,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTp_isGround (a : Tp) : (encTp a).isGround := by
  induction a with
  | var i | base i =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encUNat_isGround i)
  | prop => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | arr a b iha ihb =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption
  | all a iha =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ iha)

def encTm : Tm → MgTerm
  | .db i => mkApp "Tm.db" [encUNat i]
  | .named n => mkApp "Tm.named" [encName n]
  | .prim i => mkApp "Tm.prim" [encUNat i]
  | .app f x => mkApp "Tm.app" [encTm f, encTm x]
  | .lam a b => mkApp "Tm.lam" [encTp a, encTm b]
  | .imp p q => mkApp "Tm.imp" [encTm p, encTm q]
  | .all a b => mkApp "Tm.all" [encTp a, encTm b]
  | .typeApp f a => mkApp "Tm.typeApp" [encTm f, encTp a]
  | .typeLam b => mkApp "Tm.typeLam" [encTm b]
  | .typeAll b => mkApp "Tm.typeAll" [encTm b]

theorem evalTerm_encTm (m : Tm) : evalTerm mgEvalCon (encTm m) = some (.tm m) := by
  induction m with
  | db i =>
    simp only [encTm, evalTerm_mkApp, List.map, evalTerm_encUNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | named n =>
    simp only [encTm, evalTerm_mkApp, List.map, evalTerm_encName,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | prim i =>
    simp only [encTm, evalTerm_mkApp, List.map, evalTerm_encUNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | app f x ihf ihx =>
    simp only [encTm, evalTerm_mkApp, List.map, ihf, ihx,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | lam a b ihb =>
    simp only [encTm, evalTerm_mkApp, List.map, evalTerm_encTp, ihb,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | imp p q ihp ihq =>
    simp only [encTm, evalTerm_mkApp, List.map, ihp, ihq,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | all a b ihb =>
    simp only [encTm, evalTerm_mkApp, List.map, evalTerm_encTp, ihb,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | typeApp f a ihf =>
    simp only [encTm, evalTerm_mkApp, List.map, ihf, evalTerm_encTp,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | typeLam b ihb =>
    simp only [encTm, evalTerm_mkApp, List.map, ihb,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | typeAll b ihb =>
    simp only [encTm, evalTerm_mkApp, List.map, ihb,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTm_isGround (m : Tm) : (encTm m).isGround := by
  induction m with
  | db i | prim i =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encUNat_isGround i)
  | named n =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encName_isGround n)
  | app f x ihf ihx | imp f x ihf ihx =>
    refine isGround_mkApp.mpr ?_
    intro z h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption
  | lam a b ihb | all a b ihb =>
    refine isGround_mkApp.mpr ?_
    intro z h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact encTp_isGround a
    · exact ihb
  | typeApp f a ihf =>
    refine isGround_mkApp.mpr ?_
    intro z h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ihf
    · exact encTp_isGround a
  | typeLam b ihb | typeAll b ihb =>
    exact isGround_mkApp.mpr (by intro z h; simp only [List.mem_singleton] at h; exact h ▸ ihb)

def encPf : Pf → MgTerm
  | .hyp i => mkApp "Pf.hyp" [encUNat i]
  | .known n => mkApp "Pf.known" [encName n]
  | .termApp d m => mkApp "Pf.termApp" [encPf d, encTm m]
  | .proofApp d e => mkApp "Pf.proofApp" [encPf d, encPf e]
  | .proofLam p d => mkApp "Pf.proofLam" [encTm p, encPf d]
  | .termLam a d => mkApp "Pf.termLam" [encTp a, encPf d]
  | .typeApp d a => mkApp "Pf.typeApp" [encPf d, encTp a]
  | .typeLam d => mkApp "Pf.typeLam" [encPf d]

theorem evalTerm_encPf (e : Pf) : evalTerm mgEvalCon (encPf e) = some (.pf e) := by
  induction e with
  | hyp i =>
    simp only [encPf, evalTerm_mkApp, List.map, evalTerm_encUNat,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | known n =>
    simp only [encPf, evalTerm_mkApp, List.map, evalTerm_encName,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | termApp d m ihd =>
    simp only [encPf, evalTerm_mkApp, List.map, ihd, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | proofApp d e ihd ihe =>
    simp only [encPf, evalTerm_mkApp, List.map, ihd, ihe,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | proofLam p d ihd =>
    simp only [encPf, evalTerm_mkApp, List.map, evalTerm_encTm, ihd,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | termLam a d ihd =>
    simp only [encPf, evalTerm_mkApp, List.map, evalTerm_encTp, ihd,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | typeApp d a ihd =>
    simp only [encPf, evalTerm_mkApp, List.map, ihd, evalTerm_encTp,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | typeLam d ihd =>
    simp only [encPf, evalTerm_mkApp, List.map, ihd,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encPf_isGround (e : Pf) : (encPf e).isGround := by
  induction e with
  | hyp i =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encUNat_isGround i)
  | known n =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encName_isGround n)
  | termApp d m ihd =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ihd
    · exact encTm_isGround m
  | proofApp d e ihd ihe =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption
  | proofLam p d ihd =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact encTm_isGround p
    · exact ihd
  | termLam a d ihd =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact encTp_isGround a
    · exact ihd
  | typeApp d a ihd =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ihd
    · exact encTp_isGround a
  | typeLam d ihd =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ ihd)

def encPrimEntry : PrimEntry → MgTerm
  | .none => mkApp "prim.none" []
  | .some a => mkApp "prim.some" [encTp a]

theorem evalTerm_encPrimEntry (e : PrimEntry) :
    evalTerm mgEvalCon (encPrimEntry e) = some (.primEntry e) := by
  cases e with
  | none => simp only [encPrimEntry, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | some a =>
    simp only [encPrimEntry, evalTerm_mkApp, List.map, evalTerm_encTp,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encPrimEntry_isGround (e : PrimEntry) : (encPrimEntry e).isGround := by
  cases e with
  | none => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | some a =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encTp_isGround a)

def encPrims : Prims → MgTerm
  | .nil => mkApp "prims.nil" []
  | .cons e rest => mkApp "prims.cons" [encPrimEntry e, encPrims rest]

theorem evalTerm_encPrims (ps : Prims) : evalTerm mgEvalCon (encPrims ps) = some (.prims ps) := by
  induction ps with
  | nil => simp only [encPrims, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | cons e rest ih =>
    simp only [encPrims, evalTerm_mkApp, List.map, evalTerm_encPrimEntry, ih,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encPrims_isGround (ps : Prims) : (encPrims ps).isGround := by
  induction ps with
  | nil => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | cons e rest ih =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact encPrimEntry_isGround e
    · exact ih

def encTermEntry : TermEntry → MgTerm
  | .absent => mkApp "te.absent" []
  | .param a => mkApp "te.param" [encTp a]
  | .defn a b => mkApp "te.def" [encTp a, encTm b]

theorem evalTerm_encTermEntry (e : TermEntry) :
    evalTerm mgEvalCon (encTermEntry e) = some (.termEntry e) := by
  cases e with
  | absent => simp only [encTermEntry, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | param a =>
    simp only [encTermEntry, evalTerm_mkApp, List.map, evalTerm_encTp,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | defn a b =>
    simp only [encTermEntry, evalTerm_mkApp, List.map, evalTerm_encTp, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTermEntry_isGround (e : TermEntry) : (encTermEntry e).isGround := by
  cases e with
  | absent => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | param a =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encTp_isGround a)
  | defn a b =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact encTp_isGround a
    · exact encTm_isGround b

def encTermTrie : TermTrie → MgTerm
  | .nil => mkApp "tt.nil" []
  | .node e rk l r => mkApp "tt.node" [encTermEntry e, encUNat rk, encTermTrie l, encTermTrie r]

theorem evalTerm_encTermTrie (tt : TermTrie) :
    evalTerm mgEvalCon (encTermTrie tt) = some (.termTrie tt) := by
  induction tt with
  | nil => simp only [encTermTrie, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | node e rk l r ihl ihr =>
    simp only [encTermTrie, evalTerm_mkApp, List.map, evalTerm_encTermEntry, evalTerm_encUNat,
      ihl, ihr, sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTermTrie_isGround (tt : TermTrie) : (encTermTrie tt).isGround := by
  induction tt with
  | nil => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | node e rk l r ihl ihr =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact encTermEntry_isGround e
    · exact encUNat_isGround rk
    · exact ihl
    · exact ihr

def encKnownEntry : KnownEntry → MgTerm
  | .absent => mkApp "ke.absent" []
  | .known p => mkApp "ke.known" [encTm p]

theorem evalTerm_encKnownEntry (e : KnownEntry) :
    evalTerm mgEvalCon (encKnownEntry e) = some (.knownEntry e) := by
  cases e with
  | absent => simp only [encKnownEntry, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | known p =>
    simp only [encKnownEntry, evalTerm_mkApp, List.map, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encKnownEntry_isGround (e : KnownEntry) : (encKnownEntry e).isGround := by
  cases e with
  | absent => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | known p =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encTm_isGround p)

def encKnownAuth : KnownAuth → MgTerm
  | .axiom_ => mkApp "ka.axiom" []
  | .hole => mkApp "ka.hole" []
  | .thm => mkApp "ka.thm" []

theorem evalTerm_encKnownAuth (a : KnownAuth) :
    evalTerm mgEvalCon (encKnownAuth a) = some (.knownAuth a) := by
  cases a <;> simp only [encKnownAuth, evalTerm_mkApp, List.map, sequenceOption_nil] <;> rfl

theorem encKnownAuth_isGround (a : KnownAuth) : (encKnownAuth a).isGround := by
  cases a <;> exact isGround_mkApp.mpr (by intro _ h; cases h)

def encNameSet : NameSet → MgTerm
  | .nil => mkApp "ns.nil" []
  | .node b l r => mkApp "ns.node" [encMBool b, encNameSet l, encNameSet r]

theorem evalTerm_encNameSet (s : NameSet) :
    evalTerm mgEvalCon (encNameSet s) = some (.nameSet s) := by
  induction s with
  | nil => simp only [encNameSet, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | node b l r ihl ihr =>
    simp only [encNameSet, evalTerm_mkApp, List.map, evalTerm_encMBool, ihl, ihr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encNameSet_isGround (s : NameSet) : (encNameSet s).isGround := by
  induction s with
  | nil => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | node b l r ihl ihr =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact encMBool_isGround b
    · exact ihl
    · exact ihr

def encDeps (d : Deps) : MgTerm :=
  mkApp "deps" [encNameSet d.axioms, encNameSet d.holes]

theorem evalTerm_encDeps (d : Deps) : evalTerm mgEvalCon (encDeps d) = some (.deps d) := by
  cases d with
  | mk axs hs =>
    simp only [encDeps, evalTerm_mkApp, List.map, evalTerm_encNameSet,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encDeps_isGround (d : Deps) : (encDeps d).isGround := by
  refine isGround_mkApp.mpr ?_
  intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact encNameSet_isGround d.axioms
  · exact encNameSet_isGround d.holes

def encKnownTrieMeta : KnownTrieMeta → MgTerm
  | .nil => mkApp "kt.nil" []
  | .node e auth d l r =>
      mkApp "kt.node" [encKnownEntry e, encKnownAuth auth, encDeps d,
        encKnownTrieMeta l, encKnownTrieMeta r]

theorem evalTerm_encKnownTrieMeta (kt : KnownTrieMeta) :
    evalTerm mgEvalCon (encKnownTrieMeta kt) = some (.knownTrie kt) := by
  induction kt with
  | nil => simp only [encKnownTrieMeta, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | node e auth d l r ihl ihr =>
    simp only [encKnownTrieMeta, evalTerm_mkApp, List.map, evalTerm_encKnownEntry,
      evalTerm_encKnownAuth, evalTerm_encDeps, ihl, ihr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encKnownTrieMeta_isGround (kt : KnownTrieMeta) : (encKnownTrieMeta kt).isGround := by
  induction kt with
  | nil => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | node e auth d l r ihl ihr =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact encKnownEntry_isGround e
    · exact encKnownAuth_isGround auth
    · exact encDeps_isGround d
    · exact ihl
    · exact ihr

def encSelEntry : SelEntry → MgTerm
  | .absent => mkApp "se.absent" []
  | .param a => mkApp "se.param" [encTp a]
  | .known p => mkApp "se.known" [encTm p]

theorem evalTerm_encSelEntry (e : SelEntry) :
    evalTerm mgEvalCon (encSelEntry e) = some (.selEntry e) := by
  cases e with
  | absent => simp only [encSelEntry, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | param a =>
    simp only [encSelEntry, evalTerm_mkApp, List.map, evalTerm_encTp,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  | known p =>
    simp only [encSelEntry, evalTerm_mkApp, List.map, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encSelEntry_isGround (e : SelEntry) : (encSelEntry e).isGround := by
  cases e with
  | absent => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | param a =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encTp_isGround a)
  | known p =>
    exact isGround_mkApp.mpr (by intro x h; simp only [List.mem_singleton] at h; exact h ▸ encTm_isGround p)

def encSelTrie : SelTrie → MgTerm
  | .nil => mkApp "st.nil" []
  | .node e l r => mkApp "st.node" [encSelEntry e, encSelTrie l, encSelTrie r]

theorem evalTerm_encSelTrie (st : SelTrie) :
    evalTerm mgEvalCon (encSelTrie st) = some (.selTrie st) := by
  induction st with
  | nil => simp only [encSelTrie, evalTerm_mkApp, List.map, sequenceOption_nil]; rfl
  | node e l r ihl ihr =>
    simp only [encSelTrie, evalTerm_mkApp, List.map, evalTerm_encSelEntry, ihl, ihr,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encSelTrie_isGround (st : SelTrie) : (encSelTrie st).isGround := by
  induction st with
  | nil => exact isGround_mkApp.mpr (by intro _ h; cases h)
  | node e l r ihl ihr =>
    refine isGround_mkApp.mpr ?_
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact encSelEntry_isGround e
    · exact ihl
    · exact ihr

def encTermEnv (te : TermEnv) : MgTerm :=
  mkApp "tenv" [encPrims te.ps, encTermTrie te.tt]

theorem evalTerm_encTermEnv (te : TermEnv) :
    evalTerm mgEvalCon (encTermEnv te) = some (.termEnv te) := by
  cases te with
  | mk ps tt =>
    simp only [encTermEnv, evalTerm_mkApp, List.map, evalTerm_encPrims, evalTerm_encTermTrie,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encTermEnv_isGround (te : TermEnv) : (encTermEnv te).isGround := by
  refine isGround_mkApp.mpr ?_
  intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact encPrims_isGround te.ps
  · exact encTermTrie_isGround te.tt

def encIdxThy (T : FullIdxThy) : MgTerm :=
  mkApp "thy.idx"
    [encTermEnv T.te, encNames T.rs, encUNat T.nseq,
      encKnownTrieMeta T.kt, encSelTrie T.sp, encSelTrie T.sk]

theorem evalTerm_encIdxThy (T : FullIdxThy) :
    evalTerm mgEvalCon (encIdxThy T) = some (.thy (.idx T)) := by
  cases T with
  | mk te rs nseq kt sp sk =>
    simp only [encIdxThy, evalTerm_mkApp, List.map, evalTerm_encTermEnv, evalTerm_encNames,
      evalTerm_encUNat, evalTerm_encKnownTrieMeta, evalTerm_encSelTrie,
      sequenceOption_cons_some, sequenceOption_nil]; rfl

theorem encIdxThy_isGround (T : FullIdxThy) : (encIdxThy T).isGround := by
  refine isGround_mkApp.mpr ?_
  intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact encTermEnv_isGround T.te
  · exact encNames_isGround T.rs
  · exact encUNat_isGround T.nseq
  · exact encKnownTrieMeta_isGround T.kt
  · exact encSelTrie_isGround T.sp
  · exact encSelTrie_isGround T.sk

/-! ## Section 3: Direct `#module_file` Bridges to `ThmCheckLazy`, `ThmCheckIdx`, `Checks`, and `SearchFullAdmitStep` -/

/-- Any `#module_file` derivation of `thm.check.lazy` on an indexed theory `T` yields
`ThmCheckLazy T.te T.kt.erase p e` (for ANY host relation `Rel`). -/
theorem mg_derives_thmCheckLazy {Rel : Set MgAtom} {T : FullIdxThy} {p : Tm} {e : Pf}
    (h : Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm p, encPf e]) (mkApp "yes" [])) :
    ThmCheckLazy T.te T.kt.erase p e := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encTm p, encPf e]) =
      some [.thy (.idx T), .tm p, .pf e] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encTm, evalTerm_encPf,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hspec := hcs _ hseq (.idx T) p e rfl
  exact hspec.2.toThmCheckLazy

/-- Any `#module_file` derivation of `thm.check` on an indexed theory `T` yields
`ThmCheckIdx T.te T.kt.erase p e` (for ANY host relation `Rel`). -/
theorem mg_derives_thmCheck {Rel : Set MgAtom} {T : FullIdxThy} {p : Tm} {e : Pf}
    (h : Derives mgRule Rel
      (mkApp "thm.check" [encIdxThy T, encTm p, encPf e]) (mkApp "yes" [])) :
    ThmCheckIdx T.te T.kt.erase p e := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encTm p, encPf e]) =
      some [.thy (.idx T), .tm p, .pf e] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encTm, evalTerm_encPf,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hspec := hcs _ hseq (.idx T) p e rfl
  exact thmCheckThy_idx_to_idx hspec.2

/-- Any `#module_file` derivation of `tm.reaches.tt` yields `IndexedReachabilityGuard.Checks`,
reusing w10's `negative_excludes_reach`, `checked_realization_acyclic`, and `positive_has_path`. -/
theorem mg_derives_reachesTT {Rel : Set MgAtom} {tt : TermTrie} {n : Name} {b : Tm} {r : MBool}
    (h : Derives mgRule Rel
      (mkApp "tm.reaches.tt" [encTermTrie tt, encName n, encTm b]) (encMBool r)) :
    IndexedReachabilityGuard.Checks tt n b r := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encTermTrie tt, encName n, encTm b]) =
      some [.termTrie tt, .name n, .tm b] := by
    simp only [List.map, evalTerm_encTermTrie, evalTerm_encName, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r', hr', hchk⟩ := hcs _ hseq tt n b rfl
  rw [evalTerm_encMBool] at hr'
  cases hr'
  exact hchk

/-- Directly connects `#module_file` `tm.reaches.tt ~> bool.f` to `¬ DefReachesTm` and preservation
of `DefAcyclic` via `IndexedReachabilityGuard.checked_realization_acyclic`. -/
theorem mg_derives_reachesTT_false_acyclic {Rel : Set MgAtom} {tt : TermTrie} {n : Name}
    {a : Tp} {b : Tm} {rk : UNat}
    (hacyc : DefAcyclic tt)
    (h : Derives mgRule Rel
      (mkApp "tm.reaches.tt" [encTermTrie tt, encName n, encTm b]) (encMBool .f)) :
    ¬ DefReachesTm tt n b ∧ DefAcyclic (ttPutFn tt n (.defn a b) rk) := by
  have hchk := mg_derives_reachesTT h
  exact ⟨IndexedReachabilityGuard.negative_excludes_reach hchk,
    IndexedReachabilityGuard.checked_realization_acyclic hacyc hchk a rk⟩

/-! ### 3.1 All 8 Indexed Theory Admission Heads → `SearchFullAdmitStep` -/

theorem mg_derives_selectParam_idx {Rel : Set MgAtom} {T T' : FullIdxThy} {n : Name} {a : Tp}
    (h : Derives mgRule Rel
      (mkApp "thy.select-param" [encIdxThy T, encName n, encTp a]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encName n, encTp a]) =
      some [.thy (.idx T), .name n, .tp a] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTp,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n a rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

theorem mg_derives_selectKnown_idx {Rel : Set MgAtom} {T T' : FullIdxThy} {n : Name} {p : Tm}
    (h : Derives mgRule Rel
      (mkApp "thy.select-known" [encIdxThy T, encName n, encTm p]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encName n, encTm p]) =
      some [.thy (.idx T), .name n, .tm p] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n p rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

theorem mg_derives_admitParam_idx {Rel : Set MgAtom} {T T' : FullIdxThy} {n : Name} {a : Tp}
    (h : Derives mgRule Rel
      (mkApp "thy.admit-param" [encIdxThy T, encName n, encTp a]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encName n, encTp a]) =
      some [.thy (.idx T), .name n, .tp a] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTp,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n a rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

theorem mg_derives_admitDef_idx {Rel : Set MgAtom} {T T' : FullIdxThy}
    {n : Name} {a : Tp} {b : Tm}
    (h : Derives mgRule Rel
      (mkApp "thy.admit-def" [encIdxThy T, encName n, encTp a, encTm b]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon)
        [encIdxThy T, encName n, encTp a, encTm b]) =
      some [.thy (.idx T), .name n, .tp a, .tm b] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTp, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n a b rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

theorem mg_derives_admitAxiom_idx {Rel : Set MgAtom} {T T' : FullIdxThy} {n : Name} {p : Tm}
    (h : Derives mgRule Rel
      (mkApp "thy.admit-axiom" [encIdxThy T, encName n, encTm p]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encName n, encTm p]) =
      some [.thy (.idx T), .name n, .tm p] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n p rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

theorem mg_derives_admitHole_idx {Rel : Set MgAtom} {T T' : FullIdxThy} {n : Name} {p : Tm}
    (h : Derives mgRule Rel
      (mkApp "thy.admit-hole" [encIdxThy T, encName n, encTm p]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encName n, encTm p]) =
      some [.thy (.idx T), .name n, .tm p] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n p rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

theorem mg_derives_fillHole_idx {Rel : Set MgAtom} {T T' : FullIdxThy} {n : Name} {e : Pf}
    (h : Derives mgRule Rel
      (mkApp "thy.fill-hole" [encIdxThy T, encName n, encPf e]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon) [encIdxThy T, encName n, encPf e]) =
      some [.thy (.idx T), .name n, .pf e] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encPf,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n e rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

theorem mg_derives_admitThm_idx {Rel : Set MgAtom} {T T' : FullIdxThy}
    {n : Name} {p : Tm} {e : Pf}
    (h : Derives mgRule Rel
      (mkApp "thy.admit-thm" [encIdxThy T, encName n, encTm p, encPf e]) (encIdxThy T')) :
    SearchFullAdmitStep T T' := by
  have hcs := mg_derives_sound h
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon)
        [encIdxThy T, encName n, encTm p, encPf e]) =
      some [.thy (.idx T), .name n, .tm p, .pf e] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTm, evalTerm_encPf,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) n p e rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  exact hstep.toSearch

/-- Multi-step indexed theory construction executed directly through the literal `#module_file`-loaded
`MegalodonKernel.module` rules (`Derives mgRule Rel`). -/
inductive SourceReachableThy (Rel : Set MgAtom) (ps : Prims) (rs : Names) : FullIdxThy → Prop
  | empty : SourceReachableThy Rel ps rs (FullIdxThy.empty ps rs)
  | selectParam {T T' : FullIdxThy} {n : Name} {a : Tp} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.select-param" [encIdxThy T, encName n, encTp a]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'
  | selectKnown {T T' : FullIdxThy} {n : Name} {p : Tm} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.select-known" [encIdxThy T, encName n, encTm p]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'
  | admitParam {T T' : FullIdxThy} {n : Name} {a : Tp} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.admit-param" [encIdxThy T, encName n, encTp a]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'
  | admitDef {T T' : FullIdxThy} {n : Name} {a : Tp} {b : Tm} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.admit-def" [encIdxThy T, encName n, encTp a, encTm b]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'
  | admitAxiom {T T' : FullIdxThy} {n : Name} {p : Tm} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.admit-axiom" [encIdxThy T, encName n, encTm p]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'
  | admitHole {T T' : FullIdxThy} {n : Name} {p : Tm} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.admit-hole" [encIdxThy T, encName n, encTm p]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'
  | fillHole {T T' : FullIdxThy} {n : Name} {e : Pf} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.fill-hole" [encIdxThy T, encName n, encPf e]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'
  | admitThm {T T' : FullIdxThy} {n : Name} {p : Tm} {e : Pf} :
      SourceReachableThy Rel ps rs T →
      Derives mgRule Rel
        (mkApp "thy.admit-thm" [encIdxThy T, encName n, encTm p, encPf e]) (encIdxThy T') →
      SourceReachableThy Rel ps rs T'

theorem SourceReachableThy.toSearch {Rel : Set MgAtom} {ps : Prims} {rs : Names} {T : FullIdxThy}
    (h : SourceReachableThy Rel ps rs T) : SearchFullReachableThy ps rs T := by
  induction h with
  | empty => exact .empty
  | selectParam _ hd ih => exact .step ih (mg_derives_selectParam_idx hd)
  | selectKnown _ hd ih => exact .step ih (mg_derives_selectKnown_idx hd)
  | admitParam _ hd ih => exact .step ih (mg_derives_admitParam_idx hd)
  | admitDef _ hd ih => exact .step ih (mg_derives_admitDef_idx hd)
  | admitAxiom _ hd ih => exact .step ih (mg_derives_admitAxiom_idx hd)
  | admitHole _ hd ih => exact .step ih (mg_derives_admitHole_idx hd)
  | fillHole _ hd ih => exact .step ih (mg_derives_fillHole_idx hd)
  | admitThm _ hd ih => exact .step ih (mg_derives_admitThm_idx hd)

/-! ## Section 4: End-to-End Semantic Soundness & Consistency Directly from `#module_file` -/

/-- **End-to-End Semantic Soundness (`thm.check.lazy`) directly from `#module_file`**:
every proposition accepted by the literal `MegalodonKernel.module` rule `"thm.check.lazy"` in a
`#module_file`-admitted theory holds in every standard HOL model where admitted axioms and open
holes hold (for ANY host relation `Rel`). -/
theorem mg_source_semantic_soundness {Rel : Set MgAtom} {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : SourceReachableThy Rel ps rs T)
    (I : EnvInterpretation.{w} T.te) {p : Tm} {e : Pf}
    (hder : Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm p, encPf e]) (mkApp "yes" [])) :
    let hlazy := mg_derives_thmCheckLazy hder
    let hinv := fullReachableThy_invariants hps hreach.toSearch.toFullReachableThy
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      PropHolds T.te hinv.1 M p hlazy.1 hlazy.2.2.1 :=
  search_kernel_semantic_soundness hps hreach.toSearch I (mg_derives_thmCheckLazy hder)

/-- **End-to-End Semantic Soundness (`thm.check` reference checker) directly from `#module_file`**. -/
theorem mg_source_semantic_soundness_ref {Rel : Set MgAtom} {ps : Prims} {rs : Names}
    {T : FullIdxThy} (hps : PrimsClosed ps) (hreach : SourceReachableThy Rel ps rs T)
    (I : EnvInterpretation.{w} T.te) {p : Tm} {e : Pf}
    (hder : Derives mgRule Rel
      (mkApp "thm.check" [encIdxThy T, encTm p, encPf e]) (mkApp "yes" [])) :
    let hidx := mg_derives_thmCheck hder
    let hinv := fullReachableThy_invariants hps hreach.toSearch.toFullReachableThy
    let M := buildModel hinv.1 hinv.2.2.1 I
    AxiomsAndOpenHolesHold T.te hinv.1 M T.kt →
      PropHolds T.te hinv.1 M p hidx.1 hidx.2.2.1 :=
  search_kernel_semantic_soundness_idx hps hreach.toSearch I (mg_derives_thmCheck hder)

/-- **End-to-End Consistency (`thm.check.lazy`) directly from `#module_file`**:
in any `#module_file`-admitted theory over a closed primitive table with no admitted axioms or
open holes, no proof of `falseStmt = ∀ p : prop, p` is accepted (for any host `Rel`). -/
theorem mg_source_not_provable_falsity {Rel : Set MgAtom} {ps : Prims} {rs : Names}
    {T : FullIdxThy} (hps : PrimsClosed ps) (hreach : SourceReachableThy Rel ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) := by
  rintro ⟨e, hder⟩
  exact search_kernel_not_provable_falsity hps hreach.toSearch hnone
    ⟨e, mg_derives_thmCheckLazy hder⟩

/-- **End-to-End Consistency (`thm.check`) directly from `#module_file`**. -/
theorem mg_source_not_provable_falsity_ref {Rel : Set MgAtom} {ps : Prims} {rs : Names}
    {T : FullIdxThy} (hps : PrimsClosed ps) (hreach : SourceReachableThy Rel ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) := by
  rintro ⟨e, hder⟩
  exact search_kernel_not_provable_falsity_idx hps hreach.toSearch hnone
    ⟨e, mg_derives_thmCheck hder⟩

/-- **Disciplined T1 Terminal-Run Consistency directly from `#module_file`**:
no disciplined terminal run of `reading mgRule` (from ANY ground seed `C₀` and ground host
relation `Rel`) can produce `valueRow ("thm.check.lazy" T falseStmt e) "yes"`. -/
theorem mg_terminal_run_not_provable_falsity (discipline : Discipline) (timing : AskTiming)
    {Rel : Finset MgAtom} {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : SourceReachableThy ↑Rel ps rs T)
    (hnone : NoAxiomsOrOpenHoles T.kt)
    {C₀ : MgTerm} (ground : C₀.isGround) (relGround : ∀ a ∈ Rel, a.isGround)
    {after : Finset MgTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading mgRule)) (seed C₀ Rel) after)
    (terminal : TerminalWith discipline timing (reading mgRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading mgRule) after) :
    ¬ ∃ e : Pf, valueRow (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e])
      (mkApp "yes" []) ∈ after := by
  rintro ⟨e, hIn⟩
  have hcs := mg_terminal_run_sound discipline timing ground relGround run terminal uniquePolicy hIn
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon)
        [encIdxThy T, encTm falseStmt, encPf e]) =
      some [.thy (.idx T), .tm falseStmt, .pf e] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encTm, evalTerm_encPf,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  have hspec := hcs _ hseq (.idx T) falseStmt e rfl
  exact search_kernel_not_provable_falsity hps hreach.toSearch hnone ⟨e, hspec.2.toThmCheckLazy⟩

/-! ### 4.1 Closed-Profile Consistency Corollaries Directly from `#module_file` (Zero Undischarged `PrimsClosed`) -/

theorem mg_source_egal_not_provable_falsity {Rel : Set MgAtom} {rs : Names} {T : FullIdxThy}
    (hreach : SourceReachableThy Rel egalPrims rs T) (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) :=
  mg_source_not_provable_falsity primsClosed_egal hreach hnone

theorem mg_source_egalWithEps_not_provable_falsity {Rel : Set MgAtom} {rs : Names} {T : FullIdxThy}
    (hreach : SourceReachableThy Rel egalWithEpsPrims rs T) (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) :=
  mg_source_not_provable_falsity primsClosed_egalWithEps hreach hnone

theorem mg_source_hf_not_provable_falsity {Rel : Set MgAtom} {rs : Names} {T : FullIdxThy}
    (hreach : SourceReachableThy Rel hfPrims rs T) (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) :=
  mg_source_not_provable_falsity primsClosed_hf hreach hnone

theorem mg_source_mizar_not_provable_falsity {Rel : Set MgAtom} {rs : Names} {T : FullIdxThy}
    (hreach : SourceReachableThy Rel mizarPrims rs T) (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) :=
  mg_source_not_provable_falsity primsClosed_mizar hreach hnone

theorem mg_source_hoas_not_provable_falsity {Rel : Set MgAtom} {rs : Names} {T : FullIdxThy}
    (hreach : SourceReachableThy Rel hoasPrims rs T) (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) :=
  mg_source_not_provable_falsity primsClosed_hoas hreach hnone

theorem mg_source_setmm_not_provable_falsity {Rel : Set MgAtom} {rs : Names} {T : FullIdxThy}
    (hreach : SourceReachableThy Rel setmmPrims rs T) (hnone : NoAxiomsOrOpenHoles T.kt) :
    ¬ ∃ e : Pf, Derives mgRule Rel
      (mkApp "thm.check.lazy" [encIdxThy T, encTm falseStmt, encPf e]) (mkApp "yes" []) :=
  mg_source_not_provable_falsity primsClosed_setmm hreach hnone

/-! ## Section 5: Positive & Negative Controls Directly on Literal `#module_file` -/

private def mkSubst (f : ℕ → MgTerm) : MgSubst := f

private theorem applyTerm_mkSubst_var (f : ℕ → MgTerm) (n : ℕ) :
    mkSubst f n = f n := rfl

private theorem mgRule_eq_0 : mgRule (mgIdx 0) =
    { lhs := mkApp "nat.cmp" [mkApp "nat.z" [], mkApp "nat.z" []]
      premises := []
      rhs := mkApp "cmp.eq" [] } := rfl

private theorem mgRule_eq_4 : mgRule (mgIdx 4) =
    { lhs := mkApp "nat.eq" [.var 0, .var 1]
      premises := [.call (mkApp "nat.cmp" [.var 0, .var 1]) (mkApp "cmp.eq" [])]
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_15 : mgRule (mgIdx 15) =
    { lhs := mkApp "bool.and" [mkApp "bool.t" [], .var 0]
      premises := []
      rhs := .var 0 } := rfl

private theorem mgRule_eq_25 : mgRule (mgIdx 25) =
    { lhs := mkApp "name.eq" [mkApp "nm.nil" [], mkApp "nm.nil" []]
      premises := []
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_60 : mgRule (mgIdx 60) =
    { lhs := mkApp "tp.plain" [.var 0, mkApp "Tp.prop" []]
      premises := []
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_81 : mgRule (mgIdx 81) =
    { lhs := mkApp "tp.eq" [mkApp "Tp.prop" [], mkApp "Tp.prop" []]
      premises := []
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_85 : mgRule (mgIdx 85) =
    { lhs := mkApp "tps.nth" [mkApp "tps.cons" [.var 0, .var 1], mkApp "nat.z" []]
      premises := []
      rhs := .var 0 } := rfl

private theorem mgRule_eq_209 : mgRule (mgIdx 209) =
    { lhs := mkApp "tm.prot" [mkApp "Tm.db" [.var 0]]
      premises := []
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_214 : mgRule (mgIdx 214) =
    { lhs := mkApp "tm.prot" [mkApp "Tm.imp" [.var 0, .var 1]]
      premises :=
        [.call (mkApp "tm.prot" [.var 0]) (.var 2),
         .call (mkApp "tm.prot" [.var 1]) (.var 3),
         .call (mkApp "bool.and" [.var 2, .var 3]) (.var 4)]
      rhs := .var 4 } := rfl

private theorem mgRule_eq_215 : mgRule (mgIdx 215) =
    { lhs := mkApp "tm.prot" [mkApp "Tm.all" [.var 0, .var 1]]
      premises := [.call (mkApp "tm.prot" [.var 1]) (.var 2)]
      rhs := .var 2 } := rfl

private theorem mgRule_eq_219 : mgRule (mgIdx 219) =
    { lhs := mkApp "reach.bool" [mkApp "reach.hit" []]
      premises := []
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_241 : mgRule (mgIdx 241) =
    { lhs := mkApp "tm.reaches.tt" [.var 0, .var 1, .var 2]
      premises :=
        [.call (mkApp "tm.reaches.tt.go" [.var 0, .var 1, mkApp "ns.nil" [], .var 2]) (.var 3),
         .call (mkApp "reach.bool" [.var 3]) (.var 4)]
      rhs := .var 4 } := rfl

private theorem mgRule_eq_244 : mgRule (mgIdx 244) =
    { lhs := mkApp "tm.reaches.tt.go" [.var 0, .var 1, .var 2, mkApp "Tm.named" [.var 3]]
      premises :=
        [.call (mkApp "name.eq" [.var 1, .var 3]) (.var 4),
         .call (mkApp "tm.reaches.tt.nm" [.var 0, .var 1, .var 2, .var 3, .var 4]) (.var 5)]
      rhs := .var 5 } := rfl

private theorem mgRule_eq_254 : mgRule (mgIdx 254) =
    { lhs := mkApp "tm.reaches.tt.nm" [.var 0, .var 1, .var 2, .var 3, mkApp "bool.t" []]
      premises := []
      rhs := mkApp "reach.hit" [] } := rfl

private theorem mgRule_eq_272 : mgRule (mgIdx 272) =
    { lhs := mkApp "tm.eq" [mkApp "Tm.db" [.var 0], mkApp "Tm.db" [.var 1]]
      premises := [.call (mkApp "nat.eq" [.var 0, .var 1]) (.var 2)]
      rhs := .var 2 } := rfl

private theorem mgRule_eq_277 : mgRule (mgIdx 277) =
    { lhs := mkApp "tm.eq" [mkApp "Tm.imp" [.var 0, .var 1], mkApp "Tm.imp" [.var 2, .var 3]]
      premises :=
        [.call (mkApp "tm.eq" [.var 0, .var 2]) (.var 4),
         .call (mkApp "tm.eq" [.var 1, .var 3]) (.var 5),
         .call (mkApp "bool.and" [.var 4, .var 5]) (.var 6)]
      rhs := .var 6 } := rfl

private theorem mgRule_eq_278 : mgRule (mgIdx 278) =
    { lhs := mkApp "tm.eq" [mkApp "Tm.all" [.var 0, .var 1], mkApp "Tm.all" [.var 2, .var 3]]
      premises :=
        [.call (mkApp "tp.eq" [.var 0, .var 2]) (.var 4),
         .call (mkApp "tm.eq" [.var 1, .var 3]) (.var 5),
         .call (mkApp "bool.and" [.var 4, .var 5]) (.var 6)]
      rhs := .var 6 } := rfl

private theorem mgRule_eq_390 : mgRule (mgIdx 390) =
    { lhs := mkApp "tms.nth" [mkApp "tms.cons" [.var 0, .var 1], mkApp "nat.z" []]
      premises := []
      rhs := .var 0 } := rfl

private theorem mgRule_eq_392 : mgRule (mgIdx 392) =
    { lhs := mkApp "tms.shift1" [mkApp "tms.nil" []]
      premises := []
      rhs := mkApp "tms.nil" [] } := rfl

private theorem mgRule_eq_402 : mgRule (mgIdx 402) =
    { lhs := mkApp "pf.prot" [mkApp "Pf.hyp" [.var 0]]
      premises := []
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_406 : mgRule (mgIdx 406) =
    { lhs := mkApp "pf.prot" [mkApp "Pf.proofLam" [.var 0, .var 1]]
      premises :=
        [.call (mkApp "tm.prot" [.var 0]) (.var 2),
         .call (mkApp "pf.prot" [.var 1]) (.var 3),
         .call (mkApp "bool.and" [.var 2, .var 3]) (.var 4)]
      rhs := .var 4 } := rfl

private theorem mgRule_eq_407 : mgRule (mgIdx 407) =
    { lhs := mkApp "pf.prot" [mkApp "Pf.termLam" [.var 0, .var 1]]
      premises := [.call (mkApp "pf.prot" [.var 1]) (.var 2)]
      rhs := .var 2 } := rfl

private theorem mgRule_eq_582 : mgRule (mgIdx 582) =
    { lhs := mkApp "tm.infer.env" [.var 0, .var 1, .var 2, mkApp "Tm.db" [.var 3]]
      premises := [.call (mkApp "tps.nth" [.var 2, .var 3]) (.var 4)]
      rhs := .var 4 } := rfl

private theorem mgRule_eq_589 : mgRule (mgIdx 589) =
    { lhs := mkApp "tm.infer.env" [.var 0, .var 1, .var 2, mkApp "Tm.imp" [.var 3, .var 4]]
      premises :=
        [.call (mkApp "tm.infer.env" [.var 0, .var 1, .var 2, .var 3]) (mkApp "Tp.prop" []),
         .call (mkApp "tm.infer.env" [.var 0, .var 1, .var 2, .var 4]) (mkApp "Tp.prop" [])]
      rhs := mkApp "Tp.prop" [] } := rfl

private theorem mgRule_eq_590 : mgRule (mgIdx 590) =
    { lhs := mkApp "tm.infer.env" [.var 0, .var 1, .var 2, mkApp "Tm.all" [.var 3, .var 4]]
      premises :=
        [.call (mkApp "tp.plain" [.var 1, .var 3]) (mkApp "bool.t" []),
         .call (mkApp "tm.infer.env" [.var 0, .var 1, mkApp "tps.cons" [.var 3, .var 2], .var 4])
           (mkApp "Tp.prop" [])]
      rhs := mkApp "Tp.prop" [] } := rfl

private theorem mgRule_eq_598 : mgRule (mgIdx 598) =
    { lhs := mkApp "tm.isprop.env" [.var 0, .var 1, .var 2, mkApp "Tm.all" [.var 3, .var 4]]
      premises :=
        [.call (mkApp "tm.infer.env" [.var 0, .var 1, .var 2, mkApp "Tm.all" [.var 3, .var 4]])
          (mkApp "Tp.prop" [])]
      rhs := mkApp "yes" [] } := rfl

private theorem mgRule_eq_654 : mgRule (mgIdx 654) =
    { lhs := mkApp "conv.lazy" [.var 0, .var 1, .var 2]
      premises :=
        [.call (mkApp "tm.eq" [.var 1, .var 2]) (.var 3),
         .call (mkApp "conv.lazy.ne" [.var 0, .var 3, .var 1, .var 2]) (.var 4)]
      rhs := .var 4 } := rfl

private theorem mgRule_eq_655 : mgRule (mgIdx 655) =
    { lhs := mkApp "conv.lazy.ne" [.var 0, mkApp "bool.t" [], .var 1, .var 2]
      premises := []
      rhs := mkApp "bool.t" [] } := rfl

private theorem mgRule_eq_744 : mgRule (mgIdx 744) =
    { lhs := mkApp "pf.lazy"
        [mkApp "thy.idx" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5],
         mkApp "ctx" [.var 6, .var 7, .var 8],
         mkApp "Pf.hyp" [.var 9]]
      premises := [.call (mkApp "tms.nth" [.var 8, .var 9]) (.var 10)]
      rhs := .var 10 } := rfl

private theorem mgRule_eq_748 : mgRule (mgIdx 748) =
    { lhs := mkApp "pf.lazy"
        [.var 0, mkApp "ctx" [.var 1, .var 2, .var 3], mkApp "Pf.termLam" [.var 4, .var 5]]
      premises :=
        [.call (mkApp "tp.plain" [.var 1, .var 4]) (mkApp "bool.t" []),
         .call (mkApp "tms.shift1" [.var 3]) (.var 6),
         .call (mkApp "pf.lazy" [.var 0, mkApp "ctx" [.var 1, mkApp "tps.cons" [.var 4, .var 2], .var 6], .var 5])
           (.var 7)]
      rhs := mkApp "Tm.all" [.var 4, .var 7] } := rfl

private theorem mgRule_eq_749 : mgRule (mgIdx 749) =
    { lhs := mkApp "pf.lazy"
        [mkApp "thy.idx" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5],
         mkApp "ctx" [.var 6, .var 7, .var 8],
         mkApp "Pf.proofLam" [.var 9, .var 10]]
      premises :=
        [.call (mkApp "tm.infer.env" [.var 0, .var 6, .var 7, .var 9]) (mkApp "Tp.prop" []),
         .call (mkApp "pf.lazy"
           [mkApp "thy.idx" [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5],
            mkApp "ctx" [.var 6, .var 7, mkApp "tms.cons" [.var 9, .var 8]], .var 10])
           (.var 11)]
      rhs := mkApp "Tm.imp" [.var 9, .var 11] } := rfl

private theorem mgRule_eq_753 : mgRule (mgIdx 753) =
    { lhs := mkApp "thm.check.lazy"
        [mkApp "thy.idx" [mkApp "tenv" [.var 0, .var 1], .var 2, .var 3, .var 4, .var 5, .var 6],
         .var 7, .var 8]
      premises :=
        [.call (mkApp "tm.prot" [.var 7]) (mkApp "bool.t" []),
         .call (mkApp "pf.prot" [.var 8]) (mkApp "bool.t" []),
         .call (mkApp "tm.isprop.env" [mkApp "tenv" [.var 0, .var 1], mkApp "nat.z" [], mkApp "tps.nil" [], .var 7])
           (mkApp "yes" []),
         .call (mkApp "pf.lazy"
           [mkApp "thy.idx" [mkApp "tenv" [.var 0, .var 1], .var 2, .var 3, .var 4, .var 5, .var 6],
            mkApp "ctx" [mkApp "nat.z" [], mkApp "tps.nil" [], mkApp "tms.nil" []], .var 8])
           (.var 9),
         .call (mkApp "conv.lazy" [.var 1, .var 9, .var 7]) (mkApp "bool.t" [])]
      rhs := mkApp "yes" [] } := rfl

/-- The proposition `∀ p : prop, p → p`. -/
def idProp : Tm := .all .prop (.imp (.db .z) (.db .z))

/-- The proof term `λ (p : prop). λ (h : p). h`. -/
def idProof : Pf := .termLam .prop (.proofLam (.db .z) (.hyp .z))

/-- **Positive Control 1 (Non-vacuity of `#module_file` `thm.check.lazy`)**:
directly constructs a literal multi-step `Derives mgRule Rel` proof showing that
`MegalodonKernel.module`'s `"thm.check.lazy"` accepts `∀ p : prop, p → p` in
`FullIdxThy.empty egalPrims .nil` (for any host `Rel`). -/
theorem mg_source_pos_thmCheckLazy_id {Rel : Set MgAtom} :
    Derives mgRule Rel
      (mkApp "thm.check.lazy"
        [encIdxThy (FullIdxThy.empty egalPrims .nil), encTm idProp, encPf idProof])
      (mkApp "yes" []) := by
  let z := encUNat .z
  let bt : MgTerm := mkApp "bool.t" []
  let prop := encTp .prop
  let db0 := encTm (.db .z)
  let imp0 := encTm (.imp (.db .z) (.db .z))
  let p := encTm idProp
  let e := encPf idProof
  let ps := encPrims egalPrims
  let tt := encTermTrie .nil
  let te := encTermEnv (FullIdxThy.empty egalPrims .nil).te
  let rs := encNames .nil
  let kt := encKnownTrieMeta .nil
  let st := encSelTrie .nil
  let Tenc := encIdxThy (FullIdxThy.empty egalPrims .nil)
  -- Subderivations
  have hAndTT : Derives mgRule Rel (mkApp "bool.and" [bt, bt]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 15) (mkSubst fun _ => bt)
      (by rw [mgRule_eq_15]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_15]; intro _ hm; cases hm)
    simpa [mgRule_eq_15, applyTerm_mkApp, applyTerm_mkSubst_var, bt] using h
  have hProtDb0 : Derives mgRule Rel (mkApp "tm.prot" [db0]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 209) (mkSubst fun _ => z)
      (by rw [mgRule_eq_209]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_209]; intro _ hm; cases hm)
    simpa [mgRule_eq_209, applyTerm_mkApp, applyTerm_mkSubst_var, db0, encTm, z, bt] using h
  have hProtImp : Derives mgRule Rel (mkApp "tm.prot" [imp0]) bt := by
    let θ := mkSubst fun | 0 => db0 | 1 => db0 | 2 => bt | 3 => bt | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 214) θ
      (by
        rw [mgRule_eq_214]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hProtDb0
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hProtDb0
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAndTT)
      (by rw [mgRule_eq_214]; intro _ hm; simp at hm)
    simpa [mgRule_eq_214, θ, applyTerm_mkApp, applyTerm_mkSubst_var, imp0, encTm, db0, bt] using h
  have hProtP : Derives mgRule Rel (mkApp "tm.prot" [p]) bt := by
    let θ := mkSubst fun | 0 => prop | 1 => imp0 | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 215) θ
      (by
        rw [mgRule_eq_215]; intro s t hm
        simp only [List.mem_singleton, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hProtImp)
      (by rw [mgRule_eq_215]; intro _ hm; simp at hm)
    simpa [mgRule_eq_215, θ, applyTerm_mkApp, applyTerm_mkSubst_var, p, idProp, encTm, prop, imp0, bt] using h
  have hProtHyp0 : Derives mgRule Rel (mkApp "pf.prot" [encPf (.hyp .z)]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 402) (mkSubst fun _ => z)
      (by rw [mgRule_eq_402]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_402]; intro _ hm; cases hm)
    simpa [mgRule_eq_402, applyTerm_mkApp, applyTerm_mkSubst_var, encPf, z, bt] using h
  have hProtPlam : Derives mgRule Rel (mkApp "pf.prot" [encPf (.proofLam (.db .z) (.hyp .z))]) bt := by
    let θ := mkSubst fun | 0 => db0 | 1 => encPf (.hyp .z) | 2 => bt | 3 => bt | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 406) θ
      (by
        rw [mgRule_eq_406]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hProtDb0
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hProtHyp0
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAndTT)
      (by rw [mgRule_eq_406]; intro _ hm; simp at hm)
    simpa [mgRule_eq_406, θ, applyTerm_mkApp, applyTerm_mkSubst_var, encPf, db0, bt] using h
  have hProtE : Derives mgRule Rel (mkApp "pf.prot" [e]) bt := by
    let θ := mkSubst fun | 0 => prop | 1 => encPf (.proofLam (.db .z) (.hyp .z)) | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 407) θ
      (by
        rw [mgRule_eq_407]; intro s t hm
        simp only [List.mem_singleton, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hProtPlam)
      (by rw [mgRule_eq_407]; intro _ hm; simp at hm)
    simpa [mgRule_eq_407, θ, applyTerm_mkApp, applyTerm_mkSubst_var, e, idProof, encPf, prop, bt] using h
  have hPlainProp : Derives mgRule Rel (mkApp "tp.plain" [z, prop]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 60) (mkSubst fun _ => z)
      (by rw [mgRule_eq_60]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_60]; intro _ hm; cases hm)
    simpa [mgRule_eq_60, applyTerm_mkApp, applyTerm_mkSubst_var, prop, encTp, z, bt] using h
  have hTpsNth : Derives mgRule Rel
      (mkApp "tps.nth" [mkApp "tps.cons" [prop, mkApp "tps.nil" []], z]) prop := by
    let θ := mkSubst fun | 0 => prop | _ => mkApp "tps.nil" []
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 85) θ
      (by rw [mgRule_eq_85]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_85]; intro _ hm; cases hm)
    simpa [mgRule_eq_85, θ, applyTerm_mkApp, applyTerm_mkSubst_var, z, encUNat] using h
  have hInfDb0 : Derives mgRule Rel
      (mkApp "tm.infer.env" [te, z, mkApp "tps.cons" [prop, mkApp "tps.nil" []], db0]) prop := by
    let θ := mkSubst fun
      | 0 => te | 1 => z | 2 => mkApp "tps.cons" [prop, mkApp "tps.nil" []]
      | 3 => z | _ => prop
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 582) θ
      (by
        rw [mgRule_eq_582]; intro s t hm
        simp only [List.mem_singleton, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTpsNth)
      (by rw [mgRule_eq_582]; intro _ hm; simp at hm)
    simpa [mgRule_eq_582, θ, applyTerm_mkApp, applyTerm_mkSubst_var, db0, encTm, z] using h
  have hInfImp : Derives mgRule Rel
      (mkApp "tm.infer.env" [te, z, mkApp "tps.cons" [prop, mkApp "tps.nil" []], imp0]) prop := by
    let θ := mkSubst fun
      | 0 => te | 1 => z | 2 => mkApp "tps.cons" [prop, mkApp "tps.nil" []]
      | 3 => db0 | _ => db0
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 589) θ
      (by
        rw [mgRule_eq_589]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, prop, encTp] using hInfDb0)
      (by rw [mgRule_eq_589]; intro _ hm; simp at hm)
    simpa [mgRule_eq_589, θ, applyTerm_mkApp, applyTerm_mkSubst_var, imp0, encTm, db0, prop, encTp] using h
  have hInfAll : Derives mgRule Rel
      (mkApp "tm.infer.env" [te, z, mkApp "tps.nil" [], p]) prop := by
    let θ := mkSubst fun
      | 0 => te | 1 => z | 2 => mkApp "tps.nil" [] | 3 => prop | _ => imp0
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 590) θ
      (by
        rw [mgRule_eq_590]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hPlainProp
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, prop, encTp] using hInfImp)
      (by rw [mgRule_eq_590]; intro _ hm; simp at hm)
    simpa [mgRule_eq_590, θ, applyTerm_mkApp, applyTerm_mkSubst_var, p, idProp, encTm, prop, encTp, imp0] using h
  have hIsPropP : Derives mgRule Rel
      (mkApp "tm.isprop.env" [te, z, mkApp "tps.nil" [], p]) (mkApp "yes" []) := by
    let θ := mkSubst fun
      | 0 => te | 1 => z | 2 => mkApp "tps.nil" [] | 3 => prop | _ => imp0
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 598) θ
      (by
        rw [mgRule_eq_598]; intro s t hm
        simp only [List.mem_singleton, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, p, idProp, encTm, prop, encTp, imp0] using hInfAll)
      (by rw [mgRule_eq_598]; intro _ hm; simp at hm)
    simpa [mgRule_eq_598, θ, applyTerm_mkApp, applyTerm_mkSubst_var, p, idProp, encTm, prop, imp0] using h
  have hShiftNil : Derives mgRule Rel (mkApp "tms.shift1" [mkApp "tms.nil" []]) (mkApp "tms.nil" []) := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 392) (mkSubst fun _ => z)
      (by rw [mgRule_eq_392]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_392]; intro _ hm; cases hm)
    simpa [mgRule_eq_392, applyTerm_mkApp, applyTerm_mkSubst_var] using h
  have hTmsNth : Derives mgRule Rel
      (mkApp "tms.nth" [mkApp "tms.cons" [db0, mkApp "tms.nil" []], z]) db0 := by
    let θ := mkSubst fun | 0 => db0 | _ => mkApp "tms.nil" []
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 390) θ
      (by rw [mgRule_eq_390]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_390]; intro _ hm; cases hm)
    simpa [mgRule_eq_390, θ, applyTerm_mkApp, applyTerm_mkSubst_var, z, encUNat] using h
  have hLazyHyp : Derives mgRule Rel
      (mkApp "pf.lazy"
        [Tenc,
         mkApp "ctx" [z, mkApp "tps.cons" [prop, mkApp "tps.nil" []],
           mkApp "tms.cons" [db0, mkApp "tms.nil" []]],
         encPf (.hyp .z)]) db0 := by
    let θ := mkSubst fun
      | 0 => te | 1 => rs | 2 => z | 3 => kt | 4 => st | 5 => st
      | 6 => z | 7 => mkApp "tps.cons" [prop, mkApp "tps.nil" []]
      | 8 => mkApp "tms.cons" [db0, mkApp "tms.nil" []] | 9 => z | _ => db0
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 744) θ
      (by
        rw [mgRule_eq_744]; intro s t hm
        simp only [List.mem_singleton, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTmsNth)
      (by rw [mgRule_eq_744]; intro _ hm; simp at hm)
    simpa [mgRule_eq_744, θ, applyTerm_mkApp, applyTerm_mkSubst_var, Tenc, encIdxThy, FullIdxThy.empty,
      te, rs, z, kt, st, encPf] using h
  have hLazyPlam : Derives mgRule Rel
      (mkApp "pf.lazy"
        [Tenc,
         mkApp "ctx" [z, mkApp "tps.cons" [prop, mkApp "tps.nil" []], mkApp "tms.nil" []],
         encPf (.proofLam (.db .z) (.hyp .z))]) imp0 := by
    let θ := mkSubst fun
      | 0 => te | 1 => rs | 2 => z | 3 => kt | 4 => st | 5 => st
      | 6 => z | 7 => mkApp "tps.cons" [prop, mkApp "tps.nil" []] | 8 => mkApp "tms.nil" []
      | 9 => db0 | 10 => encPf (.hyp .z) | _ => db0
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 749) θ
      (by
        rw [mgRule_eq_749]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, prop, encTp] using hInfDb0
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, Tenc, encIdxThy, FullIdxThy.empty,
            te, rs, z, kt, st] using hLazyHyp)
      (by rw [mgRule_eq_749]; intro _ hm; simp at hm)
    simpa [mgRule_eq_749, θ, applyTerm_mkApp, applyTerm_mkSubst_var, Tenc, encIdxThy, FullIdxThy.empty,
      te, rs, z, kt, st, encPf, imp0, encTm, db0] using h
  have hLazyE : Derives mgRule Rel
      (mkApp "pf.lazy"
        [Tenc, mkApp "ctx" [z, mkApp "tps.nil" [], mkApp "tms.nil" []], e]) p := by
    let θ := mkSubst fun
      | 0 => Tenc | 1 => z | 2 => mkApp "tps.nil" [] | 3 => mkApp "tms.nil" []
      | 4 => prop | 5 => encPf (.proofLam (.db .z) (.hyp .z))
      | 6 => mkApp "tms.nil" [] | _ => imp0
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 748) θ
      (by
        rw [mgRule_eq_748]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hPlainProp
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hShiftNil
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hLazyPlam)
      (by rw [mgRule_eq_748]; intro _ hm; simp at hm)
    simpa [mgRule_eq_748, θ, applyTerm_mkApp, applyTerm_mkSubst_var, e, idProof, encPf, p, idProp, encTm,
      prop, imp0] using h
  -- `conv.lazy tt p p ~> bool.t` via `tm.eq p p ~> bool.t` + `CONV-LAZY-EQ`
  have hCmpZZ : Derives mgRule Rel (mkApp "nat.cmp" [z, z]) (mkApp "cmp.eq" []) := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 0) (mkSubst fun _ => z)
      (by rw [mgRule_eq_0]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_0]; intro _ hm; cases hm)
    simpa [mgRule_eq_0, applyTerm_mkApp, applyTerm_mkSubst_var, z, encUNat] using h
  have hNatEqZZ : Derives mgRule Rel (mkApp "nat.eq" [z, z]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 4) (mkSubst fun _ => z)
      (by
        rw [mgRule_eq_4]; intro s t hm
        simp only [List.mem_singleton, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa [applyTerm_mkApp, applyTerm_mkSubst_var] using hCmpZZ)
      (by rw [mgRule_eq_4]; intro _ hm; simp at hm)
    simpa [mgRule_eq_4, applyTerm_mkApp, applyTerm_mkSubst_var, bt] using h
  have hTmEqDb0 : Derives mgRule Rel (mkApp "tm.eq" [db0, db0]) bt := by
    let θ := mkSubst fun | 0 => z | 1 => z | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 272) θ
      (by
        rw [mgRule_eq_272]; intro s t hm
        simp only [List.mem_singleton, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hNatEqZZ)
      (by rw [mgRule_eq_272]; intro _ hm; simp at hm)
    simpa [mgRule_eq_272, θ, applyTerm_mkApp, applyTerm_mkSubst_var, db0, encTm, z, bt] using h
  have hTmEqImp : Derives mgRule Rel (mkApp "tm.eq" [imp0, imp0]) bt := by
    let θ := mkSubst fun | 0 => db0 | 1 => db0 | 2 => db0 | 3 => db0 | 4 => bt | 5 => bt | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 277) θ
      (by
        rw [mgRule_eq_277]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTmEqDb0
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTmEqDb0
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAndTT)
      (by rw [mgRule_eq_277]; intro _ hm; simp at hm)
    simpa [mgRule_eq_277, θ, applyTerm_mkApp, applyTerm_mkSubst_var, imp0, encTm, db0, bt] using h
  have hTpEqProp : Derives mgRule Rel (mkApp "tp.eq" [prop, prop]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 81) (mkSubst fun _ => z)
      (by rw [mgRule_eq_81]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_81]; intro _ hm; cases hm)
    simpa [mgRule_eq_81, applyTerm_mkApp, applyTerm_mkSubst_var, prop, encTp, bt] using h
  have hTmEqP : Derives mgRule Rel (mkApp "tm.eq" [p, p]) bt := by
    let θ := mkSubst fun | 0 => prop | 1 => imp0 | 2 => prop | 3 => imp0 | 4 => bt | 5 => bt | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 278) θ
      (by
        rw [mgRule_eq_278]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTpEqProp
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTmEqImp
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hAndTT)
      (by rw [mgRule_eq_278]; intro _ hm; simp at hm)
    simpa [mgRule_eq_278, θ, applyTerm_mkApp, applyTerm_mkSubst_var, p, idProp, encTm, prop, imp0, bt] using h
  have hConvNe : Derives mgRule Rel (mkApp "conv.lazy.ne" [tt, bt, p, p]) bt := by
    let θ := mkSubst fun | 0 => tt | 1 => p | _ => p
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 655) θ
      (by rw [mgRule_eq_655]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_655]; intro _ hm; cases hm)
    simpa [mgRule_eq_655, θ, applyTerm_mkApp, applyTerm_mkSubst_var, bt] using h
  have hConvP : Derives mgRule Rel (mkApp "conv.lazy" [tt, p, p]) bt := by
    let θ := mkSubst fun | 0 => tt | 1 => p | 2 => p | 3 => bt | _ => bt
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 654) θ
      (by
        rw [mgRule_eq_654]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hTmEqP
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hConvNe)
      (by rw [mgRule_eq_654]; intro _ hm; simp at hm)
    simpa [mgRule_eq_654, θ, applyTerm_mkApp, applyTerm_mkSubst_var, bt] using h
  -- Final `THEOREM-LAZY` rule (#753)
  let θ := mkSubst fun
    | 0 => ps | 1 => tt | 2 => rs | 3 => z | 4 => kt | 5 => st | 6 => st
    | 7 => p | 8 => e | _ => p
  have hFinal := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 753) θ
    (by
      rw [mgRule_eq_753]; intro s t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, bt] using hProtP
      · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, bt] using hProtE
      · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, te, encTermEnv, FullIdxThy.empty, ps, tt, z, encUNat]
          using hIsPropP
      · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, Tenc, encIdxThy, encTermEnv, FullIdxThy.empty,
          ps, tt, rs, z, encUNat, kt, st] using hLazyE
      · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, bt] using hConvP)
    (by rw [mgRule_eq_753]; intro _ hm; simp at hm)
  simpa [mgRule_eq_753, θ, applyTerm_mkApp, applyTerm_mkSubst_var, Tenc, encIdxThy, encTermEnv, FullIdxThy.empty,
    ps, tt, rs, z, kt, st, p, e] using hFinal

/-- **Positive Control 2 (Direct cycle hit in `#module_file` `tm.reaches.tt`)**:
on target `.nil` and body `Tm.named .nil`, the literal `#module_file` rules derive
`tm.reaches.tt(tt, nm.nil, Tm.named nm.nil) ~> bool.t` for any trie `tt` and host `Rel`. -/
theorem mg_source_pos_reachesTT_self_hit {Rel : Set MgAtom} (tt : TermTrie) :
    Derives mgRule Rel
      (mkApp "tm.reaches.tt" [encTermTrie tt, encName .nil, encTm (.named .nil)])
      (encMBool .t) := by
  let tte := encTermTrie tt
  let nm := encName .nil
  let m := encTm (.named .nil)
  let nsnil : MgTerm := mkApp "ns.nil" []
  let bt : MgTerm := mkApp "bool.t" []
  let hit : MgTerm := mkApp "reach.hit" []
  have hNmEq : Derives mgRule Rel (mkApp "name.eq" [nm, nm]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 25) (mkSubst fun _ => nm)
      (by rw [mgRule_eq_25]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_25]; intro _ hm; cases hm)
    simpa [mgRule_eq_25, applyTerm_mkApp, applyTerm_mkSubst_var, nm, encName, bt] using h
  have hNmHit : Derives mgRule Rel (mkApp "tm.reaches.tt.nm" [tte, nm, nsnil, nm, bt]) hit := by
    let θ := mkSubst fun | 0 => tte | 1 => nm | 2 => nsnil | _ => nm
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 254) θ
      (by rw [mgRule_eq_254]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_254]; intro _ hm; cases hm)
    simpa [mgRule_eq_254, θ, applyTerm_mkApp, applyTerm_mkSubst_var, bt, hit] using h
  have hGo : Derives mgRule Rel (mkApp "tm.reaches.tt.go" [tte, nm, nsnil, m]) hit := by
    let θ := mkSubst fun | 0 => tte | 1 => nm | 2 => nsnil | 3 => nm | 4 => bt | _ => hit
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 244) θ
      (by
        rw [mgRule_eq_244]; intro s t hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hNmEq
        · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hNmHit)
      (by rw [mgRule_eq_244]; intro _ hm; simp at hm)
    simpa [mgRule_eq_244, θ, applyTerm_mkApp, applyTerm_mkSubst_var, m, encTm, nm, hit] using h
  have hBool : Derives mgRule Rel (mkApp "reach.bool" [hit]) bt := by
    have h := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 219) (mkSubst fun _ => nm)
      (by rw [mgRule_eq_219]; intro _ _ hm; cases hm)
      (by rw [mgRule_eq_219]; intro _ hm; cases hm)
    simpa [mgRule_eq_219, applyTerm_mkApp, applyTerm_mkSubst_var, hit, bt] using h
  let θ := mkSubst fun | 0 => tte | 1 => nm | 2 => m | 3 => hit | _ => bt
  have hTop := Derives.rule (Rel := Rel) (M := mgRule) (mgIdx 241) θ
    (by
      rw [mgRule_eq_241]; intro s t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Premise.call.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var, nsnil] using hGo
      · simpa [θ, applyTerm_mkApp, applyTerm_mkSubst_var] using hBool)
    (by rw [mgRule_eq_241]; intro _ hm; simp at hm)
  simpa [mgRule_eq_241, θ, applyTerm_mkApp, applyTerm_mkSubst_var, encMBool, bt] using hTop

/-- **Negative Control 1 (`falseStmt` unprovable in empty Egal theory via `#module_file`)**:
even with `Rel := Set.univ`, `thm.check.lazy` cannot accept `falseStmt = ∀ p : prop, p` in
`FullIdxThy.empty egalPrims .nil`. -/
theorem mg_source_neg_falsity_empty_egal :
    ¬ ∃ e : Pf, Derives mgRule Set.univ
      (mkApp "thm.check.lazy"
        [encIdxThy (FullIdxThy.empty egalPrims .nil), encTm falseStmt, encPf e])
      (mkApp "yes" []) := by
  apply mg_source_egal_not_provable_falsity .empty
  intro n p d
  constructor <;> (intro h; simp [FullIdxThy.empty, ktGetMetaFn] at h)

/-- **Negative Control 2 (Cyclic definition realization refused directly at `#module_file` level)**:
on the 2-definition cycle (`param X`, `def D := X`, candidate realization `X := D → False`),
`thy.admit-def` CANNOT derive any next theory `T'` via literal `#module_file` `Derives`,
**even when `Rel := Set.univ` accepts every `"identity"` query**, because the `#module_file`
`ADMIT-DEF-REALIZE-IDX` rule enforces `tm.reaches.tt ~> bool.f` and `negative_excludes_reach`
refutes it. -/
theorem mg_source_neg_cyclic_realize_refused :
    let nX : Name := .i .nil
    let nD : Name := .o (.o .nil)
    let tt : TermTrie :=
      ttPutFn (ttPutFn .nil nX (.param .prop) .z) nD (.defn .prop (.named nX)) (.s .z)
    let T : FullIdxThy :=
      { te := ⟨egalPrims, tt⟩, rs := .nil, nseq := .s (.s .z), kt := .nil, sp := .nil, sk := .nil }
    let body : Tm := .imp (.named nD) falseStmt
    ∀ T' : FullIdxThy,
      ¬ Derives mgRule Set.univ
        (mkApp "thy.admit-def" [encIdxThy T, encName nX, encTp .prop, encTm body])
        (encIdxThy T') := by
  intro nX nD tt T body T' hder
  have hcs := mg_derives_sound hder
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption (List.map (evalTerm mgEvalCon)
        [encIdxThy T, encName nX, encTp .prop, encTm body]) =
      some [.thy (.idx T), .name nX, .tp .prop, .tm body] := by
    simp only [List.map, evalTerm_encIdxThy, evalTerm_encName, evalTerm_encTp, evalTerm_encTm,
      sequenceOption_cons_some, sequenceOption_nil]; rfl
  obtain ⟨r, hr, hstep⟩ := hcs _ hseq (.idx T) nX .prop body rfl
  rw [evalTerm_encIdxThy] at hr; cases hr
  dsimp only [T] at hstep
  cases hstep with
  | idxFresh hf _ _ _ _ =>
    have h2 : ttGetFn tt nX = .absent := (thyFreshTermFn_idx_true_iff.mp hf).2
    have hgetX : ttGetFn tt nX = .param .prop := by decide
    rw [hgetX] at h2; cases h2
  | idxRealize _ _ _ _ _ _ hchk =>
    have hno := IndexedReachabilityGuard.negative_excludes_reach hchk
    apply hno
    refine ⟨nD, by decide, ?_⟩
    exact Relation.ReflTransGen.single ⟨.prop, .named nX, by decide, by decide⟩

/-! ## Section 6: Axiom Audit (Every Exported Theorem Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms mg_all_773_covered
#print axioms mg_all_rows_sound
#print axioms mg_derives_sound
#print axioms mg_closure_sound
#print axioms mg_terminal_run_sound
#print axioms mg_derives_thmCheckLazy
#print axioms mg_derives_thmCheck
#print axioms mg_derives_reachesTT
#print axioms mg_derives_reachesTT_false_acyclic
#print axioms mg_derives_selectParam_idx
#print axioms mg_derives_selectKnown_idx
#print axioms mg_derives_admitParam_idx
#print axioms mg_derives_admitDef_idx
#print axioms mg_derives_admitAxiom_idx
#print axioms mg_derives_admitHole_idx
#print axioms mg_derives_fillHole_idx
#print axioms mg_derives_admitThm_idx
#print axioms SourceReachableThy.toSearch
#print axioms mg_source_semantic_soundness
#print axioms mg_source_semantic_soundness_ref
#print axioms mg_source_not_provable_falsity
#print axioms mg_source_not_provable_falsity_ref
#print axioms mg_terminal_run_not_provable_falsity
#print axioms mg_source_egal_not_provable_falsity
#print axioms mg_source_egalWithEps_not_provable_falsity
#print axioms mg_source_hf_not_provable_falsity
#print axioms mg_source_mizar_not_provable_falsity
#print axioms mg_source_hoas_not_provable_falsity
#print axioms mg_source_setmm_not_provable_falsity
#print axioms mg_source_pos_thmCheckLazy_id
#print axioms mg_source_pos_reachesTT_self_hit
#print axioms mg_source_neg_falsity_empty_egal
#print axioms mg_source_neg_cyclic_realize_refused

end Mettapedia.Languages.Megalodon.RuleModuleSourceSoundness
