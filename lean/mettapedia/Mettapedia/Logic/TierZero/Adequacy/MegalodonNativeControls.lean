module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore

import all Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore
import all Batteries.Data.List.Basic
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
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import all Batteries.Data.Except
@[expose] public section

/-!
# Positive and negative stock controls for live Megalodon / HOTG on `LiveGuestViews`

This module instantiates `MegalodonNativeHOTG` and `MegalodonNativeStore` on
concrete stock witnesses and failure controls, including the exact
`egal-universe` manifest (`In`, `Empty`, `UnivOf`, `UnivOf_In`) and theorem
`empty_in_its_universe : Empty ∈ UnivOf Empty`:

1. **Positive stock controls**:
   - Loading the exact `egal-universe` manifest produces a valid resident store
     with grant handle `0`.
   - Mixed-view interleaved `LiveGuestViews.observe` execution (`.flat` `KNOWN`
     + `.frames` `PTMAP`, plus a mid-trace refusal recovery control) matches
     DAG-only execution via `view_interleaving`, preserves `Store.Valid`, and
     yields exact `PORTS` and chronological grant `SUPPORT = [0]`.
   - `CHECK` and `PUBLISH` issue distinct proof handle `3 ≠ 2` with
     `SUPPORT = [0]`, an explicit `NativeAdmission.Admits.theorem_` witness, and
     `.dag` `KNOWN` reuse at handle `4` still tracking grant `0`.
   - Interactive `DEFINE` on a reducible body `(λ x:set. x) Empty` plus
     `checkConv` produces an independently checked
     `DefinitionConversionKernel.converts` article.
   - Pure natural-deduction binder/implication theorem (`BIND`, `ASSUME`, `HYP`,
     `PLAM`, `TLAM`) closes with empty grant support `SUPPORT = []`.
   - Instantiated `source_to_live` completeness compiles the source proof of
     `Empty ∈ UnivOf Empty` into a `LiveRun v` trace for every `v : View`.
2. **Negative and separation controls**:
   - Resource exhaustion (`.error .incomplete`) is strictly separated from
     logical refusal (`.error .refused`) in `checkNorm`, `checkConv`,
     `assumeProp`, and `checkHandle`, and unequal normal forms never flip to
     acceptance at any fuel (`checkConv_no_flip`).
   - Authority, profile-tag, 64-hex content-hash local-name guard, duplicate
     publish, ill-typed `PTMAP`, non-published `KNOWN`, non-empty `TPLAM`,
     open-context `PUBLISH`, wrong-claim `PUBLISH`, and wrong `PortSort` calls
     all return `.error .refused`.
-/

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls

open Mettapedia.Languages.Megalodon
open MathdataKernel ProofJudgment NativeAdmission NativeSupport EnvironmentDependency
open NativeProofEnvironment FuelledConversionProfile
open Mettapedia.Logic.TierZero.LiveGuestViews
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore

/-! ## 1. Exact `egal-universe` stock manifest, environments, and terms -/

def inHash : Name :=
  "73c9efe869770ab42f7cde0b33fe26bbc3e2bd157dad141c0c27d1e7348d60f5"

def emptyHash : Name :=
  "e2a83319facad3a3d8ff453f4ef821d9da495e56a623695546bb7d7ac333f3fe"

def univOfHash : Name :=
  "5a50bfe3a33a99c34615616f54f10cc2df28717bcf140147a4c61b78529a8e94"

def univOfInHash : Name :=
  "64ad93d240a001e91d619642c36f7ea8387780b9860b748f282d12bc22d4a677"

/-- Source axiom `UnivOf_In : ∀ N : set, In N (UnivOf N)`. -/
def univOfInProp : Tm :=
  .all setTp (.app (.app (.named inHash) (.db 0)) (.app (.named univOfHash) (.db 0)))

/-- Normalized form of `UnivOf_In` in `egal-universe`. -/
def univOfInNorm : Tm :=
  .all setTp (.app (.app (.prim 1) (.db 0)) (.app (.prim 6) (.db 0)))

/-- Source claim `Empty ∈ UnivOf Empty`. -/
def emptyInUnivOfEmpty : Tm :=
  .app (.app (.named inHash) (.named emptyHash)) (.app (.named univOfHash) (.named emptyHash))

/-- Normalized form of `Empty ∈ UnivOf Empty`. -/
def emptyInUnivNorm : Tm :=
  .app (.app (.prim 1) (.prim 2)) (.app (.prim 6) (.prim 2))

/-- False claim `Empty ∈ Empty` used as a negative publish/check control. -/
def emptyInEmpty : Tm :=
  .app (.app (.named inHash) (.named emptyHash)) (.named emptyHash)

/-- Reducible term `(λ x : set. x) Empty` used for `DEFINE` and fuel-separation controls. -/
def redexEmpty : Tm :=
  .app (.lam setTp (.db 0)) (.named emptyHash)

/-- Reducible proposition `((λ x : set. x) Empty) ∈ UnivOf Empty`. -/
def redexEmptyInUniv : Tm :=
  .app (.app (.named inHash) redexEmpty) (.app (.named univOfHash) (.named emptyHash))

/-- Open proposition `x ∈ UnivOf x` (`x` at de Bruijn index 0). -/
def selfMemProp : Tm :=
  .app (.app (.named inHash) (.db 0)) (.app (.named univOfHash) (.db 0))

/-- Normalized open proposition `x ∈ UnivOf x`. -/
def selfMemNorm : Tm :=
  .app (.app (.prim 1) (.db 0)) (.app (.prim 6) (.db 0))

def egalUniverseAuthority : Authority :=
  { profile := .egal
    parameters := []
    known := [⟨univOfInHash, univOfInProp⟩] }

def egalUniverseItems : List Item :=
  [ primAlias inHash 1 inTp
  , primAlias emptyHash 2 emptyTp
  , primAlias univOfHash 6 univOfTp
  , .known univOfInHash univOfInProp ]

def egalUniverseManifest : HOTGManifest :=
  { authority := egalUniverseAuthority
    initial := egalInitialEnv
    imports := egalUniverseItems }

def envPreGrant : Environment :=
  addTerm
    (addTerm
      (addTerm egalInitialEnv ⟨inHash, inTp, some (.prim 1)⟩)
      ⟨emptyHash, emptyTp, some (.prim 2)⟩)
    ⟨univOfHash, univOfTp, some (.prim 6)⟩

def env0 : Environment :=
  addKnown envPreGrant univOfInHash univOfInProp

def envPub : Environment :=
  addKnown env0 "empty_in_its_universe" emptyInUnivOfEmpty

def envDef : Environment :=
  addTerm envPub ⟨"my_empty", setTp, some (.prim 2)⟩

/-! ## 2. Normalization witnesses on the concrete `egal-universe` environments -/

private theorem norm_univOfIn_preGrant :
    MathdataKernel.normalize envPreGrant 16 univOfInProp = some univOfInNorm := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    envPreGrant, addTerm, egalInitialEnv, egalPrimitives, univOfInProp, univOfInNorm,
    Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash,
    setTp, inTp, emptyTp, univOfTp]

private theorem norm_univOfIn_env0 :
    MathdataKernel.normalize env0 16 univOfInProp = some univOfInNorm := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    env0, envPreGrant, addKnown, addTerm, egalInitialEnv, egalPrimitives, univOfInProp,
    univOfInNorm, Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash,
    setTp, inTp, emptyTp, univOfTp]

private theorem delta_empty_env0 :
    MathdataKernel.deltaNormalize env0 16 (.named emptyHash) = some (.prim 2) := by
  simp [MathdataKernel.deltaNormalize, env0, envPreGrant, addKnown, addTerm,
    Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

private theorem norm_empty_env0 :
    MathdataKernel.normalize env0 16 (.named emptyHash) = some (.prim 2) := by
  simp [MathdataKernel.normalize, delta_empty_env0, Tm.normalize, Tm.normalizeOne]

private theorem norm_univOfEmpty_env0 :
    MathdataKernel.normalize env0 16 (.app (.named univOfHash) (.named emptyHash)) =
      some (.app (.prim 6) (.prim 2)) := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    env0, envPreGrant, addKnown, addTerm, Environment.lookupTerm?, lookupTermList?,
    inHash, emptyHash, univOfHash]

private theorem norm_emptyInUniv_env0 :
    MathdataKernel.normalize env0 16 emptyInUnivOfEmpty = some emptyInUnivNorm := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    env0, envPreGrant, addKnown, addTerm, emptyInUnivOfEmpty, emptyInUnivNorm,
    Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

private theorem norm_emptyInUniv_envPub :
    MathdataKernel.normalize envPub 16 emptyInUnivOfEmpty = some emptyInUnivNorm := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    envPub, env0, envPreGrant, addKnown, addTerm, emptyInUnivOfEmpty, emptyInUnivNorm,
    Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

private theorem norm_emptyInEmpty_env0 :
    MathdataKernel.normalize env0 16 emptyInEmpty =
      some (.app (.app (.prim 1) (.prim 2)) (.prim 2)) := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    env0, envPreGrant, addKnown, addTerm, emptyInEmpty,
    Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

private theorem norm_inst_emptyInUniv_env0 :
    MathdataKernel.normalize env0 16
      (Tm.instantiate (.prim 2) (.app (.app (.prim 1) (.db 0)) (.app (.prim 6) (.db 0)))) =
      some emptyInUnivNorm := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    Tm.instantiate, Tm.instantiateAt, Tm.shift, emptyInUnivNorm]

private theorem norm_redexEmpty_envPub :
    MathdataKernel.normalize envPub 16 redexEmpty = some (.prim 2) := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    Tm.instantiate, Tm.instantiateAt, Tm.shift, redexEmpty, envPub, env0, envPreGrant,
    addKnown, addTerm, Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

private theorem norm_redexEmpty_env0 :
    MathdataKernel.normalize env0 16 redexEmpty = some (.prim 2) := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    Tm.instantiate, Tm.instantiateAt, Tm.shift, redexEmpty, env0, envPreGrant,
    addKnown, addTerm, Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

private theorem norm_redexEmpty_envDef :
    MathdataKernel.normalize envDef 16 redexEmpty = some (.prim 2) := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    Tm.instantiate, Tm.instantiateAt, Tm.shift, redexEmpty, envDef, envPub, env0, envPreGrant,
    addKnown, addTerm, Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

private theorem norm_myEmpty_envDef :
    MathdataKernel.normalize envDef 16 (.named "my_empty") = some (.prim 2) := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    envDef, addTerm, Environment.lookupTerm?, lookupTermList?]

private theorem norm_redexEmpty_fuel0 :
    MathdataKernel.normalize env0 0 redexEmpty = none := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, redexEmpty,
    env0, envPreGrant, addKnown, addTerm, Environment.lookupTerm?, lookupTermList?,
    inHash, emptyHash, univOfHash]

private theorem norm_redexEmptyInUniv_fuel0 :
    MathdataKernel.normalize env0 0 redexEmptyInUniv = none := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, redexEmptyInUniv, redexEmpty,
    env0, envPreGrant, addKnown, addTerm, Environment.lookupTerm?, lookupTermList?,
    inHash, emptyHash, univOfHash]

private theorem norm_selfMem_env0 :
    MathdataKernel.normalize env0 16 selfMemProp = some selfMemNorm := by
  simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
    selfMemProp, selfMemNorm, env0, envPreGrant, addKnown, addTerm,
    Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]

/-! ## 3. Positive control: `egal-universe` manifest, mixed views, `PUBLISH`, and reuse -/

def row0 : ProofRow := ⟨.grant univOfInHash, emptyCtx, univOfInNorm, univOfInProp, []⟩
def row1 : ProofRow := ⟨.known univOfInHash, emptyCtx, univOfInNorm, univOfInProp, [0]⟩
def row2 : ProofRow := ⟨.termApp 0, emptyCtx, emptyInUnivNorm, emptyInUnivNorm, [1]⟩
def row3 : ProofRow :=
  ⟨.publish "empty_in_its_universe", emptyCtx, emptyInUnivNorm, emptyInUnivOfEmpty, [2]⟩
def row4 : ProofRow :=
  ⟨.known "empty_in_its_universe", emptyCtx, emptyInUnivNorm, emptyInUnivOfEmpty, [3]⟩

def s0 : Store :=
  { authority := egalUniverseAuthority
    env := env0
    fuel := 16
    types := #[]
    terms := #[]
    contexts := #[emptyCtx]
    proofs := #[row0]
    namedProofs := [(univOfInHash, 0)] }

private def sPre1 : Store :=
  { Store.empty egalUniverseAuthority egalInitialEnv 16 with
    env := addTerm egalInitialEnv ⟨inHash, inTp, some (.prim 1)⟩ }

private def sPre2 : Store :=
  { sPre1 with env := addTerm sPre1.env ⟨emptyHash, emptyTp, some (.prim 2)⟩ }

private def sPre3 : Store :=
  { sPre2 with env := envPreGrant }

theorem load_egalUniverse_ok :
    loadManifest egalUniverseManifest .egal egalUniverseItems 16 = .ok s0 := by
  have h1 : (Store.empty egalUniverseAuthority egalInitialEnv 16).admitItem
      (primAlias inHash 1 inTp) = .ok sPre1 := by
    decide
  have h2 : sPre1.admitItem (primAlias emptyHash 2 emptyTp) = .ok sPre2 := by
    decide
  have h3 : sPre2.admitItem (primAlias univOfHash 6 univOfTp) = .ok sPre3 := by
    decide
  have hchk : envPreGrant.lookupKnown? univOfInHash = none ∧
      checkProposition envPreGrant 0 [] univOfInProp = true ∧
      ⟨univOfInHash, univOfInProp⟩ ∈ egalUniverseAuthority.known := by
    decide
  have hnorm : checkNorm envPreGrant 16 univOfInProp = .ok univOfInNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_univOfIn_preGrant
  have h4 : sPre3.admitItem (.known univOfInHash univOfInProp) = .ok s0 := by
    simp only [Store.admitItem, sPre3, sPre2, sPre1, Store.empty, hchk, and_self, ↓reduceIte,
      hnorm]
    rfl
  simp [loadManifest, egalUniverseManifest, egalUniverseItems,
    show egalUniverseAuthority.profile = .egal from rfl, Store.admitAll, h1, h2, h3, h4]

theorem s0_valid : s0.Valid :=
  (loadManifest_valid envWellDeclared_egalInitial load_egalUniverse_ok).2.2.2

theorem s0_admitsAll :
    AdmitsAll egalUniverseAuthority 16 egalInitialEnv egalUniverseItems s0.env :=
  (loadManifest_valid envWellDeclared_egalInitial load_egalUniverse_ok).2.2.1

theorem s0_grant_ports_and_support :
    s0.ports 0 = some (.grant univOfInHash, []) ∧
    s0.support 0 = [0] ∧
    s0.lookupNamedProof univOfInHash = some 0 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [Store.support, supportAux.eq_def]
  simp [s0, row0, ProofRule.isGrant, mergeSorted]

/-- Intern `Empty` (`term 0`) into `s0`. -/
def s1 : Store := { s0 with terms := #[.named emptyHash] }

theorem s1_intern_eq : s0.internTerm (.named emptyHash) = (s1, 0) := by
  decide

theorem s1_valid : s1.Valid := by
  have hv := s0_valid.internTerm (.named emptyHash)
  rwa [s1_intern_eq] at hv

/-- Mixed-view trace proving `Empty ∈ UnivOf Empty`: `.flat` `KNOWN` → handle `1`,
then `.frames` `PTMAP` → handle `2`. -/
def mixedEmptyInUnivCalls : List (Call Op) :=
  [ { view := .flat, op := .known, inputs := [⟨.context, 0⟩, ⟨.proof, 0⟩] }
  , { view := .frames, op := .termApp, inputs := [⟨.context, 0⟩, ⟨.proof, 1⟩, ⟨.term, 0⟩] } ]

def s1_step1 : Store := { s1 with proofs := #[row0, row1] }
def s2 : Store := { s1 with proofs := #[row0, row1, row2] }

private theorem step1_known_ok :
    LiveGuestViews.invoke machine s1 .flat .known [⟨.context, 0⟩, ⟨.proof, 0⟩] =
      .ok (s1_step1, 1) := by
  rw [view_triangle]
  have hlk : env0.lookupKnown? univOfInHash = some univOfInProp := by decide
  have hreg : s1.lookupNamedProof univOfInHash = some 0 := by decide
  have hnorm : checkNorm env0 16 univOfInProp = .ok univOfInNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_univOfIn_env0
  have hctx : s1.contexts[0]? = some emptyCtx := rfl
  have hp : s1.proofs[0]? = some row0 := rfl
  simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
    hctx, hp, row0, ProofRule.publishedName?, hreg, show s1.env = env0 from rfl,
    show s1.fuel = 16 from rfl, hlk, hnorm]
  rfl

private theorem step2_termApp_ok :
    LiveGuestViews.invoke machine s1_step1 .frames .termApp
      [⟨.context, 0⟩, ⟨.proof, 1⟩, ⟨.term, 0⟩] = .ok (s2, 2) := by
  rw [view_triangle]
  have hty : inferTerm env0 emptyCtx.typeDepth emptyCtx.terms (.named emptyHash) = some setTp := by
    decide
  have hdelta : checkDeltaNorm env0 16 (.named emptyHash) = .ok (.prim 2) :=
    (checkDeltaNorm_ok_iff _ _ _ _).mpr delta_empty_env0
  have hnorm : checkNorm env0 16
      (Tm.instantiate (.prim 2) (.app (.app (.prim 1) (.db 0)) (.app (.prim 6) (.db 0)))) =
      .ok emptyInUnivNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_inst_emptyInUniv_env0
  have hctx : s1_step1.contexts[0]? = some emptyCtx := rfl
  have hp : s1_step1.proofs[1]? = some row1 := rfl
  have ha : s1_step1.terms[0]? = some (.named emptyHash) := rfl
  simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
    hctx, hp, ha, row1, univOfInNorm, show s1_step1.env = env0 from rfl,
    show s1_step1.fuel = 16 from rfl, hty, hdelta, hnorm]
  rfl

theorem mixed_emptyInUniv_observe :
    LiveGuestViews.observe machine s1 mixedEmptyInUnivCalls = ([.ok 1, .ok 2], s2) := by
  simp [mixedEmptyInUnivCalls, LiveGuestViews.observe, step1_known_ok, step2_termApp_ok]

theorem mixed_emptyInUniv_matches_dag :
    LiveGuestViews.observe machine s1 mixedEmptyInUnivCalls =
      LiveGuestViews.observe machine s1
        (mixedEmptyInUnivCalls.map fun c => { c with view := .dag }) :=
  view_interleaving s1 mixedEmptyInUnivCalls

theorem s2_valid : s2.Valid := by
  have hv := (observe_valid s1 mixedEmptyInUnivCalls s1_valid).1
  rwa [mixed_emptyInUniv_observe] at hv

theorem s2_ports_support_and_prop :
    s2.ports 1 = some (.known univOfInHash, [0]) ∧
    s2.ports 2 = some (.termApp 0, [1]) ∧
    s2.support 1 = [0] ∧
    s2.support 2 = [0] ∧
    (s2.proofs[2]?.map ProofRow.proposition) = some emptyInUnivNorm := by
  have hs0 : supportAux #[row0] 0 = [0] := by
    rw [supportAux.eq_def]; simp [row0, ProofRule.isGrant, mergeSorted]
  have hs1 : supportAux #[row0, row1] 1 = [0] :=
    (supportAux_push_single_parent #[row0] row1 0 (by decide) rfl rfl).trans hs0
  have hs2 : supportAux #[row0, row1, row2] 2 = [0] :=
    (supportAux_push_single_parent #[row0, row1] row2 1 (by decide) rfl rfl).trans hs1
  have hs1_in2 : supportAux #[row0, row1, row2] 1 = [0] :=
    (supportAux_push_lt #[row0, row1] row2 1 (by decide)).trans hs1
  exact ⟨by decide, by decide, hs1_in2, hs2, by decide⟩

theorem s2_handle2_sound :
    ∃ fuel proof, inferProof s2.env fuel 0 [] [] proof = some emptyInUnivNorm :=
  handle_sound s2_valid (id := 2) (row := row2) (by decide)

/-- Intern source claim `Empty ∈ UnivOf Empty` (`term 1`) into `s2`. -/
def s3 : Store := { s2 with terms := #[.named emptyHash, emptyInUnivOfEmpty] }

theorem s3_intern_eq : s2.internTerm emptyInUnivOfEmpty = (s3, 1) := by
  decide

theorem s3_valid : s3.Valid := by
  have hv := s2_valid.internTerm emptyInUnivOfEmpty
  rwa [s3_intern_eq] at hv

theorem s3_checkHandle_ok : s3.checkHandle 2 0 1 = .ok () := by
  have hchk : checkProposition env0 emptyCtx.typeDepth emptyCtx.terms emptyInUnivOfEmpty = true := by
    decide
  have hnorm : checkNorm env0 16 emptyInUnivOfEmpty = .ok emptyInUnivNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_emptyInUniv_env0
  have hp : s3.proofs[2]? = some row2 := rfl
  have hc : s3.contexts[0]? = some emptyCtx := rfl
  have ht : s3.terms[1]? = some emptyInUnivOfEmpty := rfl
  simp only [Store.checkHandle, hp, hc, ht, row2, show s3.env = env0 from rfl,
    show s3.fuel = 16 from rfl, hchk, and_self, ↓reduceIte, hnorm]

theorem s3_checkHandle_sound :
    checkProposition s3.env 0 [] emptyInUnivOfEmpty = true ∧
    ∃ fuel proof, checkProof s3.env fuel 0 [] [] proof emptyInUnivOfEmpty = true :=
  checkHandle_sound s3_valid (ctx := emptyCtx) (claim := emptyInUnivOfEmpty)
    (by decide) (by decide) s3_checkHandle_ok

/-- Publish `empty_in_its_universe` as a distinct handle `3 ≠ 2`. -/
def s4 : Store :=
  { s3 with
    env := envPub
    proofs := #[row0, row1, row2, row3]
    namedProofs := [("empty_in_its_universe", 3), (univOfInHash, 0)] }

theorem s4_publish_ok : s3.publishTheorem "empty_in_its_universe" 1 2 = .ok (s4, 3) := by
  have hguard : isContentHash "empty_in_its_universe" = false ∧
      env0.lookupTerm? "empty_in_its_universe" = none ∧
      env0.lookupKnown? "empty_in_its_universe" = none := by
    decide
  have hchk : checkProposition env0 0 [] emptyInUnivOfEmpty = true := by decide
  have hnorm : checkNorm env0 16 emptyInUnivOfEmpty = .ok emptyInUnivNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_emptyInUniv_env0
  have ht : s3.terms[1]? = some emptyInUnivOfEmpty := rfl
  have hp : s3.proofs[2]? = some row2 := rfl
  simp only [Store.publishTheorem, show s3.env = env0 from rfl, show s3.fuel = 16 from rfl,
    hguard, and_self, ↓reduceIte, ht, hp, row2, hchk, hnorm]
  rfl

theorem s4_publish_properties :
    s4.Valid ∧ EnvExtends s3.env s4.env ∧ (3 : Nat) ≠ 2 ∧ s4.support 3 = [0] ∧
    ∃ fuel' pf, Admits s3.authority fuel' s3.env
      (.theorem_ "empty_in_its_universe" emptyInUnivOfEmpty pf) s4.env := by
  obtain ⟨hv, hext, _, hne, hsupp, fuel', pf, claim, hcl, hadm⟩ :=
    publishTheorem_valid s3_valid s4_publish_ok
  have hclaim : claim = emptyInUnivOfEmpty := by
    have h1 : s3.terms[1]? = some emptyInUnivOfEmpty := by decide
    rw [h1] at hcl
    exact Option.some.inj hcl.symm
  subst hclaim
  have hs3 : s3.support 2 = [0] := s2_ports_support_and_prop.2.2.2.1
  exact ⟨hv, hext, hne, hsupp.trans hs3, fuel', pf, hadm⟩

theorem s4_valid : s4.Valid := s4_publish_properties.1

theorem s4_publish_ports :
    s4.ports 3 = some (.publish "empty_in_its_universe", [2]) ∧
    s4.lookupNamedProof "empty_in_its_universe" = some 3 := by
  decide

/-- Reuse the published theorem handle `3` in `.dag` view via `Op.known` → handle `4`. -/
def s5 : Store :=
  { s4 with proofs := #[row0, row1, row2, row3, row4] }

theorem s5_reuse_ok :
    LiveGuestViews.invoke machine s4 .dag .known [⟨.context, 0⟩, ⟨.proof, 3⟩] = .ok (s5, 4) := by
  rw [view_triangle]
  have hreg : s4.lookupNamedProof "empty_in_its_universe" = some 3 := by decide
  have hlk : envPub.lookupKnown? "empty_in_its_universe" = some emptyInUnivOfEmpty := by decide
  have hnorm : checkNorm envPub 16 emptyInUnivOfEmpty = .ok emptyInUnivNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_emptyInUniv_envPub
  have hc : s4.contexts[0]? = some emptyCtx := rfl
  have hp : s4.proofs[3]? = some row3 := rfl
  simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
    hc, hp, row3, ProofRule.publishedName?, hreg, show s4.env = envPub from rfl,
    show s4.fuel = 16 from rfl, hlk, hnorm]
  rfl

theorem s5_reuse_valid_and_support :
    s5.Valid ∧
    s5.ports 4 = some (.known "empty_in_its_universe", [3]) ∧
    s5.support 4 = [0] := by
  refine ⟨(invoke_valid s4_valid s5_reuse_ok).1, by decide, ?_⟩
  have hsupp4 : supportAux (s4.proofs.push row4) s4.proofs.size = s4.support 3 :=
    supportAux_push_single_parent s4.proofs row4 3 (by decide) rfl rfl
  exact hsupp4.trans s4_publish_properties.2.2.2.1

/-! ## 4. Positive control: post-refusal mixed-view recovery -/

/-- Mixed-view trace: `.flat` `KNOWN` succeeds (`1`), `.dag` `KNOWN` on bad proof
handle `99` is refused, then `.frames` `PTMAP` succeeds (`2`) citing `1`. -/
def mixedRefusalRecoveryCalls : List (Call Op) :=
  [ { view := .flat, op := .known, inputs := [⟨.context, 0⟩, ⟨.proof, 0⟩] }
  , { view := .dag, op := .known, inputs := [⟨.context, 0⟩, ⟨.proof, 99⟩] }
  , { view := .frames, op := .termApp, inputs := [⟨.context, 0⟩, ⟨.proof, 1⟩, ⟨.term, 0⟩] } ]

theorem mixed_refusal_recovery :
    LiveGuestViews.observe machine s1 mixedRefusalRecoveryCalls =
      ([.ok 1, .error .refused, .ok 2], s2) ∧
    (LiveGuestViews.observe machine s1 mixedRefusalRecoveryCalls).2.Valid ∧
    LiveGuestViews.observe machine s1 mixedRefusalRecoveryCalls =
      LiveGuestViews.observe machine s1
        (mixedRefusalRecoveryCalls.map fun c => { c with view := .dag }) := by
  have hbad :
      LiveGuestViews.invoke machine s1_step1 .dag .known [⟨.context, 0⟩, ⟨.proof, 99⟩] =
        .error .refused := by
    simp [LiveGuestViews.invoke, LiveGuestViews.direct, machine, signature, issue, s1_step1, s1, s0]
  have hobs : LiveGuestViews.observe machine s1 mixedRefusalRecoveryCalls =
      ([.ok 1, .error .refused, .ok 2], s2) := by
    simp [mixedRefusalRecoveryCalls, LiveGuestViews.observe, step1_known_ok, hbad, step2_termApp_ok]
  refine ⟨hobs, ?_, view_interleaving s1 mixedRefusalRecoveryCalls⟩
  simpa [hobs] using s2_valid

/-! ## 5. Positive control: interactive `DEFINE` + `checkConv` conversion article -/

def sDef0 : Store := { s4 with terms := #[.named emptyHash, emptyInUnivOfEmpty, redexEmpty] }

theorem sDef0_intern_eq : s4.internTerm redexEmpty = (sDef0, 2) := by
  decide

theorem sDef0_valid : sDef0.Valid := by
  have hv := s4_valid.internTerm redexEmpty
  rwa [sDef0_intern_eq] at hv

def sDef1 : Store :=
  { sDef0 with
    env := envDef
    terms := #[.named emptyHash, emptyInUnivOfEmpty, redexEmpty, .named "my_empty"] }

theorem sDef1_define_ok : sDef0.defineTerm "my_empty" 2 = .ok (sDef1, 3) := by
  have hguard : isContentHash "my_empty" = false ∧
      envPub.lookupTerm? "my_empty" = none ∧
      envPub.lookupKnown? "my_empty" = none := by
    decide
  have hty : inferTerm envPub 0 [] redexEmpty = some setTp := by decide
  have hwf : setTp.polyWellFormed 0 = true := by decide
  have hnorm : checkNorm envPub 16 redexEmpty = .ok (.prim 2) :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_redexEmpty_envPub
  have hchk : Tm.normalizeOne (.prim 2) = (.prim 2, true) ∧
      inferTerm envPub 0 [] (.prim 2) = some setTp := by
    decide
  have hintern : ({ sDef0 with env := envDef } : Store).internTerm (.named "my_empty") =
      (sDef1, 3) := by
    decide
  have ht : sDef0.terms[2]? = some redexEmpty := rfl
  simp only [Store.defineTerm, show sDef0.env = envPub from rfl, show sDef0.fuel = 16 from rfl,
    hguard, and_self, ↓reduceIte, ht, hty, hwf, hnorm, hchk]
  exact congrArg Except.ok hintern

theorem sDef1_define_valid_and_conv :
    sDef1.Valid ∧ EnvExtends sDef0.env sDef1.env ∧
    checkConv sDef1.env 16 (.named "my_empty") redexEmpty = .ok (.prim 2) ∧
    (∃ article, ConversionElaboration.conversionArticle sDef1.env 16 (.named "my_empty") redexEmpty =
      some article ∧
      Mettapedia.GSLT.LanguageDef.InferenceChecker.checkRaw
        DefinitionConversionKernel.validated
        (DefinitionConversionKernel.converts
          (ConversionElaboration.encoded sDef1.env.terms)
          (ConversionElaboration.ETm (.named "my_empty"))
          (ConversionElaboration.ETm redexEmpty)) article = true) ∧
    ∃ fuel proof, inferProof sDef1.env fuel 0 [] [] proof = some emptyInUnivNorm := by
  obtain ⟨hv, hext, _⟩ := defineTerm_valid sDef0_valid sDef1_define_ok
  have hconv : checkConv sDef1.env 16 (.named "my_empty") redexEmpty = .ok (.prim 2) :=
    (checkConv_ok_iff _ _ _ _ _).mpr ⟨norm_myEmpty_envDef, norm_redexEmpty_envDef⟩
  have hart := checkConv_article_sound hconv
  exact ⟨hv, hext, hconv, hart, handle_sound hv (id := 3) (row := row3) (by decide)⟩

/-! ## 6. Positive control: pure natural-deduction theorem with empty grant support -/

def ctxX : Context := emptyCtx.termBinder setTp
def ctxXH : Context := ctxX.proofBinder selfMemNorm

def ndStore1 : Store :=
  { s0 with types := #[setTp], contexts := #[emptyCtx, ctxX] }

def ndStore2 : Store :=
  { ndStore1 with terms := #[selfMemProp] }

def pureNDSetup : Store :=
  { ndStore2 with contexts := #[emptyCtx, ctxX, ctxXH] }

def ndRow1 : ProofRow := ⟨.hyp 0, ctxXH, selfMemNorm, selfMemNorm, []⟩
def ndRow2 : ProofRow :=
  ⟨.proofLam 0, ctxX, .imp selfMemNorm selfMemNorm, .imp selfMemNorm selfMemNorm, [1]⟩
def ndRow3 : ProofRow :=
  ⟨.termLam 0, emptyCtx, .all setTp (.imp selfMemNorm selfMemNorm),
    .all setTp (.imp selfMemNorm selfMemNorm), [2]⟩

private def pureNDStep1 : Store := { pureNDSetup with proofs := #[row0, ndRow1] }
private def pureNDStep2 : Store := { pureNDSetup with proofs := #[row0, ndRow1, ndRow2] }

def pureNDFinal : Store :=
  { pureNDSetup with proofs := #[row0, ndRow1, ndRow2, ndRow3] }

theorem pureND_valid_and_empty_support :
    let calls : List (Call Op) :=
      [ { view := .flat, op := .hyp, inputs := [⟨.context, 2⟩, ⟨.number, 0⟩] }
      , { view := .frames, op := .proofLam, inputs := [⟨.context, 1⟩, ⟨.term, 0⟩, ⟨.proof, 1⟩] }
      , { view := .dag, op := .termLam, inputs := [⟨.context, 0⟩, ⟨.type, 0⟩, ⟨.proof, 2⟩] } ]
    LiveGuestViews.observe machine pureNDSetup calls = ([.ok 1, .ok 2, .ok 3], pureNDFinal) ∧
    pureNDFinal.support 3 = [] ∧
    pureNDFinal.proofs[3]?.map ProofRow.proposition =
      some (.all setTp (.imp selfMemNorm selfMemNorm)) ∧
    pureNDFinal.Valid := by
  have ha : (s0.internType setTp).1.Valid := s0_valid.internType setTp
  have hbind : (s0.internType setTp).1.bindTerm 0 0 = .ok (ndStore1, 1) := by
    decide
  have hb : ndStore1.Valid := ha.bindTerm hbind
  have hinternTerm : ndStore1.internTerm selfMemProp = (ndStore2, 0) := by
    decide
  have hc : ndStore2.Valid := by
    have h := hb.internTerm selfMemProp
    rwa [hinternTerm] at h
  have htySelf : inferTerm env0 ctxX.typeDepth ctxX.terms selfMemProp = some .prop := by
    decide
  have hnormSelf : checkNorm env0 16 selfMemProp = .ok selfMemNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr norm_selfMem_env0
  have hinternCtx : ndStore2.internContext ctxXH = (pureNDSetup, 2) := by
    decide
  have hassume : ndStore2.assumeProp 1 0 = .ok (pureNDSetup, 2) := by
    have hctx : ndStore2.contexts[1]? = some ctxX := rfl
    have htm : ndStore2.terms[0]? = some selfMemProp := rfl
    simp only [Store.assumeProp, hctx, htm, show ndStore2.env = env0 from rfl,
      show ndStore2.fuel = 16 from rfl, htySelf, ↓reduceIte, hnormSelf]
    exact congrArg Except.ok hinternCtx
  have hsetupValid : pureNDSetup.Valid := hc.assumeProp hassume
  have hcall1 : LiveGuestViews.invoke machine pureNDSetup .flat .hyp
      [⟨.context, 2⟩, ⟨.number, 0⟩] = .ok (pureNDStep1, 1) := by
    rw [view_triangle]
    have hctx : pureNDSetup.contexts[2]? = some ctxXH := rfl
    have hget : ctxXH.hypotheses[0]? = some selfMemNorm := rfl
    simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue, hctx, hget]
    rfl
  have hcall2 : LiveGuestViews.invoke machine pureNDStep1 .frames .proofLam
      [⟨.context, 1⟩, ⟨.term, 0⟩, ⟨.proof, 1⟩] = .ok (pureNDStep2, 2) := by
    rw [view_triangle]
    have hctx : pureNDStep1.contexts[1]? = some ctxX := rfl
    have htm : pureNDStep1.terms[0]? = some selfMemProp := rfl
    have hp : pureNDStep1.proofs[1]? = some ndRow1 := rfl
    simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
      hctx, htm, hp, ndRow1, show pureNDStep1.env = env0 from rfl,
      show pureNDStep1.fuel = 16 from rfl, htySelf, hnormSelf]
    rfl
  have hcall3 : LiveGuestViews.invoke machine pureNDStep2 .dag .termLam
      [⟨.context, 0⟩, ⟨.type, 0⟩, ⟨.proof, 2⟩] = .ok (pureNDFinal, 3) := by
    rw [view_triangle]
    have hctx : pureNDStep2.contexts[0]? = some emptyCtx := rfl
    have htp : pureNDStep2.types[0]? = some setTp := rfl
    have hp : pureNDStep2.proofs[2]? = some ndRow2 := rfl
    have hwf : setTp.plainWellFormed emptyCtx.typeDepth = true := by decide
    simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
      hctx, htp, hp, ndRow2, hwf]
    rfl
  have hobs :
      LiveGuestViews.observe machine pureNDSetup
        [ { view := .flat, op := .hyp, inputs := [⟨.context, 2⟩, ⟨.number, 0⟩] }
        , { view := .frames, op := .proofLam, inputs := [⟨.context, 1⟩, ⟨.term, 0⟩, ⟨.proof, 1⟩] }
        , { view := .dag, op := .termLam, inputs := [⟨.context, 0⟩, ⟨.type, 0⟩, ⟨.proof, 2⟩] } ] =
      ([.ok 1, .ok 2, .ok 3], pureNDFinal) := by
    simp [LiveGuestViews.observe, hcall1, hcall2, hcall3]
  have hsupp1 : supportAux #[row0, ndRow1] 1 = [] := by
    rw [supportAux.eq_def]; simp [ndRow1, ProofRule.isGrant]
  have hsupp2 : supportAux #[row0, ndRow1, ndRow2] 2 = [] :=
    (supportAux_push_single_parent #[row0, ndRow1] ndRow2 1 (by decide) rfl rfl).trans hsupp1
  have hsupp3 : supportAux #[row0, ndRow1, ndRow2, ndRow3] 3 = [] :=
    (supportAux_push_single_parent #[row0, ndRow1, ndRow2] ndRow3 2 (by decide) rfl rfl).trans hsupp2
  refine ⟨hobs, hsupp3, by decide, ?_⟩
  have hv := (observe_valid pureNDSetup
    [ { view := .flat, op := .hyp, inputs := [⟨.context, 2⟩, ⟨.number, 0⟩] }
    , { view := .frames, op := .proofLam, inputs := [⟨.context, 1⟩, ⟨.term, 0⟩, ⟨.proof, 1⟩] }
    , { view := .dag, op := .termLam, inputs := [⟨.context, 0⟩, ⟨.type, 0⟩, ⟨.proof, 2⟩] } ]
    hsetupValid).1
  rwa [hobs] at hv

/-! ## 7. Positive control: instantiated `source_to_live` completeness across all views -/

def emptyInUnivPf : Pf :=
  .termApp (.known univOfInHash) (.named emptyHash)

theorem source_proves_emptyInUniv :
    Proves s0.env 16 emptyCtx emptyInUnivPf emptyInUnivNorm := by
  have hknown : Proves env0 16 emptyCtx (.known univOfInHash) univOfInNorm :=
    .known (by decide) norm_univOfIn_env0
  have hty : inferTerm env0 0 [] (.named emptyHash) = some setTp := by decide
  exact .termApp hknown hty delta_empty_env0 norm_inst_emptyInUniv_env0

theorem source_to_live_emptyInUniv (v : View) :
    ∃ (s' : Store) (id : Nat) (row : ProofRow),
      LiveRun v s0 s' ∧ StoreExtends s0 s' ∧ s'.Valid ∧
      s'.proofs[id]? = some row ∧ row.context = emptyCtx ∧ row.proposition = emptyInUnivNorm :=
  source_to_live s0_valid (Nat.le_refl 16) (fun _ h => by cases h)
    source_proves_emptyInUniv ⟨0, by decide⟩ v

/-! ## 8. Negative controls: fuel exhaustion vs logical refusal separation -/

theorem fuel_exhaustion_is_incomplete_not_refused :
    checkNorm s0.env 0 redexEmpty = .error .incomplete ∧
    checkNorm s0.env 0 redexEmpty ≠ .error .refused ∧
    checkConv s0.env 0 redexEmpty (.named emptyHash) = .error .incomplete ∧
    checkConv s0.env 0 redexEmpty (.named emptyHash) ≠ .error .refused ∧
    checkConv s0.env 16 redexEmpty (.named emptyHash) = .ok (.prim 2) := by
  have hnorm0 : checkNorm s0.env 0 redexEmpty = .error .incomplete :=
    (checkNorm_incomplete_iff _ _ _).mpr norm_redexEmpty_fuel0
  have hconv0 : checkConv s0.env 0 redexEmpty (.named emptyHash) = .error .incomplete :=
    (checkConv_incomplete_iff _ _ _ _).mpr (Or.inl norm_redexEmpty_fuel0)
  have hconv16 : checkConv s0.env 16 redexEmpty (.named emptyHash) = .ok (.prim 2) :=
    (checkConv_ok_iff _ _ _ _ _).mpr ⟨norm_redexEmpty_env0, norm_empty_env0⟩
  refine ⟨hnorm0, ?_, hconv0, ?_, hconv16⟩
  · rw [hnorm0]; decide
  · rw [hconv0]; decide

theorem distinct_normals_refused_and_never_flip :
    checkConv s0.env 16 (.named emptyHash) (.app (.named univOfHash) (.named emptyHash)) =
      .error .refused ∧
    ∀ f n, checkConv s0.env f (.named emptyHash) (.app (.named univOfHash) (.named emptyHash)) ≠
      .ok n := by
  have href :
      checkConv s0.env 16 (.named emptyHash) (.app (.named univOfHash) (.named emptyHash)) =
        .error .refused :=
    (checkConv_refused_iff _ _ _ _).mpr
      ⟨.prim 2, .app (.prim 6) (.prim 2), by decide, norm_empty_env0, norm_univOfEmpty_env0⟩
  refine ⟨href, fun f n hok => ?_⟩
  exact checkConv_no_flip (env := s0.env)
    (lhs := .named emptyHash) (rhs := .app (.named univOfHash) (.named emptyHash)) hok href

private def lowFuelRedexStore : Store :=
  { s2 with fuel := 0, terms := #[.named emptyHash, redexEmptyInUniv] }

theorem store_operations_preserve_incomplete_on_fuel_exhaustion :
    let lowFuel : Store := { s2 with fuel := 0 }
    let (lowWithRedex, redexPropId) := lowFuel.internTerm redexEmptyInUniv
    lowWithRedex.assumeProp 0 redexPropId = .error .incomplete ∧
    lowWithRedex.assumeProp 0 redexPropId ≠ .error .refused ∧
    lowWithRedex.checkHandle 2 0 redexPropId = .error .incomplete ∧
    lowWithRedex.checkHandle 2 0 redexPropId ≠ .error .refused := by
  have hintern : ({ s2 with fuel := 0 } : Store).internTerm redexEmptyInUniv =
      (lowFuelRedexStore, 1) := by
    decide
  have hty : inferTerm env0 emptyCtx.typeDepth emptyCtx.terms redexEmptyInUniv = some .prop := by
    decide
  have hchk : checkProposition env0 emptyCtx.typeDepth emptyCtx.terms redexEmptyInUniv = true := by
    decide
  have hnorm0 : checkNorm env0 0 redexEmptyInUniv = .error .incomplete :=
    (checkNorm_incomplete_iff _ _ _).mpr norm_redexEmptyInUniv_fuel0
  have hassume : lowFuelRedexStore.assumeProp 0 1 = .error .incomplete := by
    have hc : lowFuelRedexStore.contexts[0]? = some emptyCtx := rfl
    have ht : lowFuelRedexStore.terms[1]? = some redexEmptyInUniv := rfl
    simp only [Store.assumeProp, hc, ht, show lowFuelRedexStore.env = env0 from rfl,
      show lowFuelRedexStore.fuel = 0 from rfl, hty, ↓reduceIte, hnorm0]
  have hcheck : lowFuelRedexStore.checkHandle 2 0 1 = .error .incomplete := by
    have hp : lowFuelRedexStore.proofs[2]? = some row2 := rfl
    have hc : lowFuelRedexStore.contexts[0]? = some emptyCtx := rfl
    have ht : lowFuelRedexStore.terms[1]? = some redexEmptyInUniv := rfl
    simp only [Store.checkHandle, hp, hc, ht, row2, show lowFuelRedexStore.env = env0 from rfl,
      show lowFuelRedexStore.fuel = 0 from rfl, hchk, and_self, ↓reduceIte, hnorm0]
  dsimp only
  rw [hintern]
  refine ⟨hassume, ?_, hcheck, ?_⟩
  · rw [hassume]; decide
  · rw [hcheck]; decide

/-! ## 9. Negative controls: authority, manifest, local-name, inference, and view refusals -/

def egalNoAxiomsAuthority : Authority :=
  { profile := .egal, parameters := [], known := [] }

def egalNoAxiomsManifest : HOTGManifest :=
  { authority := egalNoAxiomsAuthority
    initial := egalInitialEnv
    imports := egalUniverseItems }

private def sNoAx1 : Store :=
  { Store.empty egalNoAxiomsAuthority egalInitialEnv 16 with
    env := addTerm egalInitialEnv ⟨inHash, inTp, some (.prim 1)⟩ }

private def sNoAx2 : Store :=
  { sNoAx1 with env := addTerm sNoAx1.env ⟨emptyHash, emptyTp, some (.prim 2)⟩ }

private def sNoAx3 : Store :=
  { sNoAx2 with env := envPreGrant }

theorem manifest_authority_and_profile_refusals :
    loadManifest egalNoAxiomsManifest .egal egalUniverseItems 16 = .error .refused ∧
    loadManifest egalUniverseManifest .mizar egalUniverseItems 16 = .error .refused := by
  constructor
  · have h1 : (Store.empty egalNoAxiomsAuthority egalInitialEnv 16).admitItem
        (primAlias inHash 1 inTp) = .ok sNoAx1 := by decide
    have h2 : sNoAx1.admitItem (primAlias emptyHash 2 emptyTp) = .ok sNoAx2 := by decide
    have h3 : sNoAx2.admitItem (primAlias univOfHash 6 univOfTp) = .ok sNoAx3 := by decide
    have h4 : sNoAx3.admitItem (.known univOfInHash univOfInProp) = .error .refused := by
      simp [Store.admitItem, sNoAx3, sNoAx2, sNoAx1, Store.empty, egalNoAxiomsAuthority]
    simp [loadManifest, egalNoAxiomsManifest,
      show egalNoAxiomsAuthority.profile = .egal from rfl, egalUniverseItems,
      Store.admitAll, h1, h2, h3, h4]
  · simp [loadManifest, egalUniverseManifest, egalUniverseAuthority]

theorem local_name_content_hash_and_duplicate_refusals :
    isContentHash emptyHash = true ∧
    isContentHash univOfInHash = true ∧
    isContentHash "empty_in_its_universe" = false ∧
    s2.defineTerm emptyHash 0 = .error .refused ∧
    s3.publishTheorem univOfInHash 1 2 = .error .refused ∧
    s4.publishTheorem "empty_in_its_universe" 1 2 = .error .refused := by
  have h1 : isContentHash emptyHash = true := by decide
  have h2 : isContentHash univOfInHash = true := by decide
  have h3 : isContentHash "empty_in_its_universe" = false := by decide
  have hdup : envPub.lookupKnown? "empty_in_its_universe" = some emptyInUnivOfEmpty := by decide
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · simp [Store.defineTerm, h1]
  · simp [Store.publishTheorem, h2]
  · simp [Store.publishTheorem, h3, show s4.env = envPub from rfl, hdup]

private def sBadArgStore : Store :=
  { s2 with terms := #[.named emptyHash, .named inHash] }

private def sWrongClaimStore : Store :=
  { s2 with terms := #[.named emptyHash, emptyInEmpty] }

theorem inference_scope_and_claim_refusals :
    -- Ill-typed PTMAP: passing `In : set → set → prop` as argument where `set` is expected
    let (sBadArg, inId) := s2.internTerm (.named inHash)
    LiveGuestViews.invoke machine sBadArg .dag .termApp
      [⟨.context, 0⟩, ⟨.proof, 1⟩, ⟨.term, inId⟩] = .error .refused ∧
    -- KNOWN on non-published intermediate proof handle `2`
    LiveGuestViews.invoke machine s2 .flat .known
      [⟨.context, 0⟩, ⟨.proof, 2⟩] = .error .refused ∧
    -- TPLAM in a non-empty term context (context 1 of `pureNDSetup` has `x : set`)
    LiveGuestViews.invoke machine pureNDSetup .frames .typeLam
      [⟨.context, 1⟩, ⟨.proof, 0⟩] = .error .refused ∧
    -- PUBLISH on an open-context proof handle (HYP in context 2 of `pureNDSetup`)
    let resOpen := LiveGuestViews.invoke machine pureNDSetup .dag .hyp
      [⟨.context, 2⟩, ⟨.number, 0⟩]
    (match resOpen with
     | .ok (sOpen, openProofId) => sOpen.publishTheorem "bad_open" 0 openProofId = .error .refused
     | .error _ => False) ∧
    -- PUBLISH with a mismatched claim `Empty ∈ Empty`
    let (sWrongClaim, badClaimId) := s2.internTerm emptyInEmpty
    sWrongClaim.publishTheorem "bad_claim" badClaimId 2 = .error .refused := by
  have hbadArg : s2.internTerm (.named inHash) = (sBadArgStore, 1) := by decide
  have hwrongClaim : s2.internTerm emptyInEmpty = (sWrongClaimStore, 1) := by decide
  have hopen : LiveGuestViews.invoke machine pureNDSetup .dag .hyp
      [⟨.context, 2⟩, ⟨.number, 0⟩] = .ok (pureNDStep1, 1) := by
    rw [view_triangle]
    have hctx : pureNDSetup.contexts[2]? = some ctxXH := rfl
    have hget : ctxXH.hypotheses[0]? = some selfMemNorm := rfl
    simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue, hctx, hget]
    rfl
  dsimp only
  rw [hbadArg, hwrongClaim, hopen]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [view_triangle]
    have htyBad : inferTerm env0 emptyCtx.typeDepth emptyCtx.terms (.named inHash) = some inTp := by
      decide
    have hne : some inTp ≠ some setTp := by decide
    have hc : sBadArgStore.contexts[0]? = some emptyCtx := rfl
    have hp : sBadArgStore.proofs[1]? = some row1 := rfl
    have ht : sBadArgStore.terms[1]? = some (.named inHash) := rfl
    simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
      hc, hp, ht, row1, univOfInNorm, show sBadArgStore.env = env0 from rfl, htyBad, hne]
  · rw [view_triangle]
    have hc : s2.contexts[0]? = some emptyCtx := rfl
    have hp : s2.proofs[2]? = some row2 := rfl
    simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
      hc, hp, row2, ProofRule.publishedName?]
  · rw [view_triangle]
    have hc : pureNDSetup.contexts[1]? = some ctxX := rfl
    have hp : pureNDSetup.proofs[0]? = some row0 := rfl
    simp only [LiveGuestViews.direct, machine, signature, List.map, ↓reduceIte, issue,
      hc, hp, ctxX, emptyCtx, Context.termBinder]
    decide
  · have hguard : isContentHash "bad_open" = false ∧
        env0.lookupTerm? "bad_open" = none ∧ env0.lookupKnown? "bad_open" = none := by
      decide
    have ht : pureNDStep1.terms[0]? = some selfMemProp := rfl
    have hp : pureNDStep1.proofs[1]? = some ndRow1 := rfl
    simp only [Store.publishTheorem, show pureNDStep1.env = env0 from rfl, hguard, and_self,
      ↓reduceIte, ht, hp, ndRow1, ctxXH, ctxX, emptyCtx, Context.termBinder, Context.proofBinder]
    decide
  · have hguard : isContentHash "bad_claim" = false ∧
        env0.lookupTerm? "bad_claim" = none ∧ env0.lookupKnown? "bad_claim" = none := by
      decide
    have hchk : checkProposition env0 0 [] emptyInEmpty = true := by decide
    have hnormWrong : checkNorm env0 16 emptyInEmpty =
        .ok (.app (.app (.prim 1) (.prim 2)) (.prim 2)) :=
      (checkNorm_ok_iff _ _ _ _).mpr norm_emptyInEmpty_env0
    have hne : Tm.app (.app (.prim 1) (.prim 2)) (.prim 2) ≠ emptyInUnivNorm := by decide
    have ht : sWrongClaimStore.terms[1]? = some emptyInEmpty := rfl
    have hp : sWrongClaimStore.proofs[2]? = some row2 := rfl
    simp only [Store.publishTheorem, show sWrongClaimStore.env = env0 from rfl,
      show sWrongClaimStore.fuel = 16 from rfl, hguard, and_self, ↓reduceIte, ht, hp, row2,
      hchk, hnormWrong, hne]

theorem wrong_port_sort_refused_in_every_view (v : View) :
    LiveGuestViews.invoke machine s1 v .known [⟨.context, 0⟩, ⟨.term, 0⟩] = .error .refused := by
  rw [view_triangle]
  simp [LiveGuestViews.direct, machine, signature]

end Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls

end
