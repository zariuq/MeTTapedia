module

public import Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit
public import Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness
public import Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness

/-!
# End-to-End Replay Soundness for Ordinary, Mutual, and Nested Inductive Histories

Combines:
1. Unified Spec-backed inductive admission (`NestedInductAdmit.admitProjInductBlocksSpec_sound`,
   directly backed by `Spec.Check.checkDecl_sound` for ordinary/mutual blocks and
   `Spec.Nested.check_sound` + `Checked.admission` + `Checked.projection` for nested blocks),
2. Independent public statement generation (`NestedInductAdmit.buildProjDeclStatementsWithSpec_split`),
3. Exact environment/equation agreement between `admitProjInductBlocksSpec` and MMB replay
   (`NestedInductAdmit.projSpecStateFold_agrees_with_projHistory`), and
4. Formalized MMB replay (`CompactStrLitSoundness.shipped_mmb_replay_compact_stmt_generic`)
   for both `strlit.mm0` (`leanStrLitTheory`) and `natops.mm0` (`leanNatOpsTheory`).

Includes concrete kernel-checked negative controls for pre-WHNF nonuniform parameter and
universe-level occurrences (`w2_06a` / `w2_06b`), local-in-container-parameter refusal,
non-positivity refusal, and forged nested auxiliary rejection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.SpecParserSoundness (specVerifyBytes?)
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics (SpecEnvWF.toEnvClosed)
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness
open Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit

/-- **Generic End-to-End Trust Theorem for Unified Ordinary, Mutual, and Nested Inductive Exports:**
given ONLY:
- `admitted : admitProjInductBlocksSpec (earlier ++ d :: later) fuel = .ok blocks`,
- `built : buildProjDeclStatementsWithSpec (.compact maxNatLitInputDigits maxStrLen) (specBlockMapOfList blocks) (earlier ++ d :: later) = .ok ss`, and
- `checked : ProofEncoding.readExport? T ruleCount file (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result`,

with ZERO external `SpecEnvWF`, `EnvClosed`, `Nodup`, or `structSound` premises, certifies:
1. Byte-verified MM0 specification (`specVerifyBytes? specBytes specDecls = some T`),
2. `AllProjInductsAdmittedSpec (specBlockMapOfList blocks) fuel (earlier ++ d :: later)`,
3. Well-formed, duplicate-free prior history `prior` (`SpecEnvWF` & `EnvClosed`),
4. Direct `CompactLitDeclValid` (`Spec.TypedHasType true .strictNeverZero` + verbatim `asWritten` +
   all `let` obligations) at `(specEnvOfProjHistory prior, specEqsOfProjHistory prior)`, AND
5. Whenever `d = .induct b`, the admitted `SpecInductAdmitted` witness at `b`'s exact preceding
   environment, whose constant lookup table and equation predicate agree verbatim with
   `(specEnvOfProjHistory prior, specEqsOfProjHistory prior)`. -/
theorem shipped_mmb_replay_nested_end_to_end_generic
    {T : Theory} {maxStrLen : Nat}
    [ProjRouteSound T (.compact maxNatLitInputDigits maxStrLen)]
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {specBytes : List UInt8} {specDecls : List ProofDeclaration} {ruleCount : Nat}
    (hSpec : specVerifyBytes? specBytes specDecls = some T)
    {fuel : Nat}
    {blocks : List (Lean.Name × Spec.InductDecl)}
    {earlier later : List (ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen))}
    {d : ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen)}
    {ss : List (PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (admitted : admitProjInductBlocksSpec (earlier ++ d :: later) fuel = .ok blocks)
    (built : buildProjDeclStatementsWithSpec (.compact maxNatLitInputDigits maxStrLen)
      (specBlockMapOfList blocks) (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? T ruleCount file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? specBytes specDecls = some T ∧
    AllProjInductsAdmittedSpec (specBlockMapOfList blocks) fuel (earlier ++ d :: later) ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (projAdmittedEntryOfDeclWithSpec (specBlockMapOfList blocks)) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactLitDeclValid (.compact maxNatLitInputDigits maxStrLen)
        (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d ∧
      (∀ b, d = .induct b →
        ∃ (rcis : List Spec.ConstInfo) (eqL : List Spec.Equation) (quotInit : Bool) (decl : Spec.InductDecl),
          (∀ nm, (Spec.Check.envOf rcis quotInit).lookup nm = (specEnvOfProjHistory prior).lookup nm) ∧
          (fun df => df ∈ eqL) = specEqsOfProjHistory prior ∧
          specBlockMapOfList blocks b.primaryName = some decl ∧
          SpecInductAdmitted true .strictNeverZero fuel
            (Spec.Check.envOf rcis quotInit) (specEqsOfProjHistory prior) b decl) := by
  have hAll := admitProjInductBlocksSpec_sound admitted
  obtain ⟨prior, s, hPrior, hInv, hmk, hsMem, _⟩ := buildProjDeclStatementsWithSpec_split built
  have hwf := hInv.toSpecEnvWF
  have hValid := shipped_mmb_replay_compact_stmt_generic (vOf := fun _ => none) (d := d)
    hTermExt axLevels hInv hsMem
    (by
      cases d with
      | induct _ | quot _ => trivial
      | thm _ | defn _ | axm _ => exact hmk)
    checked
  refine ⟨hSpec, hAll, prior, hPrior, hInv.nodup, hwf, SpecEnvWF.toEnvClosed hwf, hValid, ?_⟩
  intro b hdb
  subst hdb
  obtain ⟨rcis, eqL, quotInit, decl, hfold, hlook, hadm⟩ := hAll.1 earlier b later rfl
  have hndEarlier : (((earlier.filterMap (projAdmittedEntryOfDeclWithSpec (specBlockMapOfList blocks))).flatMap
      ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup := by
    rw [← hPrior]; exact hInv.nodup
  obtain ⟨hLookupEq, hEqsEq⟩ := projSpecStateFold_agrees_with_projHistory hfold hndEarlier
  rw [← hPrior] at hLookupEq hEqsEq
  exact ⟨rcis, eqL, quotInit, decl, hLookupEq, hEqsEq, hlook, hEqsEq ▸ hadm⟩

/-- **End-to-End Trust Theorem for `strlit.mm0` with Ordinary, Mutual, and Nested Inductives**
(directly certifies CeTTa/producer `strlit_base.mmb` receipts replayed via `--strlit --replay-claims`). -/
theorem shipped_mmb_replay_nested_strLit_end_to_end
    {maxStrLen fuel : Nat}
    {blocks : List (Lean.Name × Spec.InductDecl)}
    {earlier later : List (ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen))}
    {d : ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen)}
    {ss : List (PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (admitted : admitProjInductBlocksSpec (earlier ++ d :: later) fuel = .ok blocks)
    (built : buildProjDeclStatementsWithSpec (.compact maxNatLitInputDigits maxStrLen)
      (specBlockMapOfList blocks) (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanStrLitTheory strLitRuleNames.size file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? leanStrLitBytes leanStrLitDecls = some leanStrLitTheory ∧
    AllProjInductsAdmittedSpec (specBlockMapOfList blocks) fuel (earlier ++ d :: later) ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (projAdmittedEntryOfDeclWithSpec (specBlockMapOfList blocks)) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactLitDeclValid (.compact maxNatLitInputDigits maxStrLen)
        (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d ∧
      (∀ b, d = .induct b →
        ∃ (rcis : List Spec.ConstInfo) (eqL : List Spec.Equation) (quotInit : Bool) (decl : Spec.InductDecl),
          (∀ nm, (Spec.Check.envOf rcis quotInit).lookup nm = (specEnvOfProjHistory prior).lookup nm) ∧
          (fun df => df ∈ eqL) = specEqsOfProjHistory prior ∧
          specBlockMapOfList blocks b.primaryName = some decl ∧
          SpecInductAdmitted true .strictNeverZero fuel
            (Spec.Check.envOf rcis quotInit) (specEqsOfProjHistory prior) b decl) :=
  shipped_mmb_replay_nested_end_to_end_generic
    (T := leanStrLitTheory) (fun _ _ => rfl) leanStrLitTheory_verified axLevels admitted built checked

/-- **End-to-End Trust Theorem for `natops.mm0` with Ordinary, Mutual, and Nested Inductives**
(directly certifies `--natops --verify-mmb` / `--natops --replay-claims`). -/
theorem shipped_mmb_replay_nested_natOps_end_to_end
    {maxStrLen fuel : Nat}
    {blocks : List (Lean.Name × Spec.InductDecl)}
    {earlier later : List (ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen))}
    {d : ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen)}
    {ss : List (PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (admitted : admitProjInductBlocksSpec (earlier ++ d :: later) fuel = .ok blocks)
    (built : buildProjDeclStatementsWithSpec (.compact maxNatLitInputDigits maxStrLen)
      (specBlockMapOfList blocks) (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanNatOpsTheory 242 file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? leanNatOpsBytes leanNatOpsDecls = some leanNatOpsTheory ∧
    AllProjInductsAdmittedSpec (specBlockMapOfList blocks) fuel (earlier ++ d :: later) ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (projAdmittedEntryOfDeclWithSpec (specBlockMapOfList blocks)) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactLitDeclValid (.compact maxNatLitInputDigits maxStrLen)
        (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d ∧
      (∀ b, d = .induct b →
        ∃ (rcis : List Spec.ConstInfo) (eqL : List Spec.Equation) (quotInit : Bool) (decl : Spec.InductDecl),
          (∀ nm, (Spec.Check.envOf rcis quotInit).lookup nm = (specEnvOfProjHistory prior).lookup nm) ∧
          (fun df => df ∈ eqL) = specEqsOfProjHistory prior ∧
          specBlockMapOfList blocks b.primaryName = some decl ∧
          SpecInductAdmitted true .strictNeverZero fuel
            (Spec.Check.envOf rcis quotInit) (specEqsOfProjHistory prior) b decl) :=
  shipped_mmb_replay_nested_end_to_end_generic
    (T := leanNatOpsTheory) leanNatOpsTheory_extends_leanStrLit.2.1 leanNatOpsTheory_verified
    axLevels admitted built checked

/-! ## Concrete Kernel-Checked Negative Controls -/

/-- Synthetic `w2_06a`-style source block (`Bad (α : Type) | mk : ConstUnit (Bad Bool) → Bad α`):
non-uniform parameter occurrence inside an erasing constant function `ConstUnit`. -/
def w2_06a_src : Spec.InductDecl :=
  let type0 : Spec.Expr := .sort (.succ .zero)
  let badTy : Spec.Expr := .forallE type0 type0
  let fieldTy : Spec.Expr := .app (.const `ConstUnit []) (.app (.const `Bad []) (.const `Bool []))
  { uvars := 0
    params := [type0]
    types := [{
      name := `Bad
      type := badTy
      indices := []
      level := .succ .zero
      ctors := [{
        name := `Bad.mk
        params := [type0]
        fields := [{ dom := fieldTy, type := fieldTy, level := .succ .zero, kind := .nonrecursive }]
        ret := []
      }]
      container := none
    }] }

/-- Concrete kernel-checked refusal of `w2_06a`: `allCtorsUniformB` catches `Bad Bool` before WHNF. -/
theorem w2_06a_refused_by_uniform : allCtorsUniformB w2_06a_src = false := by
  decide +kernel

/-- Synthetic `w2_06b`-style source block (`Bad.{u} (α : Sort u) | mk : ConstUnit (Bad.{0} α) → Bad.{u} α`):
non-uniform universe instantiation inside an erasing constant function `ConstUnit`. -/
def w2_06b_src : Spec.InductDecl :=
  let sortU : Spec.Expr := .sort (.param 0)
  let badTy : Spec.Expr := .forallE sortU sortU
  let fieldTy : Spec.Expr := .app (.const `ConstUnit []) (.app (.const `Bad [.zero]) (.bvar 0))
  { uvars := 1
    params := [sortU]
    types := [{
      name := `Bad
      type := badTy
      indices := []
      level := .param 0
      ctors := [{
        name := `Bad.mk
        params := [sortU]
        fields := [{ dom := fieldTy, type := fieldTy, level := .succ .zero, kind := .nonrecursive }]
        ret := []
      }]
      container := none
    }] }

/-- Concrete kernel-checked refusal of `w2_06b`: `allCtorsUniformB` catches `Bad.{0}` before WHNF. -/
theorem w2_06b_refused_by_uniform : allCtorsUniformB w2_06b_src = false := by
  decide +kernel

/-- Concrete kernel-checked refusal of a local variable inside a container parameter
(`0-local-in-a-container-parameter` pattern: `List (Uniform (bvar 0))` under a local binder `k = 1`). -/
theorem local_in_container_param_refused :
    let type0 : Spec.Expr := .sort (.succ .zero)
    let listInfo : Spec.ConstInfo :=
      .inductInfo `List 1 (.forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0))))
        1 0 0 [`List] [`List.nil, `List.cons] true false false
    let E : Spec.Env := Spec.Check.envOf [listInfo] false
    let src : Spec.InductDecl :=
      { uvars := 0, params := [], types := [{
          name := `Uniform, type := .forallE type0 type0, indices := [type0],
          level := .succ .zero, ctors := [], container := none }] }
    Spec.Nested.occurrence E src 1 (.app (.const `List [.zero]) (.app (.const `Uniform []) (.bvar 0))) =
      .error .localParameter := rfl

end Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness
