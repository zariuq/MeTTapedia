module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PolicyCorrespondence
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorArticle
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Deriving installed signatures from an ordered prefix of reference publications

This module closes the inductive-layout boundary for the three canonical Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) plus `DeclareQuotient`
without assuming layout-bridge hypotheses (`layoutEq` / `layoutPremises` /
`layoutNonempty`):

* **Actual exported inductive shapes (`PublicHeader.render` & `MemberRendering.rows`)**:
  proves that the canonical `Spec` inductive declarations `Spec.eqDecl`,
  `Spec.StdAxioms.iffDecl`, and `nonemptyDecl` literally export `eqHeader` /
  `[eqFamily]` (`eqScheme`), `iffHeader` / `[iffFamily etaFlag]` (`iffScheme`),
  and `nonemptyHeader` / `[nonemptyFamily]` (`nonemptyScheme`) under any
  scope matching the universe parameters (including any `ArticleEncoding.Faithful`
  vocabulary), preserving names, original universe arity (`1, 0, 1`), and
  original binder context.
* **Ordered prefix of reference publications (`PubStep` / `PubPrefix`)**:
  defines an explicit, purely syntactic input map per publication step
  (ordinary `ArticleEncoding.Emits`, inductive `ConstructorArticle.Input` +
  `Spec.Block.blockInfos`, `DeclareQuotient`, and arbitrary later valid
  `Revision.Grows` additions) with ZERO semantic "installed" assumptions baked in.
* **Derived installed signatures & persistence through later additions**:
  derives `SafeEqDecl`, `IffInstalled`, `NonemptyInstalled`, `Revision.Installed`,
  `EqAllowedAt _ .safe`, visibility (`t.visible.lookup` across both `.v436` and
  `.v438`'s `hideProofs`), safety (`Spec.constAllowed .safe`), `ConstantTable.Available`,
  and authored library membership `(sym, S) ∈ old` directly from an ordered prefix,
  and proves persistence of all of them through arbitrary later additions.
* **Zero-layout, zero-manual-policy admission theorems & controls**:
  composes `InstalledSignatures` with `PolicyCorrespondence` for `DeclareQuotient`,
  `Quot.sound`, `propext`, and `Classical.choice` across both `.v436` and `.v438`,
  together with positive concrete prefix witnesses from `Env.empty` and refusal
  controls (unsafe `Eq`/`Iff`/`Nonempty` blocks and duplicate quotient installation).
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
open AppliedFamily (field)
open Elimination (under oneAt)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open InductiveAdmission (declaration)
open Ordinary (From params)
open DeclarationOrder (Library Allows)
open Files (Names Issued)
open QuotientAgreement (answer)
open QuotientMembers (soundType write_soundType)
open QuotientReduction (EqAllowedAt)
open QuotientAdmission (nameConst u0 eqBlock eqScheme eqHeader eqFamily
  eqBlock_eq_body eqHeader_block_eq_scheme turn_one_eq_self
  SafeEqDecl quotient_step_v438 quotient_step_v436 quotSound_step_v438 quotSound_step_v436
  equalClasses_for_published_quotient)
open PropextAdmission (iffScheme iffHeader iffFamily iffHeader_block_eq_scheme
  propextType PropextScope write_propextType turn_zero_eq_self
  propextType_levelWF propext_step_v438 propext_step_v436)
open ChoiceAdmission (nonemptyScheme nonemptyHeader nonemptyFamily nonemptyHeader_block_eq_scheme
  choiceType ChoiceScope write_choiceType choiceType_levelWF
  choice_step_v438 choice_step_v436)
open PolicyCorrespondence (specPolicyOf sessionPolicyOf PolicyLe
  derived_perm_propext derived_perm_choice derived_perm_sound)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace InstalledSignatures

/-! ## Canonical `Nonempty` inductive declaration and block record checks -/

section CanonicalDecls

set_option smartUnfolding true

/-- Lean's `Nonempty`: `inductive Nonempty.{u} (α : Sort u) : Prop | intro (val : α) : Nonempty α`. -/
def nonemptyDecl : InductDecl where
  uvars := 1
  params := [.sort (.param 0)]
  types := [{ name := nonemptyName,
              type := canonicalNonemptyType,
              indices := [],
              level := .zero,
              ctors := [⟨nonemptyIntroName, [.sort (.param 0)],
                [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], []⟩] }]

theorem nonempty_names (isUnsafe : Bool) :
    (Block.blockInfos nonemptyDecl isUnsafe).map ConstInfo.name =
      [nonemptyName, nonemptyIntroName, Lean4Lean.recName nonemptyName] := rfl

theorem nonempty_nodup (isUnsafe : Bool) :
    ((Block.blockInfos nonemptyDecl isUnsafe).map ConstInfo.name).Nodup := by
  rw [nonempty_names]
  simp [nonemptyName, nonemptyIntroName, Lean4Lean.recName]

theorem eq_block_lookup_induct {E : Spec.Env} {isUnsafe : Bool}
    (hNodup : ((Block.blockInfos eqDecl isUnsafe).map ConstInfo.name).Nodup) :
    ((Block.blockInfos eqDecl isUnsafe).foldl Env.extend E).lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false isUnsafe) := by
  refine (Env.lookup_foldl_extend_of_mem (E := E) hNodup
    (ci := Block.typeInfo eqDecl isUnsafe (eqDecl.types.head (by simp [eqDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  cases isUnsafe <;> rfl

theorem eq_block_lookup_refl {E : Spec.Env} {isUnsafe : Bool}
    (hNodup : ((Block.blockInfos eqDecl isUnsafe).map ConstInfo.name).Nodup) :
    ((Block.blockInfos eqDecl isUnsafe).foldl Env.extend E).lookup eqReflName =
      some (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 isUnsafe) := by
  refine (Env.lookup_foldl_extend_of_mem (E := E) hNodup
    (ci := Block.ctorInfo eqDecl isUnsafe 0 ⟨eqReflName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Spec.Constructor => Block.ctorInfo eqDecl isUnsafe p.1 p.2)
      (a := (0, ⟨eqReflName, [.sort (.param 0), .bvar 0], [], [.bvar 0]⟩))
      (by simp [eqDecl, InductDecl.ctors, InductDecl.norig]))))).trans ?_
  cases isUnsafe <;> rfl

theorem iff_block_lookup_induct {E : Spec.Env} {isUnsafe : Bool}
    (hNodup : ((Block.blockInfos StdAxioms.iffDecl isUnsafe).map ConstInfo.name).Nodup) :
    ((Block.blockInfos StdAxioms.iffDecl isUnsafe).foldl Env.extend E).lookup iffName =
      some (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName] false false isUnsafe) := by
  refine (Env.lookup_foldl_extend_of_mem (E := E) hNodup
    (ci := Block.typeInfo StdAxioms.iffDecl isUnsafe
      (StdAxioms.iffDecl.types.head (by simp [StdAxioms.iffDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  cases isUnsafe <;> rfl

theorem iff_block_lookup_intro {E : Spec.Env} {isUnsafe : Bool}
    (hNodup : ((Block.blockInfos StdAxioms.iffDecl isUnsafe).map ConstInfo.name).Nodup) :
    ((Block.blockInfos StdAxioms.iffDecl isUnsafe).foldl Env.extend E).lookup iffIntroName =
      some (.ctorInfo iffIntroName 0 canonicalIffIntroType iffName 0 2 2 isUnsafe) := by
  refine (Env.lookup_foldl_extend_of_mem (E := E) hNodup
    (ci := Block.ctorInfo StdAxioms.iffDecl isUnsafe 0 ⟨iffIntroName, [.sort .zero, .sort .zero],
      [⟨.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 1), .zero, .nonrecursive⟩,
       ⟨.forallE (.bvar 1) (.bvar 3), .forallE (.bvar 1) (.bvar 3), .zero, .nonrecursive⟩], []⟩)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Spec.Constructor => Block.ctorInfo StdAxioms.iffDecl isUnsafe p.1 p.2)
      (a := (0, ⟨iffIntroName, [.sort .zero, .sort .zero],
        [⟨.forallE (.bvar 1) (.bvar 1), .forallE (.bvar 1) (.bvar 1), .zero, .nonrecursive⟩,
         ⟨.forallE (.bvar 1) (.bvar 3), .forallE (.bvar 1) (.bvar 3), .zero, .nonrecursive⟩], []⟩))
      (by simp [StdAxioms.iffDecl, InductDecl.ctors, InductDecl.norig]))))).trans ?_
  cases isUnsafe <;> rfl

theorem nonempty_block_lookup_induct {E : Spec.Env} {isUnsafe : Bool}
    (hNodup : ((Block.blockInfos nonemptyDecl isUnsafe).map ConstInfo.name).Nodup) :
    ((Block.blockInfos nonemptyDecl isUnsafe).foldl Env.extend E).lookup nonemptyName =
      some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false isUnsafe) := by
  refine (Env.lookup_foldl_extend_of_mem (E := E) hNodup
    (ci := Block.typeInfo nonemptyDecl isUnsafe
      (nonemptyDecl.types.head (by simp [nonemptyDecl])))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_cons_self (l := [])))))).trans ?_
  cases isUnsafe <;> rfl

theorem nonempty_block_lookup_intro {E : Spec.Env} {isUnsafe : Bool}
    (hNodup : ((Block.blockInfos nonemptyDecl isUnsafe).map ConstInfo.name).Nodup) :
    ((Block.blockInfos nonemptyDecl isUnsafe).foldl Env.extend E).lookup nonemptyIntroName =
      some (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType nonemptyName 0 1 1 isUnsafe) := by
  refine (Env.lookup_foldl_extend_of_mem (E := E) hNodup
    (ci := Block.ctorInfo nonemptyDecl isUnsafe 0 ⟨nonemptyIntroName, [.sort (.param 0)],
      [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], []⟩)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Spec.Constructor => Block.ctorInfo nonemptyDecl isUnsafe p.1 p.2)
      (a := (0, ⟨nonemptyIntroName, [.sort (.param 0)],
        [⟨.bvar 0, .bvar 0, .param 0, .nonrecursive⟩], []⟩))
      (by simp [nonemptyDecl, InductDecl.ctors, InductDecl.norig]))))).trans ?_
  cases isUnsafe <;> rfl

/-- Safe (`isUnsafe = false`) `eqDecl` installation directly yields `SafeEqDecl`. -/
theorem eq_block_safeEqDecl {E : Spec.Env}
    (hNodup : ((Block.blockInfos eqDecl false).map ConstInfo.name).Nodup) :
    SafeEqDecl ((Block.blockInfos eqDecl false).foldl Env.extend E) :=
  ⟨2, 1, 0, [eqName], eqReflName, false, false, eq_block_lookup_induct hNodup,
    .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false,
    eq_block_lookup_refl hNodup, Nat.zero_lt_one, rfl⟩

/-- Safe (`isUnsafe = false`) `iffDecl` installation directly yields `IffInstalled`. -/
theorem iff_block_installed {E : Spec.Env}
    (hNodup : ((Block.blockInfos StdAxioms.iffDecl false).map ConstInfo.name).Nodup) :
    IffInstalled ((Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend E) :=
  ⟨iff_block_lookup_induct hNodup, iff_block_lookup_intro hNodup⟩

/-- Safe (`isUnsafe = false`) `nonemptyDecl` installation directly yields `NonemptyInstalled`. -/
theorem nonempty_block_installed {E : Spec.Env}
    (hNodup : ((Block.blockInfos nonemptyDecl false).map ConstInfo.name).Nodup) :
    NonemptyInstalled ((Block.blockInfos nonemptyDecl false).foldl Env.extend E) :=
  ⟨nonempty_block_lookup_induct hNodup, nonempty_block_lookup_intro hNodup⟩

end CanonicalDecls

/-! ## Actual exported shapes (`PublicHeader.render` & `MemberRendering.rows`) -/

section ExportedShapes

set_option smartUnfolding true

variable {N : Type}

/-- `Spec.eqDecl` exports `eqHeader` and `[eqFamily]` literally under any scope mapping
`.zero ↦ zeroAt` and `.param 0 ↦ u0`, hence `HeaderArticle.block` produces `eqScheme`. -/
theorem eqDecl_exports_eqScheme (sc : FieldIndices.Scope (Names N) (params 1))
    (h0 : sc.universeAt .zero = zeroAt noSorts)
    (hp0 : sc.universeAt (.param 0) = u0)
    (E : T (Names N) [] elimination) (r : T (Names N) [] recTy) :
    PublicHeader.render sc eqDecl = some ⟨_, eqHeader (N := N)⟩ ∧
    MemberRendering.rows (HeaderScope.push (eqHeader (N := N)) sc)
      (HeaderScope.owners (eqHeader (N := N))) (fun _ => none) eqDecl = some [eqFamily] ∧
    HeaderArticle.block (zeroAt noSorts)
      (weaken (S := ParameterTerms Terms (Names N)) E : T (Names N) (params 1) elimination)
      (weaken (S := ParameterTerms Terms (Names N)) r : T (Names N) (params 1) recTy)
      (eqHeader (N := N)) [eqFamily] = eqScheme E r := by
  refine ⟨?_, rfl, eqHeader_block_eq_scheme E r⟩
  change some (Sigma.mk _ (FormationSpine.Header.parameter (sortAt noSorts (sc.universeAt (.param 0)))
    (FormationSpine.Header.parameter (.var .zero)
      (FormationSpine.Header.former
        (field (.var (.succ .zero)) (sortAt noSorts (under (under (under (sc.universeAt .zero))))))
        .stop)))) = some (Sigma.mk _ eqHeader)
  rw [hp0, h0]; rfl

/-- `Spec.StdAxioms.iffDecl` exports `iffHeader` and `[iffFamily etaFlag]` literally under any
scope mapping `.zero ↦ zeroAt`, hence `HeaderArticle.block` produces `iffScheme`. -/
theorem iffDecl_exports_iffScheme (sc : FieldIndices.Scope (Names N) (params 0))
    (h0 : sc.universeAt .zero = zeroAt noSorts)
    (etaFlag : Bool) (D : T (Names N) (params 0) elimination) (s : T (Names N) (params 0) recTy) :
    PublicHeader.render sc StdAxioms.iffDecl = some ⟨_, iffHeader (N := N)⟩ ∧
    MemberRendering.rows (HeaderScope.push (iffHeader (N := N)) sc)
      (HeaderScope.owners (iffHeader (N := N))) (fun _ => some etaFlag) StdAxioms.iffDecl =
      some [iffFamily etaFlag] ∧
    HeaderArticle.block (U := 0) (zeroAt noSorts) D s (iffHeader (N := N)) [iffFamily etaFlag] =
      iffScheme (ConstructorLookup.flag etaFlag) D s := by
  refine ⟨?_, rfl, iffHeader_block_eq_scheme etaFlag D s⟩
  change some (Sigma.mk _ (FormationSpine.Header.parameter (sortAt noSorts (sc.universeAt .zero))
    (FormationSpine.Header.parameter (sortAt noSorts (under (sc.universeAt .zero)))
      (FormationSpine.Header.former (sortAt noSorts (under (under (sc.universeAt .zero))))
        .stop)))) = some (Sigma.mk _ iffHeader)
  rw [h0]; rfl

/-- `nonemptyDecl` exports `nonemptyHeader` and `[nonemptyFamily]` literally under any scope
mapping `.zero ↦ zeroAt` and `.param 0 ↦ u0`, hence `HeaderArticle.block` produces
`LevelTransport.publish (nonemptyScheme u0 E r)`. -/
theorem nonemptyDecl_exports_nonemptyScheme (sc : FieldIndices.Scope (Names N) (params 1))
    (h0 : sc.universeAt .zero = zeroAt noSorts)
    (hp0 : sc.universeAt (.param 0) = u0)
    (E : T (Names N) (params 1) elimination) (r : T (Names N) (params 1) recTy) :
    PublicHeader.render sc nonemptyDecl = some ⟨_, nonemptyHeader (N := N)⟩ ∧
    MemberRendering.rows (HeaderScope.push (nonemptyHeader (N := N)) sc)
      (HeaderScope.owners (nonemptyHeader (N := N))) (fun _ => none) nonemptyDecl =
      some [nonemptyFamily] ∧
    HeaderArticle.block (U := 1) (zeroAt noSorts) E r (nonemptyHeader (N := N)) [nonemptyFamily] =
      LevelTransport.publish (n := 1) (nonemptyScheme u0 E r) := by
  refine ⟨?_, rfl, nonemptyHeader_block_eq_scheme E r⟩
  change some (Sigma.mk _ (FormationSpine.Header.parameter (sortAt noSorts (sc.universeAt (.param 0)))
    (FormationSpine.Header.former (sortAt noSorts (under (sc.universeAt .zero)))
      .stop))) = some (Sigma.mk _ nonemptyHeader)
  rw [hp0, h0]; rfl

/-- Any `ArticleEncoding.Faithful` vocabulary maps `.zero ↦ zeroAt` and `.param 0 ↦ u0`
at its universe arities, so `eqDecl`, `iffDecl`, and `nonemptyDecl` automatically export
their exact authored shapes under every faithful vocabulary. -/
theorem faithful_universe_zero {M : Places N} {external : Name → N}
    {env : ArticleEncoding.Vocabulary N} (aligned : ArticleEncoding.Faithful M external env)
    (U : Nat) : (env U).universeAt .zero = zeroAt noSorts :=
  (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
    ((aligned U).levels .zero trivial)

theorem faithful_universe_param0 {M : Places N} {external : Name → N}
    {env : ArticleEncoding.Vocabulary N} (aligned : ArticleEncoding.Faithful M external env) :
    (env 1).universeAt (.param 0) = u0 :=
  (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
    ((aligned 1).levels (.param 0) (by decide))

end ExportedShapes

/-! ## Ordered prefix of reference publications & persistence through later additions -/

section OrderedPrefix

set_option smartUnfolding true

variable {N : Type}

/-- State of an ordered publication prefix: the authored library `old`, the visible
constant table `D`, and the reference `Spec.Revision.Theory` `t`. -/
structure PrefixState (N : Type) where
  old : Library N
  table : ConstantTable.Table
  theory : Revision.Theory

/-- **Explicit purely syntactic publication step** in an ordered prefix:
no semantic "installed" or "layout" hypotheses are assumed.
* `ordinary`: safe ordinary declaration via `ArticleEncoding.Emits` + `OrdinaryLine.Spelling`.
* `inductiveBlock`: inductive block `d` via purely syntactic `PublicHeader.render` and
  `MemberRendering.rows` + `Spec.Block.blockInfos d isUnsafe` freshness/`Nodup` + `Revision.Grows`.
* `quotient`: quotient publication via `Ready` + `Revision.addQuotient`.
* `laterGrows`: any later valid `Revision.Grows` addition (ordinary defs, theorems, opaques,
  axioms, mutual defs, later inductives, or further steps). -/
inductive PubStep (M : Places N) (env : ArticleEncoding.Vocabulary N)
    (external : Name → N) (refer : N → Name) :
    PrefixState N → PrefixState N → Prop
  | ordinary {st : PrefixState N} {c : N} {S : Files.Says N} {ci : ConstInfo} :
      c ∉ st.old.map Prod.fst →
      st.theory.env.lookup ci.name = none →
      ci.name = refer c →
      ArticleEncoding.Emits env external refer ci S →
      OrdinaryLine.Spelling st.table (refer c) (FirstFamily.code M S) ci →
      PubStep M env external refer st
        ⟨(c, S) :: st.old, ConstantTable.extend st.table (M.number c) (Publication.entry ci),
          st.theory.append [ci]⟩
  | inductiveBlock {st : PrefixState N} {c : N} {d : InductDecl} {isUnsafe : Bool}
      {l : T (Names N) (params d.uvars) level}
      {e : T (Names N) (params d.uvars) elimination}
      {r : T (Names N) (params d.uvars) recTy}
      {Δ : List (Ty H Empty)}
      {h : FormationSpine.Header (Names N) (params d.uvars) Δ}
      {members : List (InductiveFiles.Family (Names N) Δ)}
      {mark : Nat → Option Bool} {t' : Revision.Theory} :
      c ∉ st.old.map Prod.fst →
      (∀ ci ∈ Block.blockInfos d isUnsafe, st.theory.env.lookup ci.name = none) →
      ((Block.blockInfos d isUnsafe).map ConstInfo.name).Nodup →
      PublicHeader.render (env d.uvars) d = some ⟨Δ, h⟩ →
      MemberRendering.rows (HeaderScope.push h (env d.uvars)) (HeaderScope.owners h) mark d =
        some members →
      t'.env = (Block.blockInfos d isUnsafe).foldl Env.extend st.theory.env →
      Revision.Grows st.theory t' →
      PubStep M env external refer st
        ⟨(c, HeaderArticle.block l e r h members) :: st.old, st.table, t'⟩
  | quotient {st : PrefixState N} {c eSym : N} {rev : Revision} :
      c ∉ st.old.map Prod.fst →
      st.theory.revision.Ready st.theory.env →
      st.theory.revision = rev →
      PubStep M env external refer st
        ⟨(c, LevelTransport.publish (n := 1)
          (QuotientMembers.quotientScheme (declared (nameConst eSym)) u0 rev)) :: st.old,
         st.table, Revision.addQuotient st.theory⟩
  | laterGrows {st : PrefixState N} {t' : Revision.Theory} :
      Revision.Grows st.theory t' →
      PubStep M env external refer st ⟨st.old, st.table, t'⟩

/-- An ordered prefix of reference publications from `st₀` to `st`. -/
abbrev PubPrefix (M : Places N) (env : ArticleEncoding.Vocabulary N)
    (external : Name → N) (refer : N → Name) :
    PrefixState N → PrefixState N → Prop :=
  Relation.ReflTransGen (PubStep M env external refer)

variable {M : Places N} {env : ArticleEncoding.Vocabulary N}
    {external : Name → N} {refer : N → Name}

/-- Every single `PubStep` grows the reference theory (`Revision.Grows`), preserves prior
authored publications, and preserves `ConstantTable.Available`. -/
theorem PubStep.grows {st st' : PrefixState N}
    (h : PubStep M env external refer st st') : Revision.Grows st.theory st'.theory := by
  cases h with
  | ordinary _ hFresh _ _ _ => exact Spec.OrdinaryHistory.growth hFresh
  | inductiveBlock _ _ _ _ _ _ hG => exact hG
  | quotient _ hRdy _ => exact (Revision.quotientGrows hRdy).trans (Revision.Theory.grows_register ..)
  | laterGrows hG => exact hG

theorem PubStep.mem_old {st st' : PrefixState N}
    (h : PubStep M env external refer st st') {x : N × Files.Says N} (hx : x ∈ st.old) :
    x ∈ st'.old := by
  cases h with
  | ordinary | inductiveBlock | quotient => exact List.mem_cons_of_mem _ hx
  | laterGrows => exact hx

theorem PubStep.available {st st' : PrefixState N}
    (h : PubStep M env external refer st st')
    (avail : ConstantTable.Available st.table st.theory .safe) :
    ConstantTable.Available st'.table st'.theory .safe := by
  cases h with
  | ordinary _ hFresh _ _ hSpell => exact Publication.step avail hFresh hSpell
  | inductiveBlock _ _ _ _ _ _ hG => exact ConstantTable.further avail hG
  | quotient _ hRdy _ =>
    exact ConstantTable.further avail ((Revision.quotientGrows hRdy).trans (Revision.Theory.grows_register ..))
  | laterGrows hG => exact ConstantTable.further avail hG

/-- Persistence across an arbitrary ordered prefix `PubPrefix`: `Revision.Grows`, library
membership, `ConstantTable.Available`, visibility, and safety all persist through any later
additions. -/
theorem PubPrefix.grows {st₀ st : PrefixState N}
    (h : PubPrefix M env external refer st₀ st) : Revision.Grows st₀.theory st.theory := by
  induction h with
  | refl => exact .refl _
  | tail _ stp ih => exact ih.trans stp.grows

theorem PubPrefix.mem_old {st₀ st : PrefixState N}
    (h : PubPrefix M env external refer st₀ st) {x : N × Files.Says N} (hx : x ∈ st₀.old) :
    x ∈ st.old := by
  induction h with
  | refl => exact hx
  | tail _ stp ih => exact stp.mem_old ih

theorem PubPrefix.available {st₀ st : PrefixState N}
    (h : PubPrefix M env external refer st₀ st)
    (avail : ConstantTable.Available st₀.table st₀.theory .safe) :
    ConstantTable.Available st.table st.theory .safe := by
  induction h with
  | refl => exact avail
  | tail _ stp ih => exact stp.available ih

/-- Visibility and safety preservation for any safe `.inductInfo`, `.ctorInfo`, or `.quotInfo`
across both `.v436` and `.v438` (`hideProofs`). -/
theorem visible_of_induct {t : Revision.Theory} {nm : Name} {U nP nI nN : Nat} {ty : Spec.Expr}
    {all ctors : List Name} {isRec isRefl : Bool}
    (h : t.env.lookup nm = some (.inductInfo nm U ty nP nI nN all ctors isRec isRefl false)) :
    t.visible.lookup nm = some (.inductInfo nm U ty nP nI nN all ctors isRec isRefl false) ∧
    constAllowed .safe (.inductInfo nm U ty nP nI nN all ctors isRec isRefl false) := by
  refine ⟨?_, by simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]⟩
  cases hRev : t.revision <;>
    simp [Revision.Theory.visible, Revision.visible, hRev, Env.hideProofs, ConstInfo.hideProof, h]

theorem visible_of_ctor {t : Revision.Theory} {nm ind : Name} {U cIdx nP nF : Nat} {ty : Spec.Expr}
    (h : t.env.lookup nm = some (.ctorInfo nm U ty ind cIdx nP nF false)) :
    t.visible.lookup nm = some (.ctorInfo nm U ty ind cIdx nP nF false) ∧
    constAllowed .safe (.ctorInfo nm U ty ind cIdx nP nF false) := by
  refine ⟨?_, by simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]⟩
  cases hRev : t.revision <;>
    simp [Revision.Theory.visible, Revision.visible, hRev, Env.hideProofs, ConstInfo.hideProof, h]

theorem visible_of_quot {t : Revision.Theory} {nm : Name} {U : Nat} {ty : Spec.Expr} {qk : _root_.Lean.QuotKind}
    (h : t.env.lookup nm = some (.quotInfo nm U ty qk)) :
    t.visible.lookup nm = some (.quotInfo nm U ty qk) ∧
    constAllowed .safe (.quotInfo nm U ty qk) := by
  refine ⟨?_, by simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]⟩
  cases hRev : t.revision <;>
    simp [Revision.Theory.visible, Revision.visible, hRev, Env.hideProofs, ConstInfo.hideProof, h]

/-- Persistence of `SafeEqDecl`, `IffInstalled`, `NonemptyInstalled`, `Revision.Installed`,
and `EqAllowedAt _ .safe` across ANY `Revision.Grows` (hence any `PubPrefix` or later
`Revision.Step` additions). -/
theorem persistence_of_grows {t t' : Revision.Theory} (g : Revision.Grows t t') :
    (SafeEqDecl t.env → SafeEqDecl t'.env ∧ EqAllowedAt t' .safe) ∧
    (IffInstalled t.env → IffInstalled t'.env) ∧
    (NonemptyInstalled t.env → NonemptyInstalled t'.env) ∧
    (t.revision.Installed t.env → t'.revision.Installed t'.env) ∧
    (∀ df, t.equations df → t'.equations df) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ h => g.laws h⟩
  · intro hEq
    have hEq' := hEq.mono g.names
    exact ⟨hEq', hEq'.eqAllowed .safe⟩
  · intro hIff
    exact ⟨g.names.lookup hIff.1, g.names.lookup hIff.2⟩
  · intro hNe
    exact ChoiceAdmission.NonemptyInstalled.mono hNe g.names
  · intro hInst
    rw [← g.revision]
    exact hInst.mono g.names

/-! ## Deriving installed signatures from an ordered prefix containing exported blocks -/

/-- **Deriving `SafeEqDecl`, visibility, safety, original universe order, and authored
publication from an ordered prefix containing safe `eqDecl`**, persistent through arbitrary
later additions `later`. -/
theorem eq_installed_from_prefix
    {st₀ st1 st2 stFinal : PrefixState N}
    {eqSym : N} {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    {tMid : Revision.Theory}
    (aligned : ArticleEncoding.Faithful M external env)
    (before : PubPrefix M env external refer st₀ st1)
    (freshSym : eqSym ∉ st1.old.map Prod.fst)
    (freshBlock : ∀ ci ∈ Block.blockInfos eqDecl false, st1.theory.env.lookup ci.name = none)
    (envEq : tMid.env = (Block.blockInfos eqDecl false).foldl Env.extend st1.theory.env)
    (growsMid : Revision.Grows st1.theory tMid)
    (hSt2 : st2 = ⟨(eqSym, eqScheme E r) :: st1.old, st1.table, tMid⟩)
    (later : PubPrefix M env external refer st2 stFinal) :
    PubPrefix M env external refer st₀ stFinal ∧
    SafeEqDecl stFinal.theory.env ∧
    EqAllowedAt stFinal.theory .safe ∧
    (stFinal.theory.visible.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) ∧
     constAllowed .safe (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false)) ∧
    (stFinal.theory.visible.lookup eqReflName =
      some (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false) ∧
     constAllowed .safe (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false)) ∧
    (eqSym, eqScheme E r) ∈ stFinal.old ∧
    ExportOrder.turn 1 canonicalEqType = canonicalEqType := by
  have ⟨hRender, hRows, hBlk⟩ := eqDecl_exports_eqScheme (env 1)
    (faithful_universe_zero aligned 1) (faithful_universe_param0 aligned) E r
  have hStep : PubStep M env external refer st1 st2 := by
    rw [hSt2, ← hBlk]
    exact .inductiveBlock freshSym freshBlock Spec.eq_nodup hRender hRows envEq growsMid
  have hAll : PubPrefix M env external refer st₀ stFinal :=
    (before.tail hStep).trans later
  have hGrowsLater : Revision.Grows st2.theory stFinal.theory := later.grows
  have hEqMid : SafeEqDecl st2.theory.env := by
    rw [hSt2, envEq]
    exact eq_block_safeEqDecl Spec.eq_nodup
  have hEqFinal : SafeEqDecl stFinal.theory.env := hEqMid.mono hGrowsLater.names
  have hLookEq : stFinal.theory.env.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false) :=
    hGrowsLater.names.lookup (by rw [hSt2, envEq]; exact eq_block_lookup_induct Spec.eq_nodup)
  have hLookRefl : stFinal.theory.env.lookup eqReflName =
      some (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false) :=
    hGrowsLater.names.lookup (by rw [hSt2, envEq]; exact eq_block_lookup_refl Spec.eq_nodup)
  have hMem : (eqSym, eqScheme E r) ∈ stFinal.old :=
    later.mem_old (by rw [hSt2]; exact List.mem_cons_self)
  have hTurn : ExportOrder.turn 1 canonicalEqType = canonicalEqType :=
    turn_one_eq_self (by simp [canonicalEqType, Spec.Expr.LevelWF, VLevel.WF])
  exact ⟨hAll, hEqFinal, hEqFinal.eqAllowed .safe,
    visible_of_induct hLookEq, visible_of_ctor hLookRefl, hMem, hTurn⟩

/-- **Deriving `IffInstalled`, visibility, safety, original universe order (`n = 0`), and
authored publication from an ordered prefix containing safe `StdAxioms.iffDecl`**, persistent
through arbitrary later additions `later`. -/
theorem iff_installed_from_prefix
    {st₀ st1 st2 stFinal : PrefixState N}
    {iffSym : N} {etaFlag : Bool}
    {D_e : T (Names N) (params 0) elimination} {s : T (Names N) (params 0) recTy}
    {tMid : Revision.Theory}
    (aligned : ArticleEncoding.Faithful M external env)
    (before : PubPrefix M env external refer st₀ st1)
    (freshSym : iffSym ∉ st1.old.map Prod.fst)
    (freshBlock : ∀ ci ∈ Block.blockInfos StdAxioms.iffDecl false, st1.theory.env.lookup ci.name = none)
    (envEq : tMid.env = (Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend st1.theory.env)
    (growsMid : Revision.Grows st1.theory tMid)
    (hSt2 : st2 = ⟨(iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s) :: st1.old, st1.table, tMid⟩)
    (later : PubPrefix M env external refer st2 stFinal) :
    PubPrefix M env external refer st₀ stFinal ∧
    IffInstalled stFinal.theory.env ∧
    (stFinal.theory.visible.lookup iffName =
      some (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName] false false false) ∧
     constAllowed .safe (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName] false false false)) ∧
    (stFinal.theory.visible.lookup iffIntroName =
      some (.ctorInfo iffIntroName 0 canonicalIffIntroType iffName 0 2 2 false) ∧
     constAllowed .safe (.ctorInfo iffIntroName 0 canonicalIffIntroType iffName 0 2 2 false)) ∧
    (iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s) ∈ stFinal.old ∧
    ExportOrder.turn 0 canonicalIffType = canonicalIffType := by
  have ⟨hRender, hRows, hBlk⟩ := iffDecl_exports_iffScheme (env 0)
    (faithful_universe_zero aligned 0) etaFlag D_e s
  have hStep : PubStep M env external refer st1 st2 := by
    rw [hSt2, ← hBlk]
    exact .inductiveBlock freshSym freshBlock StdAxioms.iff_nodup hRender hRows envEq growsMid
  have hAll : PubPrefix M env external refer st₀ stFinal :=
    (before.tail hStep).trans later
  have hGrowsLater : Revision.Grows st2.theory stFinal.theory := later.grows
  have hIffMid : IffInstalled st2.theory.env := by
    rw [hSt2, envEq]
    exact iff_block_installed StdAxioms.iff_nodup
  have hIffFinal : IffInstalled stFinal.theory.env :=
    ⟨hGrowsLater.names.lookup hIffMid.1, hGrowsLater.names.lookup hIffMid.2⟩
  have hMem : (iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s) ∈ stFinal.old :=
    later.mem_old (by rw [hSt2]; exact List.mem_cons_self)
  have hTurn : ExportOrder.turn 0 canonicalIffType = canonicalIffType :=
    turn_zero_eq_self (by simp [canonicalIffType, Spec.Expr.LevelWF, VLevel.WF])
  exact ⟨hAll, hIffFinal, visible_of_induct hIffFinal.1, visible_of_ctor hIffFinal.2, hMem, hTurn⟩

/-- **Deriving `NonemptyInstalled`, visibility, safety, original universe order (`n = 1`), and
authored publication from an ordered prefix containing safe `nonemptyDecl`**, persistent
through arbitrary later additions `later`. -/
theorem nonempty_installed_from_prefix
    {st₀ st1 st2 stFinal : PrefixState N}
    {neSym : N} {E : T (Names N) (params 1) elimination} {r : T (Names N) (params 1) recTy}
    {tMid : Revision.Theory}
    (aligned : ArticleEncoding.Faithful M external env)
    (before : PubPrefix M env external refer st₀ st1)
    (freshSym : neSym ∉ st1.old.map Prod.fst)
    (freshBlock : ∀ ci ∈ Block.blockInfos nonemptyDecl false, st1.theory.env.lookup ci.name = none)
    (envEq : tMid.env = (Block.blockInfos nonemptyDecl false).foldl Env.extend st1.theory.env)
    (growsMid : Revision.Grows st1.theory tMid)
    (hSt2 : st2 = ⟨(neSym, LevelTransport.publish (n := 1) (nonemptyScheme u0 E r)) :: st1.old, st1.table, tMid⟩)
    (later : PubPrefix M env external refer st2 stFinal) :
    PubPrefix M env external refer st₀ stFinal ∧
    NonemptyInstalled stFinal.theory.env ∧
    (stFinal.theory.visible.lookup nonemptyName =
      some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false false) ∧
     constAllowed .safe (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false false)) ∧
    (stFinal.theory.visible.lookup nonemptyIntroName =
      some (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType nonemptyName 0 1 1 false) ∧
     constAllowed .safe (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType nonemptyName 0 1 1 false)) ∧
    (neSym, LevelTransport.publish (n := 1) (nonemptyScheme u0 E r)) ∈ stFinal.old ∧
    ExportOrder.turn 1 canonicalNonemptyType = canonicalNonemptyType := by
  have ⟨hRender, hRows, hBlk⟩ := nonemptyDecl_exports_nonemptyScheme (env 1)
    (faithful_universe_zero aligned 1) (faithful_universe_param0 aligned) E r
  have hStep : PubStep M env external refer st1 st2 := by
    rw [hSt2, ← hBlk]
    exact .inductiveBlock freshSym freshBlock (nonempty_nodup false) hRender hRows envEq growsMid
  have hAll : PubPrefix M env external refer st₀ stFinal :=
    (before.tail hStep).trans later
  have hGrowsLater : Revision.Grows st2.theory stFinal.theory := later.grows
  have hNeMid : NonemptyInstalled st2.theory.env := by
    rw [hSt2, envEq]
    exact nonempty_block_installed (nonempty_nodup false)
  have hNeFinal : NonemptyInstalled stFinal.theory.env :=
    ChoiceAdmission.NonemptyInstalled.mono hNeMid hGrowsLater.names
  have hMem : (neSym, LevelTransport.publish (n := 1) (nonemptyScheme u0 E r)) ∈ stFinal.old :=
    later.mem_old (by rw [hSt2]; exact List.mem_cons_self)
  have hTurn : ExportOrder.turn 1 canonicalNonemptyType = canonicalNonemptyType :=
    turn_one_eq_self (by simp [canonicalNonemptyType, Spec.Expr.LevelWF, VLevel.WF])
  exact ⟨hAll, hNeFinal, visible_of_induct hNeFinal.1, visible_of_ctor hNeFinal.2, hMem, hTurn⟩

/-- **Deriving `Revision.Installed`, visibility & safety of all 4 quotient constants,
`EqAllowedAt _ .safe`, and persistence of `quotEqn` from a `PubStep.quotient` step followed
by arbitrary later additions `later`**. -/
theorem quotient_installed_from_prefix
    {st1 st2 stFinal : PrefixState N}
    {qSym eSym : N} {rev : Revision}
    (hEq : SafeEqDecl st1.theory.env)
    (freshSym : qSym ∉ st1.old.map Prod.fst)
    (uninit : st1.theory.env.quotInit = false)
    (freshQ : ∀ ci ∈ st1.theory.revision.quotientConstants, st1.theory.env.lookup ci.name = none)
    (hRev : st1.theory.revision = rev)
    (hSt2 : st2 = ⟨(qSym, LevelTransport.publish (n := 1)
      (QuotientMembers.quotientScheme (declared (nameConst eSym)) u0 rev)) :: st1.old,
      st1.table, Revision.addQuotient st1.theory⟩)
    (later : PubPrefix M env external refer st2 stFinal) :
    PubPrefix M env external refer st1 stFinal ∧
    stFinal.theory.revision.Installed stFinal.theory.env ∧
    SafeEqDecl stFinal.theory.env ∧
    EqAllowedAt stFinal.theory .safe ∧
    (∀ ci ∈ stFinal.theory.revision.quotientConstants,
      stFinal.theory.visible.lookup ci.name = some ci ∧ constAllowed .safe ci) ∧
    (qSym, LevelTransport.publish (n := 1)
      (QuotientMembers.quotientScheme (declared (nameConst eSym)) u0 rev)) ∈ stFinal.old := by
  have hRdy : st1.theory.revision.Ready st1.theory.env := hEq.ready st1.theory.revision uninit freshQ
  have hStep : PubStep M env external refer st1 st2 := by
    rw [hSt2]
    exact .quotient freshSym hRdy hRev
  have hAll : PubPrefix M env external refer st1 stFinal :=
    (Relation.ReflTransGen.single hStep).trans later
  have hGrowsLater : Revision.Grows st2.theory stFinal.theory := later.grows
  have hInst2 : st2.theory.revision.Installed st2.theory.env := by
    rw [hSt2]; exact hRdy.installed
  have hInstFinal : stFinal.theory.revision.Installed stFinal.theory.env := by
    rw [← hGrowsLater.revision]; exact hInst2.mono hGrowsLater.names
  have hEq2 : SafeEqDecl st2.theory.env := by
    rw [hSt2]; exact hEq.mono hRdy.grows
  have hEqFinal : SafeEqDecl stFinal.theory.env := hEq2.mono hGrowsLater.names
  have hVisAll : ∀ ci ∈ stFinal.theory.revision.quotientConstants,
      stFinal.theory.visible.lookup ci.name = some ci ∧ constAllowed .safe ci := by
    intro ci hci
    have hLook := hInstFinal.2.2 ci hci
    simp only [Revision.quotientConstants, quotInfos, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl | rfl | rfl <;> exact visible_of_quot hLook
  have hMem := later.mem_old (by rw [hSt2]; exact List.mem_cons_self)
  exact ⟨hAll, hInstFinal, hEqFinal, hEqFinal.eqAllowed .safe, hVisAll, hMem⟩

end OrderedPrefix

/-! ## Zero-layout, zero-manual-policy admission theorems (`.v438` and `.v436`) -/

section ZeroBoundaryAdmission

set_option smartUnfolding true

variable {N : Type} {M : Places N} {env : ArticleEncoding.Vocabulary N}
    {external : Name → N} {refer : N → Name}

/-- **Zero-layout, zero-manual-policy `propext` admission (`.v438` & `.v436`)**:
derives `SafeEqDecl` and `IffInstalled` from the ordered prefix (with NO `layoutPremises`
hypothesis) and derives `axiomAllowed` from the local authored policy `p` (with NO manual
`polAllows` hypothesis). -/
theorem propext_from_prefix_v438 (C : GuardedPremises.Interpretation (Names N))
    {st₀ stE1 stE2 stI1 stI2 stF : PrefixState N}
    {eqSym iffSym : N} {etaFlag : Bool} {p : Policy}
    {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    {D_e : T (Names N) (params 0) elimination} {s : T (Names N) (params 0) recTy}
    {tEqMid tIffMid : Revision.Theory}
    (aligned : ArticleEncoding.Faithful M external env)
    (p0 : PubPrefix M env external refer st₀ stE1)
    (fEqSym : eqSym ∉ stE1.old.map Prod.fst)
    (fEqBlk : ∀ ci ∈ Block.blockInfos eqDecl false, stE1.theory.env.lookup ci.name = none)
    (envEq : tEqMid.env = (Block.blockInfos eqDecl false).foldl Env.extend stE1.theory.env)
    (gEq : Revision.Grows stE1.theory tEqMid)
    (hStE2 : stE2 = ⟨(eqSym, eqScheme E r) :: stE1.old, stE1.table, tEqMid⟩)
    (pMid : PubPrefix M env external refer stE2 stI1)
    (fIffSym : iffSym ∉ stI1.old.map Prod.fst)
    (fIffBlk : ∀ ci ∈ Block.blockInfos StdAxioms.iffDecl false, stI1.theory.env.lookup ci.name = none)
    (envIff : tIffMid.env = (Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend stI1.theory.env)
    (gIff : Revision.Grows stI1.theory tIffMid)
    (hStI2 : stI2 = ⟨(iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s) :: stI1.old, stI1.table, tIffMid⟩)
    (pAfter : PubPrefix M env external refer stI2 stF)
    (okF : stF.theory.Valid)
    (freshP : stF.theory.env.lookup propextName = none)
    (yes : Allows C p stF.old
      (LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed))) :
    (p = .propext ∨ p = .open) ∧
    SafeEqDecl stF.theory.env ∧
    IffInstalled stF.theory.env ∧
    Revision.Step (specPolicyOf p) stF.theory
      (stF.theory.append [.axiomInfo propextName 0 canonicalPropextType false]) ∧
    (stF.theory.append [.axiomInfo propextName 0 canonicalPropextType false]).Valid := by
  have ⟨_, hIffF, _, _, _, _⟩ := iff_installed_from_prefix aligned
    (Relation.ReflTransGen.refl) fIffSym fIffBlk envIff gIff hStI2 pAfter
  have hTailFromE2 : PubPrefix M env external refer stE2 stF :=
    pMid.trans (by
      have ⟨hRender, hRows, hBlk⟩ := iffDecl_exports_iffScheme (env 0)
        (faithful_universe_zero aligned 0) etaFlag D_e s
      have hStep : PubStep M env external refer stI1 stI2 := by
        rw [hStI2, ← hBlk]
        exact .inductiveBlock fIffSym fIffBlk StdAxioms.iff_nodup hRender hRows envIff gIff
      exact (Relation.ReflTransGen.single hStep).trans pAfter)
  have ⟨_, hEqF, _, _, _, _, _⟩ := eq_installed_from_prefix aligned p0 fEqSym fEqBlk envEq gEq hStE2 hTailFromE2
  obtain ⟨hCase, hPerm, _⟩ := derived_perm_propext C yes
  obtain ⟨_, hStp, hVal⟩ := propext_step_v438 okF hEqF hIffF freshP hPerm
  exact ⟨hCase, hEqF, hIffF, hStp, hVal⟩

/-- **Zero-layout, zero-manual-policy `Classical.choice` admission (`.v438`)**:
derives `NonemptyInstalled` from the ordered prefix (NO `layoutNonempty`) and derives
`axiomAllowed` from the local authored policy `p` (NO manual `polAllows`). -/
theorem choice_from_prefix_v438 (C : GuardedPremises.Interpretation (Names N))
    {st₀ stN1 stN2 stF : PrefixState N}
    {neSym : N} {p : Policy}
    {E : T (Names N) (params 1) elimination} {r : T (Names N) (params 1) recTy}
    {tNeMid : Revision.Theory}
    (aligned : ArticleEncoding.Faithful M external env)
    (p0 : PubPrefix M env external refer st₀ stN1)
    (fNeSym : neSym ∉ stN1.old.map Prod.fst)
    (fNeBlk : ∀ ci ∈ Block.blockInfos nonemptyDecl false, stN1.theory.env.lookup ci.name = none)
    (envNe : tNeMid.env = (Block.blockInfos nonemptyDecl false).foldl Env.extend stN1.theory.env)
    (gNe : Revision.Grows stN1.theory tNeMid)
    (hStN2 : stN2 = ⟨(neSym, LevelTransport.publish (n := 1) (nonemptyScheme u0 E r)) :: stN1.old,
      stN1.table, tNeMid⟩)
    (pAfter : PubPrefix M env external refer stN2 stF)
    (okF : stF.theory.Valid)
    (freshC : stF.theory.env.lookup choiceName = none)
    (yes : Allows C p stF.old
      (LevelTransport.publish (n := 1)
        (saying (choiceType (atLevel (declared (nameConst neSym)) u0) u0) assumed))) :
    (p = .choose ∨ p = .open) ∧
    NonemptyInstalled stF.theory.env ∧
    Revision.Step (specPolicyOf p) stF.theory
      (stF.theory.append [.axiomInfo choiceName 1 canonicalChoiceType false]) ∧
    (stF.theory.append [.axiomInfo choiceName 1 canonicalChoiceType false]).Valid := by
  have ⟨_, hNeF, _, _, _, _⟩ := nonempty_installed_from_prefix aligned p0 fNeSym fNeBlk envNe gNe hStN2 pAfter
  obtain ⟨hCase, hPerm, _⟩ := derived_perm_choice C yes
  obtain ⟨_, hStp, hVal⟩ := choice_step_v438 okF hNeF freshC hPerm
  exact ⟨hCase, hNeF, hStp, hVal⟩

/-- **Zero-layout, zero-manual-policy `DeclareQuotient` + `Quot.sound` admission (`.v438`)**:
derives `SafeEqDecl`, `Ready`, `Installed`, `EqAllowedAt _ .safe`, and `axiomAllowed`
directly from the ordered prefix containing safe `eqDecl` and `PubStep.quotient` plus the
local authored `Allows C pS` admission. -/
theorem quotient_and_sound_from_prefix_v438 (C : GuardedPremises.Interpretation (Names N))
    {st₀ stE1 stE2 stQ1 stQ2 stF : PrefixState N}
    {eqSym qSym : N} {pQ pS : Policy}
    {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    {v : T (Names N) (params 1) level}
    {tEqMid : Revision.Theory}
    (aligned : ArticleEncoding.Faithful M external env)
    (p0 : PubPrefix M env external refer st₀ stE1)
    (fEqSym : eqSym ∉ stE1.old.map Prod.fst)
    (fEqBlk : ∀ ci ∈ Block.blockInfos eqDecl false, stE1.theory.env.lookup ci.name = none)
    (envEq : tEqMid.env = (Block.blockInfos eqDecl false).foldl Env.extend stE1.theory.env)
    (gEq : Revision.Grows stE1.theory tEqMid)
    (hStE2 : stE2 = ⟨(eqSym, eqScheme E r) :: stE1.old, stE1.table, tEqMid⟩)
    (pMid : PubPrefix M env external refer stE2 stQ1)
    (okQ1 : stQ1.theory.Valid)
    (fQSym : qSym ∉ stQ1.old.map Prod.fst)
    (uninit : stQ1.theory.env.quotInit = false)
    (freshQ : ∀ ci ∈ stQ1.theory.revision.quotientConstants, stQ1.theory.env.lookup ci.name = none)
    (hStQ2 : stQ2 = ⟨(qSym, LevelTransport.publish (n := 1)
      (QuotientMembers.quotientScheme (declared (nameConst eqSym)) u0 .v438)) :: stQ1.old,
      stQ1.table, Revision.addQuotient stQ1.theory⟩)
    (pAfter : PubPrefix M env external refer stQ2 stF)
    (okF : stF.theory.Valid)
    (freshSound : stF.theory.env.lookup quotSoundName = none)
    (yesS : Allows C pS stF.old
      (LevelTransport.publish (n := 1)
        (saying (soundType (atLevel (declared (nameConst qSym)) u0)
          (declared (nameConst eqSym)) u0 v) assumed))) :
    (pS = .sound ∨ pS = .open) ∧
    Revision.Step (specPolicyOf pQ) stQ1.theory (Revision.addQuotient stQ1.theory) ∧
    stF.theory.revision.Installed stF.theory.env ∧
    EqAllowedAt stF.theory .safe ∧
    Revision.Step (specPolicyOf pS) stF.theory
      (stF.theory.append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]) ∧
    (stF.theory.append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]).Valid := by
  have ⟨_, hEqQ1, _, _, _, _, _⟩ := eq_installed_from_prefix aligned p0 fEqSym fEqBlk envEq gEq hStE2 pMid
  have hStpQ : Revision.Step (specPolicyOf pQ) stQ1.theory (Revision.addQuotient stQ1.theory) :=
    (quotient_step_v438 okQ1 hEqQ1 uninit freshQ).2.2.2.2.1 (specPolicyOf pQ)
  have ⟨_, hInstF, _, hEqAF, _, _⟩ :=
    quotient_installed_from_prefix hEqQ1 fQSym uninit freshQ okQ1.revision hStQ2 pAfter
  obtain ⟨hCase, hPermS, _⟩ := derived_perm_sound C yesS
  obtain ⟨uS, hSoundTy⟩ := QuotientAdmission.soundType_typed hInstF hEqAF
  have hRevF : stF.theory.revision = .v438 := okF.revision
  rw [hRevF] at hSoundTy hInstF
  have hSingle : Revision.Single (specPolicyOf pS) stF.theory
      (.axiomInfo quotSoundName 1 (Revision.v438.soundType) false) :=
    .assumption hPermS
      (fun _ => by rw [Revision.canonical, ite_eq_left rfl, hRevF]; exact ⟨rfl, rfl, hInstF⟩)
      (QuotientAdmission.soundType_levelWF .v438) hSoundTy
  have hNotQ : isQuotFamily quotSoundName = false := by
    simp [isQuotFamily, quotSoundName, quotName, quotMkName, quotLiftName, quotIndName]
  have hStpS : Revision.Step (specPolicyOf pS) stF.theory
      (stF.theory.append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]) :=
    .single freshSound hNotQ hSingle
  exact ⟨hCase, hStpQ, hRevF ▸ hInstF, hEqAF, hStpS, (hStpS.preserves okF).2⟩

/-- **Zero-layout, zero-manual-policy admission across `.v436`**:
from an ordered prefix containing safe `eqDecl`, `iffDecl`, and `nonemptyDecl`, derives
`SafeEqDecl`, `IffInstalled`, and `NonemptyInstalled`, and fires the full mixed `.v436`
session (`DeclareQuotient` + `propext` + `Quot.sound` + `Classical.choice`) under
`sessionPolicyOf` and `AxiomPolicy.standard` with NO layout-bridge or policy hypotheses. -/
theorem mixed_from_prefix_v436 (C : GuardedPremises.Interpretation (Names N))
    {st₀ stE1 stE2 stI1 stI2 stN1 stN2 stF : PrefixState N}
    {eqSym iffSym neSym : N} {etaFlag : Bool} {pQ pP pS pC : Policy}
    {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    {D_e : T (Names N) (params 0) elimination} {s : T (Names N) (params 0) recTy}
    {E_n : T (Names N) (params 1) elimination} {r_n : T (Names N) (params 1) recTy}
    {qS eS : T (Names N) (params 1) head} {uS vS : T (Names N) (params 1) level}
    {tEqMid tIffMid tNeMid : Revision.Theory}
    (aligned : ArticleEncoding.Faithful M external env)
    (p0 : PubPrefix M env external refer st₀ stE1)
    (fEqSym : eqSym ∉ stE1.old.map Prod.fst)
    (fEqBlk : ∀ ci ∈ Block.blockInfos eqDecl false, stE1.theory.env.lookup ci.name = none)
    (envEq : tEqMid.env = (Block.blockInfos eqDecl false).foldl Env.extend stE1.theory.env)
    (gEq : Revision.Grows stE1.theory tEqMid)
    (hStE2 : stE2 = ⟨(eqSym, eqScheme E r) :: stE1.old, stE1.table, tEqMid⟩)
    (p1 : PubPrefix M env external refer stE2 stI1)
    (fIffSym : iffSym ∉ stI1.old.map Prod.fst)
    (fIffBlk : ∀ ci ∈ Block.blockInfos StdAxioms.iffDecl false, stI1.theory.env.lookup ci.name = none)
    (envIff : tIffMid.env = (Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend stI1.theory.env)
    (gIff : Revision.Grows stI1.theory tIffMid)
    (hStI2 : stI2 = ⟨(iffSym, iffScheme (ConstructorLookup.flag etaFlag) D_e s) :: stI1.old, stI1.table, tIffMid⟩)
    (p2 : PubPrefix M env external refer stI2 stN1)
    (fNeSym : neSym ∉ stN1.old.map Prod.fst)
    (fNeBlk : ∀ ci ∈ Block.blockInfos nonemptyDecl false, stN1.theory.env.lookup ci.name = none)
    (envNe : tNeMid.env = (Block.blockInfos nonemptyDecl false).foldl Env.extend stN1.theory.env)
    (gNe : Revision.Grows stN1.theory tNeMid)
    (hStN2 : stN2 = ⟨(neSym, LevelTransport.publish (n := 1) (nonemptyScheme u0 E_n r_n)) :: stN1.old,
      stN1.table, tNeMid⟩)
    (pAfter : PubPrefix M env external refer stN2 stF)
    {pg : ProjGuardPolicy} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed stF.theory.env eqs)
    (uninit : stF.theory.env.quotInit = false)
    (freshQ : ∀ ci ∈ Revision.v436.quotientConstants, stF.theory.env.lookup ci.name = none)
    (freshP : stF.theory.env.lookup propextName = none)
    (freshS : stF.theory.env.lookup quotSoundName = none)
    (freshC : stF.theory.env.lookup choiceName = none)
    (yesP : Allows C pP stF.old
      (LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed)))
    (yesS : Allows C pS stF.old
      (LevelTransport.publish (n := 1) (saying (soundType qS eS uS vS) assumed)))
    (yesC : Allows C pC stF.old
      (LevelTransport.publish (n := 1)
        (saying (choiceType (atLevel (declared (nameConst neSym)) u0) u0) assumed))) :
    let ps := [pQ, pP, pS, pC]
    let eqs' := fun df => eqs df ∨ df = quotEqn
    let E1 := Revision.install .v436 stF.theory.env
    let E2 := E1.extend (.axiomInfo propextName 0 canonicalPropextType false)
    let E3 := E2.extend (.axiomInfo quotSoundName 1 (Revision.v436.soundType) false)
    let E4 := E3.extend (.axiomInfo choiceName 1 canonicalChoiceType false)
    SafeEqDecl stF.theory.env ∧ IffInstalled stF.theory.env ∧ NonemptyInstalled stF.theory.env ∧
    TypedEnvExt true pg (sessionPolicyOf ps) (stF.theory.env, eqs) (E4, eqs') ∧
    EnvClosed E4 eqs' ∧
    (.open ∉ ps → TypedEnvExt true pg AxiomPolicy.standard (stF.theory.env, eqs) (E4, eqs')) := by
  have ⟨hRenderI, hRowsI, hBlkI⟩ := iffDecl_exports_iffScheme (env 0)
    (faithful_universe_zero aligned 0) etaFlag D_e s
  have ⟨hRenderN, hRowsN, hBlkN⟩ := nonemptyDecl_exports_nonemptyScheme (env 1)
    (faithful_universe_zero aligned 1) (faithful_universe_param0 aligned) E_n r_n
  have hStepI : PubStep M env external refer stI1 stI2 := by
    rw [hStI2, ← hBlkI]
    exact .inductiveBlock fIffSym fIffBlk StdAxioms.iff_nodup hRenderI hRowsI envIff gIff
  have hStepN : PubStep M env external refer stN1 stN2 := by
    rw [hStN2, ← hBlkN]
    exact .inductiveBlock fNeSym fNeBlk (nonempty_nodup false) hRenderN hRowsN envNe gNe
  have hTailN : PubPrefix M env external refer stI2 stF :=
    p2.trans ((Relation.ReflTransGen.single hStepN).trans pAfter)
  have hTailI : PubPrefix M env external refer stE2 stF :=
    p1.trans ((Relation.ReflTransGen.single hStepI).trans hTailN)
  have ⟨_, hEqF, _, _, _, _, _⟩ := eq_installed_from_prefix aligned p0 fEqSym fEqBlk envEq gEq hStE2 hTailI
  have ⟨_, hIffF, _, _, _, _⟩ := iff_installed_from_prefix aligned
    (Relation.ReflTransGen.refl) fIffSym fIffBlk envIff gIff hStI2 hTailN
  have ⟨_, hNeF, _, _, _, _⟩ := nonempty_installed_from_prefix aligned
    (Relation.ReflTransGen.refl) fNeSym fNeBlk envNe gNe hStN2 pAfter
  obtain ⟨hExt, hCl4, hStd⟩ :=
    PolicyCorrespondence.mixed_session_v436 C yesP yesS yesC closed hEqF hIffF hNeF
      uninit freshQ freshP freshS freshC
  exact ⟨hEqF, hIffF, hNeF, hExt, hCl4, hStd⟩

end ZeroBoundaryAdmission

/-! ## Concrete positive & refusal controls on ordered prefixes -/

section Controls

set_option smartUnfolding true

/-- Positive concrete prefix & refusal controls:
1. **Concrete safe prefix from `Env.empty`**: folding `eqDecl`, `iffDecl`, and `nonemptyDecl`
   in order from `Env.empty` yields an environment `E_all` satisfying ALL THREE (`SafeEqDecl`,
   `IffInstalled`, `NonemptyInstalled`) simultaneously, with `quotInit = false` and fresh
   quotient/axiom names, preserved through `Revision.install v` and arbitrary fresh extensions.
2. **Unsafe `eqDecl` refusal**: folding `Block.blockInfos eqDecl true` produces an environment
   satisfying `EqInstalled` yet FAILING `SafeEqDecl` and `EqAllowedAt _ .safe`.
3. **Unsafe `iffDecl` refusal**: folding `Block.blockInfos StdAxioms.iffDecl true` FAILS `IffInstalled`.
4. **Unsafe `nonemptyDecl` refusal**: folding `Block.blockInfos nonemptyDecl true` FAILS `NonemptyInstalled`.
5. **Duplicate quotient refusal after persistence**: once `Revision.install v` runs in a prefix,
   `quotInit = true` persists through ANY `Revision.Grows` extension `g : Revision.Grows t t'`,
   refusing any later `Ready`. -/
theorem controls_prefix (pg : ProjGuardPolicy) :
    let E_eq := (Block.blockInfos eqDecl false).foldl Env.extend Env.empty
    let E_iff := (Block.blockInfos StdAxioms.iffDecl false).foldl Env.extend E_eq
    let E_all := (Block.blockInfos nonemptyDecl false).foldl Env.extend E_iff
    (SafeEqDecl E_all ∧ IffInstalled E_all ∧ NonemptyInstalled E_all ∧
      E_all.quotInit = false ∧
      E_all.lookup propextName = none ∧
      E_all.lookup quotSoundName = none ∧
      E_all.lookup choiceName = none) ∧
    (let E_uEq := (Block.blockInfos eqDecl true).foldl Env.extend Env.empty
     EqInstalled E_uEq ∧ ¬ SafeEqDecl E_uEq ∧
     ¬ EqAllowedAt (Revision.Theory.legacy pg E_uEq (fun _ => False)) .safe) ∧
    (¬ IffInstalled ((Block.blockInfos StdAxioms.iffDecl true).foldl Env.extend Env.empty)) ∧
    (¬ NonemptyInstalled ((Block.blockInfos nonemptyDecl true).foldl Env.extend Env.empty)) ∧
    (∀ (t t' : Revision.Theory), t.revision.Installed t.env → Revision.Grows t t' →
      ¬ t'.revision.Ready t'.env) := by
  intro E_eq E_iff E_all
  have hEqNodupT : ((Block.blockInfos eqDecl true).map ConstInfo.name).Nodup := by
    have hNames : (Block.blockInfos eqDecl true).map ConstInfo.name =
        [eqName, eqReflName, Lean4Lean.recName eqName] := rfl
    rw [hNames]; simp [eqName, eqReflName, Lean4Lean.recName]
  have hIffNodupT : ((Block.blockInfos StdAxioms.iffDecl true).map ConstInfo.name).Nodup := by
    have hNames : (Block.blockInfos StdAxioms.iffDecl true).map ConstInfo.name =
        [iffName, iffIntroName, Lean4Lean.recName iffName] := rfl
    rw [hNames]; simp [iffName, iffIntroName, Lean4Lean.recName]
  have hNeFreshIff : ∀ ci ∈ Block.blockInfos nonemptyDecl false, E_iff.lookup ci.name = none := by
    intro ci hci
    have hn : ci.name ∈ [nonemptyName, nonemptyIntroName, Lean4Lean.recName nonemptyName] := by
      rw [← nonempty_names false]; exact List.mem_map_of_mem hci
    dsimp only [E_iff, E_eq]
    rw [Env.lookup_foldl_extend_of_not_mem, Env.lookup_foldl_extend_of_not_mem]
    · rfl
    · rw [Spec.eq_names]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h | h <;> rw [h] <;>
        simp [nonemptyName, nonemptyIntroName, eqName, eqReflName, Lean4Lean.recName]
    · rw [StdAxioms.iff_names]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with h | h | h <;> rw [h] <;>
        simp [nonemptyName, nonemptyIntroName, iffName, iffIntroName, Lean4Lean.recName]
  have hLeIff : E_eq.LE E_iff := Env.LE.foldl_extend StdAxioms.iff_fresh StdAxioms.iff_nodup
  have hLeNe : E_iff.LE E_all := Env.LE.foldl_extend hNeFreshIff (nonempty_nodup false)
  have hSafeEq : SafeEqDecl E_all :=
    ((eq_block_safeEqDecl Spec.eq_nodup).mono hLeIff).mono hLeNe
  have hIff : IffInstalled E_all := by
    let h := iff_block_installed (E := E_eq) StdAxioms.iff_nodup
    exact ⟨hLeNe.lookup h.1, hLeNe.lookup h.2⟩
  have hNe : NonemptyInstalled E_all := nonempty_block_installed (nonempty_nodup false)
  have hLookupNone : ∀ nm : Name,
      nm ∉ [nonemptyName, nonemptyIntroName, Lean4Lean.recName nonemptyName] →
      nm ∉ [iffName, iffIntroName, Lean4Lean.recName iffName] →
      nm ∉ [eqName, eqReflName, Lean4Lean.recName eqName] →
      E_all.lookup nm = none := by
    intro nm h1 h2 h3
    dsimp only [E_all, E_iff, E_eq]
    rw [Env.lookup_foldl_extend_of_not_mem (by rw [nonempty_names]; exact h1),
      Env.lookup_foldl_extend_of_not_mem (by rw [StdAxioms.iff_names]; exact h2),
      Env.lookup_foldl_extend_of_not_mem (by rw [Spec.eq_names]; exact h3)]
    rfl
  refine ⟨⟨hSafeEq, hIff, hNe, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hLookupNone propextName
      (by simp [propextName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
      (by simp [propextName, iffName, iffIntroName, Lean4Lean.recName])
      (by simp [propextName, eqName, eqReflName, Lean4Lean.recName])
  · exact hLookupNone quotSoundName
      (by simp [quotSoundName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
      (by simp [quotSoundName, iffName, iffIntroName, Lean4Lean.recName])
      (by simp [quotSoundName, eqName, eqReflName, Lean4Lean.recName])
  · exact hLookupNone choiceName
      (by simp [choiceName, nonemptyName, nonemptyIntroName, Lean4Lean.recName])
      (by simp [choiceName, iffName, iffIntroName, Lean4Lean.recName])
      (by simp [choiceName, eqName, eqReflName, Lean4Lean.recName])
  · dsimp only
    have hLookEq := eq_block_lookup_induct (E := Env.empty) (isUnsafe := true) hEqNodupT
    have hLookRefl := eq_block_lookup_refl (E := Env.empty) (isUnsafe := true) hEqNodupT
    refine ⟨⟨2, 1, 0, [eqName], eqReflName, false, false, true, hLookEq,
      .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 true,
      hLookRefl, Nat.zero_lt_one, rfl⟩, ?_, ?_⟩
    · intro ⟨_, _, _, _, _, _, _, hSafe, _⟩
      have hSame := hLookEq.symm.trans hSafe
      cases hSame
    · intro hAll
      have hA := hAll _ hLookEq
      simp [constAllowed, ConstInfo.isUnsafe] at hA
  · intro hBad
    have hLook := iff_block_lookup_induct (E := Env.empty) (isUnsafe := true) hIffNodupT
    have hSame := hLook.symm.trans hBad.1
    cases hSame
  · intro hBad
    have hLook := nonempty_block_lookup_induct (E := Env.empty) (isUnsafe := true) (nonempty_nodup true)
    have hSame := hLook.symm.trans hBad.1
    cases hSame
  · intro t t' hInst hG hRdy
    have hInit : t'.env.quotInit = true := hG.names.quotInit hInst.1
    exact nomatch hInit.symm.trans hRdy.1

end Controls

end InstalledSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
