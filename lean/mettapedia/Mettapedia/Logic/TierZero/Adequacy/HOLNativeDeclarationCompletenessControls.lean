module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompleteness
-- Upstream Init/Batteries bodies needed for kernel reduction in decide proofs.
import all Batteries.Data.List.Basic
import all Init.Data.Array.Basic
import all Init.Data.Array.Lex.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Char.Basic
import all Init.Data.List.Sort.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Compare
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.ToSlice
import all Init.Data.UInt.Basic
import all Init.Prelude

/-! # Round-trip completeness controls for graph-native conservative HOL declarations

Exercises `installConstant_complete` and `installType_complete` directly on a
concrete canonical `TheoryContext` (`DefinitionAdapters.ContextControls.coreContext`),
an independently admitted constant definition (`identity := λx:bool. x`), and an
independently admitted two-output type definition (`identityFunction` with
witness `(λx:bool. x) = (λx:bool. x)`), with **no premise** that `installConstant`
or `installType` already succeeded:
- Positive control 1 (`identity_constant_roundtrip`): independent constant
  admission drives `installConstant_complete`, producing an actual native
  installation (`out.constId = 1`, `out.parts.grants = []`) and preserving
  `TableSync`, `DecodesTypes`, `GraphLicensed`, and `CoreBuiltins`.
- Positive control 2 (`identity_type_roundtrip`): independent source type
  admission drives `installType_complete`, producing an actual two-output
  native installation (`out.opId = 2`, `out.absId = 1`, `out.repId = 2`) with
  both pointwise representation laws represented and derivable.
- Positive control 3 (`chained_constant_then_type_roundtrip`): feeds the exact
  post-state returned by `installConstant_complete` directly into
  `installType_complete`, proving end-to-end invariant composition with zero
  glue gaps.
- Negative & boundary controls: non-global type parameter rejected by
  `sortedGlobalParams` (justifying `hGlobalParams`), duplicate constant name
  refused after installation, and polymorphic global parameter deduplication/sorting.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompletenessControls

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open Mettapedia.Languages.HOLLight.DefinitionAdapters.ContextControls
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativePreservation
open HOLNativeHosted (licensedGraph)
open HOLNativeDeclarations HOLNativeDeclarationCompleteness

/-- Concrete canonical core graph containing:
- types: `A` (0), `bool` (1), `A -> bool` (2), `A -> A -> bool` (3),
  `bool -> bool` (4), `(bool -> bool) -> bool` (5),
  `(bool -> bool) -> (bool -> bool) -> bool` (6)
- terms: `x : bool` (0), `#0 : bool` (1), `λx:bool. x` (2),
  `(=) : (bool->bool)->(bool->bool)->bool` (3),
  `(=) (λx:bool. x)` (4), `(λx:bool. x) = (λx:bool. x)` (5)
- named rows: `x` (0), `λx:bool. x` (1), `(=)` (2), `(=) (λx:bool. x)` (3). -/
def ctrlGraph : Graph :=
  { ops := { fnOp := 0, boolOp := 1, eqConst := 0 }
    types := #[
      .var (Name.global "A"),
      .op 1 [],
      .op 0 [0, 1],
      .op 0 [0, 2],
      .op 0 [1, 1],
      .op 0 [4, 1],
      .op 0 [4, 5]
    ]
    terms := #[
      ⟨.free (Name.global "x") 1, 1, 0⟩,
      ⟨.bound 0 1, 1, 1⟩,
      ⟨.lam 1 1, 4, 0⟩,
      ⟨.const 0 6, 6, 0⟩,
      ⟨.app 3 2, 5, 0⟩,
      ⟨.app 4 2, 1, 0⟩
    ]
    named := #[
      ⟨.var (Name.global "x") 1, 0⟩,
      ⟨.abs (Name.global "x") 1 0, 2⟩,
      ⟨.const 0 6, 3⟩,
      ⟨.app 2 1, 4⟩
    ]
    scopes := #[]
    uses := #[] }

/-- Canonical core `DeclTable` matching `ContextControls.coreContext` (`->`, `bool`, `=`). -/
def ctrlTable : DeclTable :=
  { registry := { arities := #[2, 0], schemes := #[3] }
    typeNames := #[Name.global "->", Name.global "bool"]
    constNames := #[Name.global "="] }

/-- Injective operator interpretation matching `ctrlTable` (`0 ↦ ->`, `1 ↦ bool`). -/
def ctrlOps : Id → TypeOp
  | 0 => TypeOp.function
  | 1 => TypeOp.bool
  | n + 2 => .mk (Name.mk (List.replicate (n + 1) "f") "freshOp") .undefined

/-- Injective constant interpretation matching `ctrlTable` (`0 ↦ =`). -/
def ctrlConsts : Id → Const
  | 0 => Const.equality
  | n + 1 => .mk (Name.mk (List.replicate (n + 1) "f") "freshConst") .undefined

theorem ctrlOps_injective : Function.Injective ctrlOps := by
  intro a b h
  match a, b with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | n + 2, m + 2 =>
    simp only [ctrlOps, TypeOp.mk.injEq, Name.mk.injEq, and_true] at h
    have hlen : n + 1 = m + 1 := by
      simpa using congrArg List.length h
    exact congrArg (· + 1) hlen
  | 0, 1 | 1, 0 | 0, _ + 2 | _ + 2, 0 | 1, _ + 2 | _ + 2, 1 =>
    simp [ctrlOps, TypeOp.function, TypeOp.bool, Name.global] at h

theorem ctrlConsts_injective : Function.Injective ctrlConsts := by
  intro a b h
  match a, b with
  | 0, 0 => rfl
  | n + 1, m + 1 =>
    simp only [ctrlConsts, Const.mk.injEq, Name.mk.injEq, and_true] at h
    have hlen : n + 1 = m + 1 := by
      simpa using congrArg List.length h
    exact hlen
  | 0, _ + 1 | _ + 1, 0 =>
    simp [ctrlConsts, Const.equality, Name.global] at h

theorem ctrlGraph_admitSyntax_isSome : (admitSyntax ctrlGraph).isSome = true := by
  decide +kernel

theorem ctrlGraph_licensed : licensedGraph ctrlTable.registry ctrlGraph = true := by
  decide +kernel

noncomputable def ctrlCache : Cache ctrlGraph :=
  Cache.admitted (Option.get_mem ctrlGraph_admitSyntax_isSome)

theorem ctrlCoreBuiltins : CoreBuiltins ctrlTable.registry ctrlGraph :=
  CoreBuiltins.of_licensedGraph ctrlGraph_licensed

theorem ctrlDecodes : DecodesTypes (ctrlCache.symbols ctrlOps ctrlConsts) ctrlGraph :=
  ctrlCache.decodes ctrlOps ctrlConsts ctrlOps_injective rfl rfl rfl

private theorem ctrlType_values :
    let τ := (ctrlCache.symbols ctrlOps ctrlConsts).type
    τ 0 = Ty.var (Name.global "A") ∧
    τ 1 = Ty.bool ∧
    τ 2 = Ty.function (Ty.var (Name.global "A")) Ty.bool ∧
    τ 3 = Ty.equality (Ty.var (Name.global "A")) ∧
    τ 4 = Ty.function Ty.bool Ty.bool ∧
    τ 5 = Ty.function (Ty.function Ty.bool Ty.bool) Ty.bool ∧
    τ 6 = Ty.equality (Ty.function Ty.bool Ty.bool) := by
  let τ := (ctrlCache.symbols ctrlOps ctrlConsts).type
  have h0 : τ 0 = Ty.var (Name.global "A") :=
    ctrlDecodes.model 0 (.var (Name.global "A")) rfl
  have h1 : τ 1 = Ty.bool := by
    have h : τ 1 = Ty.op (ctrlOps 1) [] := ctrlDecodes.model 1 (.op 1 []) rfl
    simpa [ctrlOps, Ty.bool] using h
  have h2 : τ 2 = Ty.function (Ty.var (Name.global "A")) Ty.bool := by
    have h : τ 2 = Ty.op (ctrlOps 0) [τ 0, τ 1] := ctrlDecodes.model 2 (.op 0 [0, 1]) rfl
    rw [h0, h1] at h
    exact h
  have h3 : τ 3 = Ty.equality (Ty.var (Name.global "A")) := by
    have h : τ 3 = Ty.op (ctrlOps 0) [τ 0, τ 2] := ctrlDecodes.model 3 (.op 0 [0, 2]) rfl
    rw [h0, h2] at h
    exact h
  have h4 : τ 4 = Ty.function Ty.bool Ty.bool := by
    have h : τ 4 = Ty.op (ctrlOps 0) [τ 1, τ 1] := ctrlDecodes.model 4 (.op 0 [1, 1]) rfl
    rw [h1] at h
    exact h
  have h5 : τ 5 = Ty.function (Ty.function Ty.bool Ty.bool) Ty.bool := by
    have h : τ 5 = Ty.op (ctrlOps 0) [τ 4, τ 1] := ctrlDecodes.model 5 (.op 0 [4, 1]) rfl
    rw [h4, h1] at h
    exact h
  have h6 : τ 6 = Ty.equality (Ty.function Ty.bool Ty.bool) := by
    have h : τ 6 = Ty.op (ctrlOps 0) [τ 4, τ 5] := ctrlDecodes.model 6 (.op 0 [4, 5]) rfl
    rw [h4, h5] at h
    exact h
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

theorem ctrlTableSync :
    TableSync ctrlTable coreContext ctrlGraph ctrlOps ctrlConsts
      (ctrlCache.symbols ctrlOps ctrlConsts).type := by
  have hT := ctrlType_values
  refine ⟨by decide +kernel, ?_, ctrlOps_injective, ctrlConsts_injective, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i s hget
    cases i with
    | zero =>
      have hs : s = 3 := by simpa [ctrlTable] using hget.symm
      subst hs; decide
    | succ k => simp [ctrlTable] at hget
  · intro i a hget
    match i with
    | 0 =>
      have ha : a = 2 := by simpa [ctrlTable] using hget.symm
      subst ha
      exact core_includes.1 TypeOp.function 2 function_registered
    | 1 =>
      have ha : a = 0 := by simpa [ctrlTable] using hget.symm
      subst ha
      exact core_includes.1 TypeOp.bool 0 boolean_registered
    | _ + 2 => simp [ctrlTable] at hget
  · intro i s hget
    match i with
    | 0 =>
      have hs : s = 3 := by simpa [ctrlTable] using hget.symm
      subst hs
      rw [hT.2.2.2.1]
      exact baseContext.addConstant_registered Const.equality
        (Ty.equality (.var equalityParameter)) equality_schema_formed _
    | _ + 1 => simp [ctrlTable] at hget
  · intro i n hget
    match i with
    | 0 =>
      have hn : n = Name.global "->" := by simpa [ctrlTable] using hget.symm
      subst hn; rfl
    | 1 =>
      have hn : n = Name.global "bool" := by simpa [ctrlTable] using hget.symm
      subst hn; rfl
    | _ + 2 => simp [ctrlTable] at hget
  · intro i n hget
    match i with
    | 0 =>
      have hn : n = Name.global "=" := by simpa [ctrlTable] using hget.symm
      subst hn; rfl
    | _ + 1 => simp [ctrlTable] at hget
  · intro n hn
    simp only [coreContext, baseContext, booleanContext, TheoryContext.addConstant,
      TheoryContext.addTypeOperator, TheoryContext.empty,
      constantName, operatorName, Const.equality, TypeOp.function, TypeOp.bool,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hn
    rcases hn with h | h | h
    · cases h
    · cases h; exact ⟨0, rfl⟩
    · cases h; exact ⟨1, rfl⟩
  · intro n hn
    simp only [coreContext, baseContext, booleanContext, TheoryContext.addConstant,
      TheoryContext.addTypeOperator, TheoryContext.empty,
      constantName, operatorName, Const.equality, TypeOp.function, TypeOp.bool,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hn
    rcases hn with h | h | h
    · cases h; exact ⟨0, rfl⟩
    · cases h
    · cases h

theorem ctrlGraphLicensed :
    GraphLicensed ctrlTable.registry coreContext.signature ctrlGraph ctrlOps ctrlConsts
      (ctrlCache.symbols ctrlOps ctrlConsts).type := by
  have hlic : HOLNativeHosted.licensedSince ctrlTable.registry 0 0 ctrlGraph = true :=
    (Bool.and_eq_true_iff.mp ctrlGraph_licensed).2
  exact GraphLicensed.of_licensedSince ctrlTableSync.interprets ctrlDecodes.model hlic

theorem ctrlNamed_identity :
    NamedAt (ctrlCache.symbols ctrlOps ctrlConsts).type ctrlConsts ctrlGraph 1
      Controls.identitySource := by
  have hT := ctrlType_values
  have hv : NamedAt (ctrlCache.symbols ctrlOps ctrlConsts).type ctrlConsts ctrlGraph 0
      (.var (Name.global "x") Ty.bool) := by
    simpa [hT.2.1] using
      (NamedAt.var (τ := (ctrlCache.symbols ctrlOps ctrlConsts).type) (κ := ctrlConsts)
        (g := ctrlGraph) (i := 0) (n := Name.global "x") (t := 1) (c := 0) rfl (by decide))
  simpa [Controls.identitySource, hT.2.1] using
    (NamedAt.abs (τ := (ctrlCache.symbols ctrlOps ctrlConsts).type) (κ := ctrlConsts)
      (g := ctrlGraph) (i := 1) (n := Name.global "x") (ty := 1) (b := 0) (c := 2) rfl (by decide) hv)

theorem ctrlNamed_identityPredicate :
    NamedAt (ctrlCache.symbols ctrlOps ctrlConsts).type ctrlConsts ctrlGraph 3
      identityPredicateSource := by
  have hT := ctrlType_values
  have heq : NamedAt (ctrlCache.symbols ctrlOps ctrlConsts).type ctrlConsts ctrlGraph 2
      (.const Const.equality (Ty.equality Controls.identityTerm.ty)) := by
    simpa [ctrlConsts, Controls.identityTerm, hT.2.2.2.2.2.2] using
      (NamedAt.const (τ := (ctrlCache.symbols ctrlOps ctrlConsts).type) (κ := ctrlConsts)
        (g := ctrlGraph) (i := 2) (k := 0) (t := 6) (c := 3) rfl (by decide))
  exact NamedAt.app (i := 3) (f := 2) (a := 1) (c := 4) rfl heq ctrlNamed_identity

theorem ctrlRepresents_identityExistence :
    Represents (ctrlCache.symbols ctrlOps ctrlConsts) ctrlGraph #[] ⟨[], 5, []⟩
      identityExistence := by
  have hT := ctrlType_values
  let w := ctrlCache.symbols ctrlOps ctrlConsts
  have hBound : TermAt w.type w.constant ctrlGraph 1 (.bound 0) :=
    TermAt.bound (by rfl)
  have hId : TermAt w.type w.constant ctrlGraph 2 Controls.identityTerm.term := by
    have h := TermAt.lam (τ := w.type) (κ := w.constant) (g := ctrlGraph) (i := 2) (d := 1) (b := 1)
      (by rfl) hBound
    simpa [Controls.identityTerm, w, hT.2.1] using h
  have hEqC : TermAt w.type w.constant ctrlGraph 3
      (.const Const.equality (Ty.equality Controls.identityTerm.ty)) := by
    have h : TermAt w.type w.constant ctrlGraph 3 (.const (ctrlConsts 0) (w.type 6)) :=
      TermAt.const (τ := w.type) (κ := w.constant) (g := ctrlGraph) (i := 3) (c := 0) (ty := 6)
        (by rfl)
    rw [show ctrlConsts 0 = Const.equality from rfl, hT.2.2.2.2.2.2] at h
    exact h
  have hHalf : TermAt w.type w.constant ctrlGraph 4 identityPredicate.term :=
    TermAt.app (by rfl) hEqC hId
  have hConcl : HasTerm w ctrlGraph 5 identityExistence.sequent.concl :=
    TermAt.app (by rfl) hHalf hId
  refine ⟨hConcl, ?_, ?_⟩
  · intro x; simp [identityExistence, Theorem.emptyResult]
  · intro s; simp [identityExistence, Theorem.emptyResult]

theorem ctrlLive_identityExistence :
    LiveParts (ctrlCache.symbols ctrlOps ctrlConsts) ctrlGraph #[] ⟨[], 5, []⟩ :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Independent `TheoryDerives` proof for `identityExistence` in `coreContext`
(lifting `REFL` on `λx:bool. x` with zero axioms). -/
theorem identityExistence_theoryDerives (policy : AxiomPolicy) :
    TheoryDerives policy coreContext identityExistence := by
  have hBoolFormed : TypeFormed coreContext.signature Ty.bool :=
    boolean_formed.mono core_includes
  have hFnReg : coreContext.signature.typeOperators TypeOp.function = some 2 :=
    core_includes.1 TypeOp.function 2 function_registered
  have hIdTyFormed : TypeFormed coreContext.signature Controls.identityTerm.ty :=
    TypeFormed.function _ hFnReg hBoolFormed hBoolFormed
  have hEqTyFormed : TypeFormed coreContext.signature (Ty.equality Controls.identityTerm.ty) :=
    TypeFormed.function _ hFnReg hIdTyFormed (TypeFormed.function _ hFnReg hIdTyFormed hBoolFormed)
  have hIdAnn : AnnotationsFormed coreContext.signature Controls.identityTerm.term :=
    .abs hBoolFormed (.bound 0)
  refine TheoryDerives.inference (request := .refl Controls.identityTerm) ?_ ?_ ?_ ?_
  · exact ⟨_, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro ty hty; simp [InferenceFormation.types] at hty
    · intro tm htm
      simp only [InferenceFormation.terms, List.mem_singleton] at htm
      subst htm
      exact hIdAnn
  · intro p hp; simp [InferenceRequest.premises] at hp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hEqInst : ConstantInstance coreContext.signature Const.equality
          (Ty.equality Controls.identityTerm.ty) := by
        refine ⟨Ty.equality (.var equalityParameter), ⟨[(equalityParameter, Controls.identityTerm.ty)]⟩,
          baseContext.addConstant_registered Const.equality _ equality_schema_formed _, ?_⟩
        simp [Ty.equality, Ty.function, Ty.bool, TypeSubst.lookup, equalityParameter]
      simp only [identityExistence, Theorem.emptyResult, CanonicalTerm.equalityOfSameType,
        CanonicalTerm.equalityDB]
      exact .app (.app (.constant hEqTyFormed hEqInst) hIdAnn) hIdAnn
    · intro h hh; simp [identityExistence, Theorem.emptyResult] at hh
    · intro s hs; simp [identityExistence, Theorem.emptyResult] at hs

/-- Independent admission of `identity := λx:bool. x` in `coreContext` (with no
premise that `installConstant` ran). -/
theorem identity_constant_admitted_in_core :
    ∃ res, admitConstantInTheory coreContext certificates (Name.global "identity")
      Controls.identitySource = some res := by
  apply Option.isSome_iff_exists.mp
  rw [admitConstantInTheory_isSome_iff]
  have hBase := (admitConstantInTheory_isSome_iff baseContext certificates
    (Name.global "identity") Controls.identitySource).mp identity_definition_admitted
  obtain ⟨defC, hChk, hTyF, hFreshBase, hAdm⟩ := hBase
  have hChkCore : checkSource coreContext.signature certificates Controls.identitySource = some defC := by
    have hEq : defC = Controls.identityTerm :=
      Option.some.inj (hChk.symm.trans identity_source_admitted)
    subst hEq
    simp only [checkSource, Controls.identitySource_checked, bind, Option.bind,
      Controls.identityTerm, annotationsFormedB, typeFormedB, Ty.bool,
      core_includes.1 TypeOp.bool 0 boolean_registered, List.attach_nil, List.all_nil]
    rfl
  refine ⟨defC, hChkCore, hTyF.mono core_includes, ?_, hAdm⟩
  simp [coreContext, baseContext, booleanContext, TheoryContext.addConstant,
    TheoryContext.addTypeOperator, TheoryContext.empty,
    constantName, operatorName, Const.equality, TypeOp.bool, TypeOp.function, Name.global]

/-- Independent admission of `identityTypeRequest` in `coreContext` via
`admitSourceTypeInTheory` (with no premise that `installType` ran). -/
theorem identity_type_admitted_in_core :
    ∃ res, admitSourceTypeInTheory coreContext equalityCertificates identityTypeRequest = some res := by
  apply Option.isSome_iff_exists.mp
  rw [admitSourceTypeInTheory_isSome_eq,
    admitTypeInTheory_eq_fromApplication coreContext equalityCertificates identityTypeRequest
      identityPredicate Controls.identityTerm identityType_application]
  exact identityType_admitted

/-! ### Positive Control 1: Independent Constant Admission → Native `installConstant` -/

theorem identity_constant_roundtrip (policy : AxiomPolicy) [DecidablePred policy] :
    ∃ (res : ContextConstantDefinitionResult) (out : ConstantInstallResult ctrlTable ctrlCache),
      admitConstantInTheory coreContext certificates (Name.global "identity")
        Controls.identitySource = some res ∧
      installConstant ctrlTable ctrlCache (Name.global "identity") 1 ("ctrl", 1) = some out ∧
      out.constId = 1 ∧
      out.parts.grants = [] ∧
      CoreBuiltins out.declTable.registry out.graph ∧
      TheoryDerives policy res.context res.output.definitionTheorem := by
  obtain ⟨res, hAdm⟩ := identity_constant_admitted_in_core
  obtain ⟨out, _, hExec, hCore', _, _, hDer, _, _, _, _, _⟩ :=
    installConstant_complete (grants := #[]) hAdm ctrlNamed_identity ctrlDecodes ctrlTableSync
      ctrlGraphLicensed ctrlCoreBuiltins ("ctrl", 1) policy #[]
  have hConstId : out.constId = 1 := by
    unfold installConstant at hExec
    obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hExec
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨_, _, h3⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨_, _, h4⟩ := Option.bind_eq_some_iff.mp h3
    obtain ⟨_, _, h5⟩ := Option.bind_eq_some_iff.mp h4
    obtain ⟨_, _, h6⟩ := Option.bind_eq_some_iff.mp h5
    obtain ⟨_, _, h7⟩ := Option.bind_eq_some_iff.mp h6
    obtain ⟨_, _, h8⟩ := Option.bind_eq_some_iff.mp h7
    obtain ⟨_, _, h9⟩ := Option.bind_eq_some_iff.mp h8
    obtain ⟨_, _, h10⟩ := Option.bind_eq_some_iff.mp h9
    split at h10
    · cases Option.some.inj h10; rfl
    · contradiction
  exact ⟨res, out, hAdm, hExec, hConstId, by rw [out.parts_eq], hCore', hDer⟩

/-! ### Positive Control 2: Independent Type Admission → Native Two-Output `installType` -/

theorem identity_type_roundtrip (policy : AxiomPolicy) [DecidablePred policy] :
    ∃ (res : SourceTypeDefinitionResult)
      (out : TypeInstallResult ctrlTable ctrlCache ⟨[], 5, []⟩),
      admitSourceTypeInTheory coreContext equalityCertificates identityTypeRequest = some res ∧
      installType ctrlTable ctrlCache
        identityTypeRequest.typeName identityTypeRequest.abstractionName
        identityTypeRequest.representationName identityTypeRequest.typeVariables
        3 0 ⟨[], 5, []⟩ ("ctrl", 2) = some out ∧
      out.absRepParts.grants = [] ∧
      out.repAbsParts.grants = [] ∧
      CoreBuiltins out.declTable.registry out.graph ∧
      TheoryDerives policy res.context res.output.abstractionRepresentationTheorem ∧
      TheoryDerives policy res.context res.output.representationAbstractionTheorem := by
  obtain ⟨res, hAdm⟩ := identity_type_admitted_in_core
  obtain ⟨out, _, hExec, hCore', _, _, hDer1, hDer2, _, _, _, _, _, _⟩ :=
    installType_complete (witnessSlot := 0) hAdm (by intro v hv; cases hv)
      ctrlNamed_identityPredicate ctrlRepresents_identityExistence
      ctrlLive_identityExistence (by intro k hk; cases hk)
      ctrlDecodes ctrlTableSync ctrlGraphLicensed ctrlCoreBuiltins
      ("ctrl", 2) policy #[identityExistence] rfl (identityExistence_theoryDerives policy)
  exact ⟨res, out, hAdm, hExec, by rw [out.absRep_eq], by rw [out.repAbs_eq], hCore', hDer1, hDer2⟩

/-! ### Positive Control 3: Chained Constant → Two-Output Type Completeness Composition -/

theorem chained_constant_then_type_roundtrip (policy : AxiomPolicy) [DecidablePred policy] :
    ∃ (res1 : ContextConstantDefinitionResult)
      (out1 : ConstantInstallResult ctrlTable ctrlCache)
      (res2 : SourceTypeDefinitionResult)
      (out2 : TypeInstallResult out1.declTable out1.cache ⟨[], 5, []⟩),
      installConstant ctrlTable ctrlCache (Name.global "identity") 1 ("ctrl", 1) = some out1 ∧
      installType out1.declTable out1.cache
        identityTypeRequest.typeName identityTypeRequest.abstractionName
        identityTypeRequest.representationName identityTypeRequest.typeVariables
        3 0 ⟨[], 5, []⟩ ("ctrl", 2) = some out2 ∧
      CoreBuiltins out2.declTable.registry out2.graph ∧
      TheoryDerives policy res1.context res1.output.definitionTheorem ∧
      TheoryDerives policy res2.context res2.output.abstractionRepresentationTheorem ∧
      TheoryDerives policy res2.context res2.output.representationAbstractionTheorem := by
  obtain ⟨res1, hAdm1⟩ := identity_constant_admitted_in_core
  obtain ⟨out1, _, hExec1, hCore1, hAdm1', _, hDerConst1, _, hSync1, hDec1, hLic1, hTrans1⟩ :=
    installConstant_complete hAdm1 ctrlNamed_identity ctrlDecodes ctrlTableSync
      ctrlGraphLicensed ctrlCoreBuiltins ("ctrl", 1) policy #[]
  let consts1 := updateFresh ctrlConsts out1.constId res1.output.constant
  let w1 := out1.cache.symbols ctrlOps consts1
  have hInc1 : coreContext.signature.Includes res1.context.signature :=
    (admitConstantInTheory_result hAdm1').2.2.1
  have hNames1 : res1.context.names = insert (.constant (Name.global "identity")) coreContext.names :=
    (admitConstantInTheory_result hAdm1').2.2.2.1
  -- Lift independent type admission to res1.context via fresh signature-realizing witnesses
  obtain ⟨wRes1, hRealRes1⟩ := exists_instanceWitnesses res1.context.signature
  have hAdm2 : ∃ res2, admitSourceTypeInTheory res1.context wRes1
      identityTypeRequest = some res2 := by
    apply Option.isSome_iff_exists.mp
    rw [admitSourceTypeInTheory_isSome_eq,
      admitTypeInTheory_eq_fromApplication res1.context wRes1 identityTypeRequest
        identityPredicate Controls.identityTerm identityType_application,
      admitTypeInTheoryFromApplication_isSome_iff]
    have hCoreOk := (admitTypeInTheoryFromApplication_isSome_iff coreContext equalityCertificates
      identityTypeRequest identityPredicate Controls.identityTerm identityType_application).mp
      identityType_admitted
    obtain ⟨hAnnP, hAnnW, hWitTyF, hFnAr, hTypeAdmCore⟩ := hCoreOk
    have hAnnP1 : annotationsFormedB res1.context.signature wRes1 identityPredicate.term = true :=
      annotationsFormedB_complete res1.context.signature wRes1 hRealRes1
        ((annotationsFormedB_sound coreContext.signature equalityCertificates hAnnP).mono hInc1)
    have hAnnW1 : annotationsFormedB res1.context.signature wRes1 Controls.identityTerm.term = true :=
      annotationsFormedB_complete res1.context.signature wRes1 hRealRes1
        ((annotationsFormedB_sound coreContext.signature equalityCertificates hAnnW).mono hInc1)
    refine ⟨hAnnP1, hAnnW1, hWitTyF.mono hInc1, hInc1.1 TypeOp.function 2 hFnAr, ?_⟩
    refine ⟨?_, hTypeAdmCore.2.1, hTypeAdmCore.2.2⟩
    rw [hNames1]
    refine ⟨?_, ?_, ?_, hTypeAdmCore.1.2.2.2⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with hc | hold
      · cases hc
      · exact hTypeAdmCore.1.1 hold
    · intro hmem
      rcases Finset.mem_insert.mp hmem with hc | hold
      · simp [identityTypeRequest, Name.global] at hc
      · exact hTypeAdmCore.1.2.1 hold
    · intro hmem
      rcases Finset.mem_insert.mp hmem with hc | hold
      · simp [identityTypeRequest, Name.global] at hc
      · exact hTypeAdmCore.1.2.2.1 hold
  obtain ⟨res2, hAdm2⟩ := hAdm2
  -- Transport NamedAt, Represents, LiveParts, and TheoryDerives across out1.grows
  have hOlder0 : TypeOrder ctrlGraph := (checkTerms_spec ctrlCache.checked).2.1
  have hTyAgree : ∀ i < ctrlGraph.types.size, w1.type i = (ctrlCache.symbols ctrlOps ctrlConsts).type i :=
    fun i hi => type_agreement_updated out1.grows.grows hOlder0 ctrlGraphLicensed
      (fun _ _ => rfl) ctrlDecodes.model hDec1.model hi
  have hConstAgree0 : consts1 0 = Const.equality := by
    have hNotEq : ctrlConsts 0 ≠ res1.output.constant := by
      obtain ⟨_, _, _, _, _, hProv, _, _⟩ :=
        checkConstantDefinition_result (admitConstantInTheory_result hAdm1').2.2.2.2.1
      rw [hProv]
      intro h; simp [ctrlConsts, Const.equality, Name.global] at h
    have hOutId : out1.constId = 1 := by
      unfold installConstant at hExec1
      obtain ⟨_, _, t1⟩ := Option.bind_eq_some_iff.mp hExec1
      obtain ⟨_, _, t2⟩ := Option.bind_eq_some_iff.mp t1
      obtain ⟨_, _, t3⟩ := Option.bind_eq_some_iff.mp t2
      obtain ⟨_, _, t4⟩ := Option.bind_eq_some_iff.mp t3
      obtain ⟨_, _, t5⟩ := Option.bind_eq_some_iff.mp t4
      obtain ⟨_, _, t6⟩ := Option.bind_eq_some_iff.mp t5
      obtain ⟨_, _, t7⟩ := Option.bind_eq_some_iff.mp t6
      obtain ⟨_, _, t8⟩ := Option.bind_eq_some_iff.mp t7
      obtain ⟨_, _, t9⟩ := Option.bind_eq_some_iff.mp t8
      obtain ⟨_, _, t10⟩ := Option.bind_eq_some_iff.mp t9
      split at t10
      · cases Option.some.inj t10; rfl
      · contradiction
    dsimp only [consts1]
    rw [hOutId]
    exact updateFresh_of_lt (fun i hi => by
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0; exact hNotEq) (by decide)
  have hNamed1 : NamedAt w1.type consts1 out1.graph 3 identityPredicateSource := by
    have hT := ctrlType_values
    have hNam := out1.grows.names
    have hTy1 : w1.type 1 = Ty.bool := (hTyAgree 1 (by decide)).trans hT.2.1
    have hTy6 : w1.type 6 = Ty.equality Controls.identityTerm.ty :=
      (hTyAgree 6 (by decide)).trans hT.2.2.2.2.2.2
    have h1Live : 1 < out1.graph.types.size := lt_of_lt_of_le (by decide) out1.grows.grows.types_size_le
    have h6Live : 6 < out1.graph.types.size := lt_of_lt_of_le (by decide) out1.grows.grows.types_size_le
    have hv : NamedAt w1.type consts1 out1.graph 0 (.var (Name.global "x") Ty.bool) := by
      simpa [hTy1] using (NamedAt.var (τ := w1.type) (κ := consts1) (g := out1.graph)
        (i := 0) (n := Name.global "x") (t := 1) (c := 0) (hNam ▸ rfl) h1Live)
    have hid : NamedAt w1.type consts1 out1.graph 1 Controls.identitySource := by
      simpa [Controls.identitySource, hTy1] using
        (NamedAt.abs (τ := w1.type) (κ := consts1) (g := out1.graph)
          (i := 1) (n := Name.global "x") (ty := 1) (b := 0) (c := 2) (hNam ▸ rfl) h1Live hv)
    have heq : NamedAt w1.type consts1 out1.graph 2
        (.const Const.equality (Ty.equality Controls.identityTerm.ty)) := by
      simpa [hConstAgree0, hTy6] using
        (NamedAt.const (τ := w1.type) (κ := consts1) (g := out1.graph)
          (i := 2) (k := 0) (t := 6) (c := 3) (hNam ▸ rfl) h6Live)
    exact NamedAt.app (i := 3) (f := 2) (a := 1) (c := 4) (hNam ▸ rfl) heq hid
  have hRep1 : Represents w1 out1.graph #[] ⟨[], 5, []⟩ identityExistence :=
    hTrans1 ⟨[], 5, []⟩ identityExistence (by decide +kernel) (by intro _ h; cases h)
      (by intro _ h; cases h) ctrlLive_identityExistence ctrlRepresents_identityExistence
  have hLive1 : LiveParts w1 out1.graph #[] ⟨[], 5, []⟩ :=
    ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hDerExist1 : TheoryDerives policy res1.context identityExistence :=
    TheoryDerives.weaken hInc1 (identityExistence_theoryDerives policy)
  obtain ⟨out2, _, hExec2, hCore2, _, _, hDer1, hDer2, _, _, _, _, _, _⟩ :=
    installType_complete (witnessSlot := 0) hAdm2 (by intro v hv; cases hv)
      hNamed1 hRep1 hLive1 (by intro k hk; cases hk)
      hDec1 hSync1 hLic1 hCore1 ("ctrl", 2) policy #[identityExistence] rfl hDerExist1
  exact ⟨res1, out1, res2, out2, hExec1, hExec2, hCore2, hDerConst1, hDer1, hDer2⟩

/-! ### Negative & Boundary Controls -/

/-- Exact justification for `hGlobalParams`: a non-global type parameter name
(with non-empty namespace components) is deterministically refused by
`sortedGlobalParams`. -/
theorem nonGlobalParam_refused :
    sortedGlobalParams [⟨["ns"], "A"⟩] = none := by
  decide +kernel

/-- Global type parameters deduplicate and sort lexicographically. -/
theorem polymorphic_globalParams_sorted :
    sortedGlobalParams [Name.global "B", Name.global "A", Name.global "B"] =
      some [Name.global "A", Name.global "B"] := by
  have hle : ("A" ≤ "B") := by decide
  simp [sortedGlobalParams, globalTexts?, List.dedup, List.pwFilter, Name.global, hle]

/-- Duplicate constant installation after a successful `installConstant_complete`
round-trip is refused natively. -/
theorem duplicate_constant_after_complete_refused (policy : AxiomPolicy) [DecidablePred policy] :
    ∃ out : ConstantInstallResult ctrlTable ctrlCache,
      installConstant ctrlTable ctrlCache (Name.global "identity") 1 ("ctrl", 1) = some out ∧
      installConstant out.declTable out.cache (Name.global "identity") 1 ("ctrl", 3) = none := by
  obtain ⟨_, out, _, hExec, _, _, _, _⟩ := identity_constant_roundtrip policy
  have hNotFresh : out.declTable.constNameFresh (Name.global "identity") = false := by
    unfold installConstant at hExec
    obtain ⟨_, _, t1⟩ := Option.bind_eq_some_iff.mp hExec
    obtain ⟨_, _, t2⟩ := Option.bind_eq_some_iff.mp t1
    obtain ⟨_, _, t3⟩ := Option.bind_eq_some_iff.mp t2
    obtain ⟨_, _, t4⟩ := Option.bind_eq_some_iff.mp t3
    obtain ⟨_, _, t5⟩ := Option.bind_eq_some_iff.mp t4
    obtain ⟨_, _, t6⟩ := Option.bind_eq_some_iff.mp t5
    obtain ⟨_, _, t7⟩ := Option.bind_eq_some_iff.mp t6
    obtain ⟨_, _, t8⟩ := Option.bind_eq_some_iff.mp t7
    obtain ⟨_, _, t9⟩ := Option.bind_eq_some_iff.mp t8
    obtain ⟨_, _, t10⟩ := Option.bind_eq_some_iff.mp t9
    split at t10
    · cases Option.some.inj t10
      simp [DeclTable.constNameFresh, DeclTable.addConstant]
    · contradiction
  refine ⟨out, hExec, ?_⟩
  unfold installConstant
  simp [hNotFresh, guard]

#print axioms ctrlTableSync
#print axioms ctrlGraphLicensed
#print axioms identity_constant_roundtrip
#print axioms identity_type_roundtrip
#print axioms chained_constant_then_type_roundtrip
#print axioms nonGlobalParam_refused
#print axioms polymorphic_globalParams_sorted
#print axioms duplicate_constant_after_complete_refused

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompletenessControls
