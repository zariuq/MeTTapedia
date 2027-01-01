module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
public import Mettapedia.GSLT.Compilation.Correctness.SourceTheoryInterpretation
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredObservations
public import Mettapedia.GSLT.Compilation.Correctness.RepeatedOperations
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

/-!
# The Compile-on-Morphisms Square across Observation Classes

Connects the single `DerivedSigMor`-backed `SourceInterpretation` object directly to:

1. **General `DerivedSigMor` ↔ `OperatorTemplates.Action` transport**:
   any `DerivedSigMor` between `aritySignature`s realizing a pattern function (`RealizesPattern`)
   or an `OperatorTemplates.Action` (`RealizesAction`) commutes with `applyErased`, composes
   strictly via `DerivedSigMor.comp`, and (when linear and checked) automatically inherits
   general substitution, congruence-closure, matcher, and firing transport.
2. **The compile-on-morphisms square for three separate preservation classes** between authored
   stages `A B : AuthoredStages.Stage`, each backed by a `SourceInterpretation`:
   - **Step-preserving** (`StepPreserving`): `A.comparison.hom ≫ f.compiledHom = f.sourceHom ≫ B.comparison.hom`
     in `OperationalTheory`, preserving compiled firings, conversions, and traces; also lifts
     directly from linear `DerivedSigMor`s (`StepPreserving.ofLinearChecked`) and wires into
     `AuthoredCompilation.Issued` and `IndDiagram AuthoredStages.Language`.
   - **Path-preserving** (`PathPreserving`): `A.paths.hom ≫ f.compiledHom = f.sourceHom ≫ B.paths.hom`
     in `PathTheory` (and its closure in `OperationalTheory`), preserving compiled reachability
     and lifting directly from copying/derived `DerivedSigMor`s (`PathPreserving.ofCopies`) into
     `IndDiagram AuthoredStages.Paths.Language`.
   - **Covered** (`Covered`): `A.cover.hom ≫ f.compiledHom = f.sourceHom ≫ B.cover.hom`
     in `CoveredTheory`, preserving all four modal observations (`semanticDiamond`, `semanticReach`,
     `allNext`, `mustReach`), finite Hennessy–Milner formulas, observed bisimilarity, and infinite
     compiled execution lifting, wired into `IndDiagram AuthoredStages.Covered.Language`.
3. **End-to-end wiring of `SourceTheoryInterpretation`**: connects the same `SourceInterpretation`
   simultaneously to `ContextualPresentation` (`IndDiagram ContextualPresentation`) and the three
   authored-stage `IndDiagram` consumers.
4. **Separation controls**: proves strictly that path-preserving does not imply step-preserving
   (using a doubling derived template) and step-preserving does not imply covered (using a
   non-conservative rule extension).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CompilationMorphisms

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Equivalent)
open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity DerivedSigMor VarMap mapVar)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticDiamond semanticReach equalityGSLT)
open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
open Mettapedia.GSLT.Control
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

/-! ## Part 1: `RealizesPattern`, Composition, and Linear `DerivedSigMor` Transport -/

/-- A `DerivedSigMor` between `aritySignature`s realizes a pattern function `f` when it acts
as the identity on sorts and `readbackTerm (F.mapTerm ... t) = f (readbackTerm t)` for every
formed open term `t`. Closed under identity and `DerivedSigMor.comp`. -/
def RealizesPattern {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt))
    (f : Pattern → Pattern) : Prop :=
  F.sortMap = id ∧
    ∀ {Γ : Ctx (aritySignature src)} {Δ : Ctx (aritySignature tgt)}
      (ν : VarMap F.sortMap Γ Δ),
      (∀ v : Var Γ (), natOfUnitVar (ν () v) = natOfUnitVar v) →
      ∀ {s : (aritySignature src).Srt}
        (t : Term (signature (aritySignature src) (fvarDecl src)) Γ s),
        readbackTerm (F.mapTerm (fvarDecl src) ν t) = f (readbackTerm t)

theorem RealizesPattern.ofCatamorphism {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)}
    {opAction : String → List Pattern → Pattern}
    (hCata : ArityCatamorphism F opAction) :
    RealizesPattern F (patternCata opAction) :=
  ⟨hCata.sort_id, fun {_ _} ν hν {_} t => readback_mapTerm_catamorphism hCata ν hν t⟩

/-- Any `RealizesPattern F f` determines `applyErased F` unconditionally (both exact formation
errors and accepted results). -/
theorem RealizesPattern.applyErased_eq {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)} {f : Pattern → Pattern}
    (hReal : RealizesPattern F f) (p : Pattern) :
    applyErased F p =
      match checkPatternArity src p with
      | .error e => .error e
      | .ok () => .ok (f p) := by
  have hMap := formPattern_exceptUnit src (maxBVarDepth p) p (Nat.le_refl _)
  unfold applyErased
  simp only [bind, Except.bind, pure, Except.pure]
  cases hf : formPattern src (maxBVarDepth p) p (Nat.le_refl _) with
  | error e => rw [hf] at hMap; rw [← hMap]; rfl
  | ok t =>
      rw [hf] at hMap; rw [← hMap]; simp only [exceptUnit]
      have hSort : F.sortMap = id := hReal.1
      have hν : ∀ v : Var (List.replicate (maxBVarDepth p) ()) (),
          natOfUnitVar (mapVar F.sortMap () v) = natOfUnitVar v := by
        cases hSort; exact natOfUnitVar_mapVar_id
      have hRead := readback_formPattern src (maxBVarDepth p) p (Nat.le_refl _) t hf
      have hRun := hReal.2 (mapVar F.sortMap) hν t
      exact congrArg Except.ok (hRun.trans (congrArg f hRead))

theorem RealizesPattern.applyErased_of_wf {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)} {f : Pattern → Pattern}
    (hReal : RealizesPattern F f) {p : Pattern} (wf : ArityWellFormed src p) :
    applyErased F p = .ok (f p) := by
  rw [hReal.applyErased_eq]
  have hOk := (checkPatternArity_isOk_iff src p).mpr wf
  cases hc : checkPatternArity src p with
  | error _ => rw [hc] at hOk; simp [Except.isOk, Except.toBool] at hOk
  | ok u => cases u; rfl

private theorem readbackTerm_heq {tgt : List (String × Nat)}
    {d₁ d₂ : String → MetaArity (aritySignature tgt)} (hd : d₁ = d₂)
    {Γ₁ Γ₂ : Ctx (aritySignature tgt)} (hΓ : Γ₁ = Γ₂)
    {s₁ s₂ : (aritySignature tgt).Srt} (hs : s₁ = s₂)
    {t₁ : Term (signature (aritySignature tgt) d₁) Γ₁ s₁}
    {t₂ : Term (signature (aritySignature tgt) d₂) Γ₂ s₂}
    (ht : HEq t₁ t₂) :
    readbackTerm t₁ = readbackTerm t₂ := by
  subst hd; subst hΓ; subst hs; cases ht; rfl

private theorem natOfUnitVar_liftRen {declared : List (String × Nat)}
    {Γ Δ : Ctx (aritySignature declared)} (bs : List (aritySignature declared).Srt)
    (ρ : Mettapedia.OSLF.Binding.Ren (aritySignature declared) Γ Δ)
    (hρ : ∀ v : Var Γ (), natOfUnitVar (ρ () v) = natOfUnitVar v) :
    ∀ v : Var (bs ++ Γ) (),
      natOfUnitVar (Mettapedia.OSLF.Binding.liftRen ρ bs () v) = natOfUnitVar v := by
  induction bs with
  | nil => exact hρ
  | cons _ bs ih =>
      intro v
      cases v with
      | zero => rfl
      | succ v' => exact congrArg Nat.succ (ih v')

mutual
private theorem readbackTerm_rename {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)} :
    ∀ {Γ Δ : Ctx (aritySignature declared)} (ρ : Mettapedia.OSLF.Binding.Ren (aritySignature declared) Γ Δ),
      (∀ v : Var Γ (), natOfUnitVar (ρ () v) = natOfUnitVar v) →
      ∀ {s : (aritySignature declared).Srt} (t : Term (signature (aritySignature declared) d) Γ s),
        readbackTerm (Mettapedia.OSLF.Binding.rename (S := signature (aritySignature declared) d) ρ t) =
          readbackTerm t
  | _, _, _, hρ, (), .var v => congrArg Pattern.bvar (hρ v)
  | _, _, _, _, (), .op (.inr (.mk _)) _ => rfl
  | _, _, ρ, hρ, (), .op (.inl (.apply label _ _)) args =>
      congrArg (Pattern.apply label) (readbackArgs_rename ρ hρ args)
  | _, _, ρ, hρ, (), .op (.inl (.lambda name)) (.cons head .nil) =>
      congrArg (Pattern.lambda name)
        (readbackTerm_rename (Mettapedia.OSLF.Binding.liftRen ρ [()])
          (natOfUnitVar_liftRen [()] ρ hρ) head)
  | _, _, ρ, hρ, (), .op (.inl (.multiLambda n names)) (.cons head .nil) =>
      congrArg (Pattern.multiLambda n names)
        (readbackTerm_rename (Mettapedia.OSLF.Binding.liftRen ρ (List.replicate n ()))
          (natOfUnitVar_liftRen (List.replicate n ()) ρ hρ) head)
  | _, _, ρ, hρ, (), .op (.inl .subst) (.cons body (.cons repl .nil)) =>
      congrArg₂ Pattern.subst
        (readbackTerm_rename (Mettapedia.OSLF.Binding.liftRen ρ [()])
          (natOfUnitVar_liftRen [()] ρ hρ) body)
        (readbackTerm_rename ρ hρ repl)
  | _, _, ρ, hρ, (), .op (.inl (.collection kind _ rest)) args =>
      congrArg (fun ys => Pattern.collection kind ys rest) (readbackArgs_rename ρ hρ args)

private theorem readbackArgs_rename {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)} :
    ∀ {as : List (MetaArity (aritySignature declared))}
      {Γ Δ : Ctx (aritySignature declared)} (ρ : Mettapedia.OSLF.Binding.Ren (aritySignature declared) Γ Δ),
      (∀ v : Var Γ (), natOfUnitVar (ρ () v) = natOfUnitVar v) →
      (ts : Args (signature (aritySignature declared) d) as Γ) →
      readbackArgs (Mettapedia.OSLF.Binding.renameArgs (S := signature (aritySignature declared) d) ρ ts) =
        readbackArgs ts
  | [], _, _, _, _, .nil => rfl
  | (bs, _) :: _, _, _, ρ, hρ, .cons head tail =>
      congrArg₂ List.cons
        (readbackTerm_rename (Mettapedia.OSLF.Binding.liftRen ρ bs)
          (natOfUnitVar_liftRen bs ρ hρ) head)
        (readbackArgs_rename ρ hρ tail)
end

/-- **Identity Law for `RealizesPattern`**: `DerivedSigMor.ident` realizes `id` directly via
`DerivedSigMor.mapTerm_ident`. -/
theorem RealizesPattern.ident (declared : List (String × Nat)) :
    RealizesPattern (DerivedSigMor.ident (aritySignature declared)) id := by
  refine ⟨rfl, fun {_ _} ν hν {_} t => ?_⟩
  have hId := DerivedSigMor.mapTerm_ident (fvarDecl declared) ν t
  have hRead : readbackTerm ((DerivedSigMor.ident (aritySignature declared)).mapTerm (fvarDecl declared) ν t) =
      readbackTerm (Mettapedia.OSLF.Binding.rename (S := signature (aritySignature declared) (fvarDecl declared)) ν t) :=
    readbackTerm_heq (DerivedSigMor.declaration_id (fvarDecl declared)) rfl rfl hId
  exact hRead.trans (readbackTerm_rename ν hν t)

private theorem mapDeclaration_fvarDecl_eq {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt)) (hSort : F.sortMap = id) :
    F.mapDeclaration (fvarDecl src) = fvarDecl tgt := by
  funext x
  change ([], F.sortMap ()) = ([], ())
  rw [hSort]; rfl

/-- **Composition Law for `RealizesPattern`**: composing `DerivedSigMor`s composes the realized
pattern actions directly via `DerivedSigMor.mapTerm_comp`, with no intermediate re-formation. -/
theorem RealizesPattern.comp {src mid tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature mid)}
    {G : DerivedSigMor (aritySignature mid) (aritySignature tgt)}
    {f g : Pattern → Pattern}
    (hF : RealizesPattern F f) (hG : RealizesPattern G g) :
    RealizesPattern (F.comp G) (g ∘ f) := by
  cases F with | mk smF tmplF =>
  cases G with | mk smG tmplG =>
  have hSF : smF = id := hF.1
  have hSG : smG = id := hG.1
  subst hSF; subst hSG
  refine ⟨rfl, ?_⟩
  intro Γ Δ ν hν s t
  cases s
  let F' : DerivedSigMor (aritySignature src) (aritySignature mid) := ⟨id, tmplF⟩
  let G' : DerivedSigMor (aritySignature mid) (aritySignature tgt) := ⟨id, tmplG⟩
  have hDecl : F'.mapDeclaration (fvarDecl src) = fvarDecl mid := mapDeclaration_fvarDecl_eq F' rfl
  let νF : VarMap F'.sortMap Γ Γ := fun _ v => v
  have hMapComp : HEq (G'.mapTerm (F'.mapDeclaration (fvarDecl src)) ν (F'.mapTerm (fvarDecl src) νF t))
      ((F'.comp G').mapTerm (fvarDecl src) ν t) :=
    F'.mapTerm_comp G' (fvarDecl src) νF ν t
  let midTerm : Term (signature (aritySignature mid) (fvarDecl mid)) Γ () :=
    hDecl ▸ (F'.mapTerm (fvarDecl src) νF t)
  have hMidHeq : HEq (F'.mapTerm (fvarDecl src) νF t) midTerm := by
    dsimp only [midTerm]; cases hDecl; rfl
  have hGHeq : HEq (G'.mapTerm (F'.mapDeclaration (fvarDecl src)) ν (F'.mapTerm (fvarDecl src) νF t))
      (G'.mapTerm (fvarDecl mid) ν midTerm) :=
    DerivedSigMor.mapTerm_heq G' hDecl ν hMidHeq
  have hRead1 : readbackTerm ((F'.comp G').mapTerm (fvarDecl src) ν t) =
      readbackTerm (G'.mapTerm (fvarDecl mid) ν midTerm) :=
    readbackTerm_heq (by rw [← F'.declaration_comp G', hDecl]) rfl rfl (hMapComp.symm.trans hGHeq)
  have hReadMid : readbackTerm midTerm = readbackTerm (F'.mapTerm (fvarDecl src) νF t) :=
    readbackTerm_heq hDecl.symm rfl rfl hMidHeq.symm
  rw [hRead1, hG.2 ν hν midTerm, hReadMid, hF.2 νF (fun _ => rfl) t]
  rfl

/-- Pattern catamorphism with `OperatorTemplates.build act` equals `OperatorTemplates.term act`. -/
theorem patternCata_build_eq_term (act : OperatorTemplates.Action) (p : Pattern) :
    patternCata (OperatorTemplates.build act) p = OperatorTemplates.term act p := by
  induction p using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rw [patternCata]; rfl
  | happly c xs ih =>
      rw [patternCata, OperatorTemplates.term, OperatorTemplates.args, List.map_congr_left ih]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => rw [patternCata, ih]; rfl
  | hsubst _ _ ihb ihr => rw [patternCata, ihb, ihr]; rfl
  | hcollection _ _ _ ih =>
      rw [patternCata, OperatorTemplates.term, OperatorTemplates.args, List.map_congr_left ih]

/-- A `DerivedSigMor` realizes an `OperatorTemplates.Action` when it satisfies the corresponding
`ArityCatamorphism`. -/
abbrev RealizesAction {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt))
    (act : OperatorTemplates.Action) : Prop :=
  ArityCatamorphism F (OperatorTemplates.build act)

theorem RealizesAction.toRealizesPattern {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)} {act : OperatorTemplates.Action}
    (hAct : RealizesAction F act) :
    RealizesPattern F (OperatorTemplates.term act) := by
  refine ⟨hAct.sort_id, fun {_ _} ν hν {_} t => ?_⟩
  exact (readback_mapTerm_catamorphism hAct ν hν t).trans (patternCata_build_eq_term act _)

theorem RealizesAction.applyErased_eq {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)} {act : OperatorTemplates.Action}
    (hAct : RealizesAction F act) (p : Pattern) :
    applyErased F p =
      match checkPatternArity src p with
      | .error e => .error e
      | .ok () => .ok (OperatorTemplates.term act p) :=
  hAct.toRealizesPattern.applyErased_eq p

/-- **General Linear-`DerivedSigMor` Substitution Transport**: any `DerivedSigMor` realizing an
`OperatorTemplates.Action` commutes with simultaneous context substitution, both directly on
`applyErased F` (for arity-well-formed terms) and on `OperatorTemplates.term act`. -/
theorem RealizesAction.substitution {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)} {act : OperatorTemplates.Action}
    (hAct : RealizesAction F act) (σ : ContextSubstitution.Assignment) (p : Pattern)
    (hSubWF : ArityWellFormed src (ContextSubstitution.substitute σ p)) :
    applyErased F (ContextSubstitution.substitute σ p) =
      .ok (ContextSubstitution.substitute (OperatorTemplates.term act ∘ σ) (OperatorTemplates.term act p)) := by
  rw [hAct.toRealizesPattern.applyErased_of_wf hSubWF, OperatorTemplates.substitution act σ p]

/-- **General Linear-`DerivedSigMor` Congruence-Closure Transport**: any linear `DerivedSigMor`
realizing `act` with checked equation routes and carriers transports the full equational
congruence closure directly through `applyErased F`. -/
theorem RealizesAction.congruence {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)} {act : OperatorTemplates.Action}
    (hAct : RealizesAction F act) (hLin : OperatorTemplates.Linear act)
    {env next : Engine.RelationEnv} {l k : LanguageDef.Source} {paths : Routes}
    (hLaws : laws act paths l k) (hCarriers : Carriers act l k) {x y : Pattern}
    (hxWF : ArityWellFormed src x) (hyWF : ArityWellFormed src y)
    (eq : Equivalent env l x y) :
    ∃ x' y', applyErased F x = .ok x' ∧ applyErased F y = .ok y' ∧
      Equivalent next k x' y' :=
  ⟨OperatorTemplates.term act x, OperatorTemplates.term act y,
   hAct.toRealizesPattern.applyErased_of_wf hxWF,
   hAct.toRealizesPattern.applyErased_of_wf hyWF,
   conversion (linear_congruent hLin) hLaws hCarriers eq⟩

/-- **General Linear-`DerivedSigMor` Matcher and Firing Transport**: any linear `DerivedSigMor`
realizing `spec.images` with `HeadRule.Checked A B spec` transports source steps, compiled
firings, and conversions directly through `applyErased F` between stages `A` and `B`. -/
theorem RealizesAction.step_and_firing {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)}
    {A B : Stage} {spec : Specification}
    (hAct : RealizesAction F spec.images) (hChk : Checked A B spec)
    {x y : Pattern} (hxWF : ArityWellFormed src x) (hyWF : ArityWellFormed src y) :
    ∃ x' y', applyErased F x = .ok x' ∧ applyErased F y = .ok y' ∧
      (A.source.Equiv x y → B.source.Equiv x' y') ∧
      (A.source.Step x y → B.source.Step x' y') ∧
      (A.fires A.result x y → B.fires B.result x' y') :=
  ⟨spec.image x, spec.image y,
   hAct.toRealizesPattern.applyErased_of_wf hxWF,
   hAct.toRealizesPattern.applyErased_of_wf hyWF,
   fun h => hChk.equivalent h, fun h => hChk.source.mapStep h, fun h => hChk.issued.mapStep h⟩

/-! ## Part 2: `StageInterpretation` and the Three Compile-on-Morphisms Classes -/

/-- A `SourceInterpretation` (`DerivedSigMor`-backed) acting between two authored stages `A` and
`B`, statically tied to `A.definition.terms` and `B.definition.terms` and realizing `mapTerm`
on every arity-well-formed pattern. -/
structure StageInterpretation (A B : Stage) where
  srcArities : List (String × Nat)
  tgtArities : List (String × Nat)
  interp : SourceInterpretation A.definition.terms B.definition.terms srcArities tgtArities
  mapTerm : Pattern → Pattern
  realizes : RealizesPattern interp.erased mapTerm

namespace StageInterpretation

theorem applyErased_eq {A B : Stage} (f : StageInterpretation A B) (p : Pattern) :
    applyErased f.interp.erased p =
      match checkPatternArity f.srcArities p with
      | .error e => .error e
      | .ok () => .ok (f.mapTerm p) :=
  f.realizes.applyErased_eq p

theorem applyErased_of_wf {A B : Stage} (f : StageInterpretation A B) {p : Pattern}
    (wf : ArityWellFormed f.srcArities p) :
    applyErased f.interp.erased p = .ok (f.mapTerm p) :=
  f.realizes.applyErased_of_wf wf

/-- Construct a `StageInterpretation` from any `ArityCatamorphism` on `A.definition.terms → B.definition.terms`. -/
def ofCatamorphism {A B : Stage} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation A.definition.terms B.definition.terms srcArities tgtArities)
    (opAction : String → List Pattern → Pattern)
    (hCata : ArityCatamorphism I.erased opAction) :
    StageInterpretation A B where
  srcArities := srcArities
  tgtArities := tgtArities
  interp := I
  mapTerm := patternCata opAction
  realizes := RealizesPattern.ofCatamorphism hCata

/-- Construct a `StageInterpretation` from any `RealizesAction` on `A.definition.terms → B.definition.terms`. -/
def ofTemplateAction {A B : Stage} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation A.definition.terms B.definition.terms srcArities tgtArities)
    (act : OperatorTemplates.Action)
    (hAct : RealizesAction I.erased act) :
    StageInterpretation A B where
  srcArities := srcArities
  tgtArities := tgtArities
  interp := I
  mapTerm := OperatorTemplates.term act
  realizes := hAct.toRealizesPattern

/-- Identity `StageInterpretation` on any stage `A`, backed by `SourceInterpretation.ident`. -/
def ident (A : Stage) : StageInterpretation A A where
  srcArities := declaredArities A.definition.terms
  tgtArities := declaredArities A.definition.terms
  interp := SourceInterpretation.ident A.definition.terms
  mapTerm := id
  realizes := RealizesPattern.ident (declaredArities A.definition.terms)

/-- Compose two `StageInterpretation`s whose intermediate arity signatures match; the intermediate
grammar `B.definition.terms` matches automatically by type. -/
def comp {A B C : Stage} (f : StageInterpretation A B) (g : StageInterpretation B C)
    (hArities : f.tgtArities = g.srcArities) :
    StageInterpretation A C := by
  cases f with
  | mk a₁ a₂ I₁ m₁ real₁ =>
    cases g with
    | mk a₂' a₃ I₂ m₂ real₂ =>
      dsimp only at hArities
      subst hArities
      exact ⟨a₁, a₃, I₁.comp I₂, m₂ ∘ m₁, real₁.comp real₂⟩

theorem comp_mapTerm {A B C : Stage} (f : StageInterpretation A B) (g : StageInterpretation B C)
    (hArities : f.tgtArities = g.srcArities) :
    (f.comp g hArities).mapTerm = g.mapTerm ∘ f.mapTerm := by
  cases f; cases g; dsimp only [comp] at hArities ⊢; subst hArities; rfl

end StageInterpretation

/-! ### Class 1: Step-Preserving Morphisms (`OperationalTheory`) -/

/-- **Class 1 (Step-preserving)**: a `SourceInterpretation` between authored stages `A` and `B`
that respects equations and preserves single contextual reduction steps. -/
structure StepPreserving (A B : Stage) extends StageInterpretation A B where
  mapEquiv : ∀ {x y}, A.source.Equiv x y → B.source.Equiv (mapTerm x) (mapTerm y)
  mapStep : ∀ {x y}, A.source.Step x y → B.source.Step (mapTerm x) (mapTerm y)

namespace StepPreserving

/-- Lift any linear `DerivedSigMor`-backed `SourceInterpretation` satisfying `HeadRule.Checked`
directly into a `StepPreserving` morphism. -/
def ofLinearChecked {A B : Stage} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation A.definition.terms B.definition.terms srcArities tgtArities)
    (spec : Specification) (hAct : RealizesAction I.erased spec.images)
    (hChk : Checked A B spec) :
    StepPreserving A B where
  toStageInterpretation := StageInterpretation.ofTemplateAction I spec.images hAct
  mapEquiv h := hChk.equivalent h
  mapStep h := hChk.source.mapStep h

/-- The source operational translation in `OperationalTheory`. -/
def sourceHom {A B : Stage} (f : StepPreserving A B) :
    (⟨A.source⟩ : OperationalTheory) ⟶ ⟨B.source⟩ where
  mapTerm := f.mapTerm
  mapEquiv := f.mapEquiv
  mapStep := f.mapStep

/-- The compiled operational translation between emitted executions in `OperationalTheory`. -/
def compiledHom {A B : Stage} (f : StepPreserving A B) :
    (⟨A.execution⟩ : OperationalTheory) ⟶ ⟨B.execution⟩ where
  mapTerm := f.mapTerm
  mapEquiv h := (B.converts _ _).mpr (f.mapEquiv ((A.converts _ _).mp h))
  mapStep h := (B.fires_iff _ _).mpr (f.mapStep ((A.fires_iff _ _).mp h))

/-- **Compile-on-Morphisms Square (Step-Preserving Class)**: compiling commutes strictly with `f`
in `OperationalTheory`. -/
theorem compile_square {A B : Stage} (f : StepPreserving A B) :
    A.comparison.hom ≫ f.compiledHom = f.sourceHom ≫ B.comparison.hom :=
  OperationalTranslation.ext rfl

/-- Compiled firings, conversions, and traces commute with every `StepPreserving` interpretation. -/
theorem fires_and_converts {A B : Stage} (f : StepPreserving A B) :
    (∀ {x y}, A.fires A.result x y → B.fires B.result (f.mapTerm x) (f.mapTerm y)) ∧
    (∀ {x y}, ConditionalExecution.conversion A.result.program x y →
      ConditionalExecution.conversion B.result.program (f.mapTerm x) (f.mapTerm y)) ∧
    (∀ {x y}, Nonempty (A.History A.result x y) →
      Nonempty (B.History B.result (f.mapTerm x) (f.mapTerm y))) := by
  refine ⟨fun h => f.compiledHom.mapStep h, fun h => f.compiledHom.mapEquiv h, fun h => ?_⟩
  have hMulti := (A.trace_iff _ _).mpr h
  refine (B.trace_iff _ _).mp ?_
  exact GSLT.MultiStep.rec (S := A.source)
    (motive := fun u v _ => B.source.MultiStep (f.mapTerm u) (f.mapTerm v))
    (fun u => GSLT.MultiStep.refl (S := B.source) (f.mapTerm u))
    (fun step _ ih => GSLT.MultiStep.step (S := B.source) (f.mapStep step) ih) hMulti

/-- View a `StepPreserving` morphism as an arrow in `AuthoredStages.Language`. -/
def toStageHom {A B : AuthoredStages.Language} (f : StepPreserving A B) : A ⟶ B :=
  ⟨f.sourceHom⟩

/-- The `AuthoredStages.comparison` naturality square instantiated at `f.toStageHom`. -/
theorem ind_stage_square {A B : AuthoredStages.Language} (f : StepPreserving A B) :
    AuthoredStages.source.map f.toStageHom ≫ AuthoredStages.comparison.hom.app B =
      AuthoredStages.comparison.hom.app A ≫ AuthoredStages.program.map f.toStageHom :=
  AuthoredStages.comparison.hom.naturality f.toStageHom

/-- When both stages implement their resolved entries, histories of the
ordinary compiler transport along a step-preserving interpretation. -/
theorem authored_issued_trace {A B : Stage} (f : StepPreserving A B)
    (a b : ModuleGrammar.Resolution)
    (originA : a.source = A.entry.source) (originB : b.source = B.entry.source)
    (hA : A.definition = a.language)
    (hB : B.definition = b.language)
    {events : List ContextualReduction.Observation} {x : Pattern}
    {z : Mettapedia.Algorithms.Compression.FramedTree.Tree}
    (run : ContextualReduction.Trace
      (ContextualReduction.segment A.reading A.select A.places
        (AuthoredCompilation.emit A.provider (A.parse, a)).program)
      events (EvaluationScopedValues.scope x) z) :
    ∃ (tB : AuthoredCompilation.Translation) (v : Pattern) (events' : List ContextualReduction.Observation),
      AuthoredCompilation.Issued B.provider B.grammar B.files B.pick tB ∧
      tB.entry = b ∧
      EvaluationScopedValues.scope v = z ∧
      ContextualReduction.Trace
        (ContextualReduction.segment B.reading B.select B.places tB.program)
        events' (EvaluationScopedValues.scope (f.mapTerm x))
        (EvaluationScopedValues.scope (f.mapTerm v)) := by
  have hIssA := (A.unchanged a originA hA).1
  have hIssB := (B.unchanged b originB hB).1
  have hHistA := (AuthoredCompilation.history A.provider A.grammar A.files A.pick
    a A.reading A.select A.places events x z).mp
    ⟨AuthoredCompilation.emit A.provider (A.parse, a), hIssA, rfl, run⟩
  obtain ⟨_, v, hSrcTrace, hz⟩ := hHistA
  have hMultiA : A.source.MultiStep x v := by
    clear run hIssA hIssB hz
    induction hSrcTrace with
    | nil => exact GSLT.MultiStep.refl (S := A.source) _
    | cons step _ ih => exact GSLT.MultiStep.step (S := A.source) ⟨_, hA.symm ▸ step⟩ ih
  have hMultiB : B.source.MultiStep (f.mapTerm x) (f.mapTerm v) :=
    GSLT.MultiStep.rec (S := A.source)
      (motive := fun u w _ => B.source.MultiStep (f.mapTerm u) (f.mapTerm w))
      (fun u => GSLT.MultiStep.refl (S := B.source) (f.mapTerm u))
      (fun step _ ih => GSLT.MultiStep.step (S := B.source) (f.mapStep step) ih) hMultiA
  obtain ⟨⟨events', hRunB⟩⟩ := (B.trace_iff _ _).mp hMultiB
  obtain ⟨w, hTraceSrcB, hw⟩ := (ContextualReduction.trace_iff B.provider B.definition B.reading B.select
    B.places events' (f.mapTerm x) (EvaluationScopedValues.scope (f.mapTerm v))).mp hRunB.down
  rw [hB] at hTraceSrcB
  obtain ⟨tB, hIss', hEq', hTr'⟩ := (AuthoredCompilation.history B.provider B.grammar B.files B.pick
    b B.reading B.select B.places events' (f.mapTerm x)
    (EvaluationScopedValues.scope (f.mapTerm v))).mpr
    ⟨(AuthoredCompilation.issued_entry B.provider B.grammar B.files B.pick b).mp
      ⟨AuthoredCompilation.emit B.provider (B.parse, b), hIssB, rfl⟩,
      w, hTraceSrcB, hw⟩
  exact ⟨tB, v, events', hIss', hEq', hz, hTr'⟩

/-- Compose two `StepPreserving` morphisms; the compiled arrows paste strictly. -/
def comp {A B C : Stage} (f : StepPreserving A B) (g : StepPreserving B C)
    (hArities : f.tgtArities = g.srcArities) :
    StepPreserving A C where
  toStageInterpretation := f.toStageInterpretation.comp g.toStageInterpretation hArities
  mapEquiv h := by
    rw [StageInterpretation.comp_mapTerm]; exact g.mapEquiv (f.mapEquiv h)
  mapStep h := by
    rw [StageInterpretation.comp_mapTerm]; exact g.mapStep (f.mapStep h)

theorem comp_compiledHom {A B C : Stage} (f : StepPreserving A B) (g : StepPreserving B C)
    (hArities : f.tgtArities = g.srcArities) :
    (f.comp g hArities).compiledHom = f.compiledHom ≫ g.compiledHom :=
  OperationalTranslation.ext (StageInterpretation.comp_mapTerm f.toStageInterpretation g.toStageInterpretation hArities)

end StepPreserving

/-! ### Class 2: Path-Preserving Morphisms (`PathTheory`) -/

/-- **Class 2 (Path-preserving)**: a `SourceInterpretation` between authored stages `A` and `B`
that respects equations and sends every single source step to a finite target path modulo
conversion (`B.source.closure.Step`). Covers derived operations and copying templates. -/
structure PathPreserving (A B : Stage) extends StageInterpretation A B where
  mapEquiv : ∀ {x y}, A.source.Equiv x y → B.source.Equiv (mapTerm x) (mapTerm y)
  mapStep : ∀ {x y}, A.source.Step x y → B.source.closure.Step (mapTerm x) (mapTerm y)

/-- Every `StepPreserving` morphism is `PathPreserving`. -/
def StepPreserving.toPathPreserving {A B : Stage} (f : StepPreserving A B) :
    PathPreserving A B where
  toStageInterpretation := f.toStageInterpretation
  mapEquiv := f.mapEquiv
  mapStep h := GSLT.closure_step_of_step (f.mapStep h)

namespace PathPreserving

/-- Lift any copying/derived `DerivedSigMor`-backed `SourceInterpretation` satisfying
`HeadRule.Copies` directly into a `PathPreserving` morphism. -/
def ofCopies {A B : Stage} {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation A.definition.terms B.definition.terms srcArities tgtArities)
    (spec : Specification) (hAct : RealizesAction I.erased spec.images)
    (hCop : Copies A B spec) :
    PathPreserving A B where
  toStageInterpretation := StageInterpretation.ofTemplateAction I spec.images hAct
  mapEquiv h := hCop.equiv h
  mapStep h := hCop.source.mapStep h

/-- The source path translation in `PathTheory`. -/
def sourceHom {A B : Stage} (f : PathPreserving A B) :
    (⟨A.source⟩ : PathTheory) ⟶ ⟨B.source⟩ where
  mapTerm := f.mapTerm
  mapEquiv := f.mapEquiv
  mapStep := f.mapStep

/-- The compiled path translation between emitted executions in `PathTheory`. -/
def compiledHom {A B : Stage} (f : PathPreserving A B) :
    (⟨A.execution⟩ : PathTheory) ⟶ ⟨B.execution⟩ where
  mapTerm := f.mapTerm
  mapEquiv h := (B.converts _ _).mpr (f.mapEquiv ((A.converts _ _).mp h))
  mapStep h := (B.paths.hom.mapPath (f.mapStep ((A.fires_iff _ _).mp h)))

/-- **Compile-on-Morphisms Square (Path-Preserving Class)**: compiling commutes strictly with `f`
in `PathTheory`. -/
theorem compile_square {A B : Stage} (f : PathPreserving A B) :
    A.paths.hom ≫ f.compiledHom = f.sourceHom ≫ B.paths.hom :=
  PathTranslation.ext rfl

/-- The closure compile-on-morphisms square in `OperationalTheory`. -/
theorem closure_compile_square {A B : Stage} (f : PathPreserving A B) :
    PathTheory.closure.map A.paths.hom ≫ PathTheory.closure.map f.compiledHom =
      PathTheory.closure.map f.sourceHom ≫ PathTheory.closure.map B.paths.hom := by
  rw [← Functor.map_comp, ← Functor.map_comp, f.compile_square]

/-- Compiled reachability (`closure.Step`) transports along every `PathPreserving` interpretation. -/
theorem reach_compiled {A B : Stage} (f : PathPreserving A B) {x y : Pattern}
    (h : A.execution.closure.Step x y) :
    B.execution.closure.Step (f.mapTerm x) (f.mapTerm y) :=
  f.compiledHom.mapPath h

/-- View a `PathPreserving` morphism as an arrow in `AuthoredStages.Paths.Language`. -/
def toPathsHom {A B : AuthoredStages.Paths.Language} (f : PathPreserving A B) : A ⟶ B :=
  ⟨f.sourceHom⟩

/-- Compose two `PathPreserving` morphisms; the compiled path arrows paste strictly. -/
def comp {A B C : Stage} (f : PathPreserving A B) (g : PathPreserving B C)
    (hArities : f.tgtArities = g.srcArities) :
    PathPreserving A C where
  toStageInterpretation := f.toStageInterpretation.comp g.toStageInterpretation hArities
  mapEquiv h := by
    rw [StageInterpretation.comp_mapTerm]; exact g.mapEquiv (f.mapEquiv h)
  mapStep h := by
    rw [StageInterpretation.comp_mapTerm]; exact g.sourceHom.mapPath (f.mapStep h)

theorem comp_compiledHom {A B C : Stage} (f : PathPreserving A B) (g : PathPreserving B C)
    (hArities : f.tgtArities = g.srcArities) :
    (f.comp g hArities).compiledHom = f.compiledHom ≫ g.compiledHom :=
  PathTranslation.ext (StageInterpretation.comp_mapTerm f.toStageInterpretation g.toStageInterpretation hArities)

end PathPreserving

/-! ### Class 3: Covered Morphisms (`CoveredTheory`) -/

/-- **Class 3 (Covered)**: a `SourceInterpretation` between authored stages `A` and `B` that
respects equations and forms an exact local `StepCover` (preserving steps and lifting outgoing
target steps at image states). -/
structure Covered (A B : Stage) extends StageInterpretation A B where
  mapEquiv : ∀ {x y}, A.source.Equiv x y → B.source.Equiv (mapTerm x) (mapTerm y)
  cover : StepCover A.source B.source mapTerm

namespace Covered

/-- Forget local step lifting to obtain a `StepPreserving` morphism. -/
def toStepPreserving {A B : Stage} (f : Covered A B) : StepPreserving A B where
  toStageInterpretation := f.toStageInterpretation
  mapEquiv := f.mapEquiv
  mapStep := f.cover.mapStep

/-- Forget local step lifting to obtain a `PathPreserving` morphism. -/
def toPathPreserving {A B : Stage} (f : Covered A B) : PathPreserving A B :=
  f.toStepPreserving.toPathPreserving

/-- The source covered translation in `CoveredTheory`. -/
def sourceHom {A B : Stage} (f : Covered A B) :
    (⟨A.source⟩ : CoveredTheory) ⟶ ⟨B.source⟩ where
  mapTerm := f.mapTerm
  mapEquiv := f.mapEquiv
  cover := f.cover

/-- The compiled covered translation between emitted executions in `CoveredTheory`. -/
def compiledHom {A B : Stage} (f : Covered A B) :
    (⟨A.execution⟩ : CoveredTheory) ⟶ ⟨B.execution⟩ where
  mapTerm := f.mapTerm
  mapEquiv h := (B.converts _ _).mpr (f.mapEquiv ((A.converts _ _).mp h))
  cover :=
    { mapStep := fun h => (B.fires_iff _ _).mpr (f.cover.mapStep ((A.fires_iff _ _).mp h))
      liftStep := fun h => by
        obtain ⟨z, hz, eq⟩ := f.cover.liftStep ((B.fires_iff _ _).mp h)
        exact ⟨z, (A.fires_iff _ _).mpr hz, eq⟩ }

/-- **Compile-on-Morphisms Square (Covered Class)**: compiling commutes strictly with `f`
in `CoveredTheory`. -/
theorem compile_square {A B : Stage} (f : Covered A B) :
    A.cover.hom ≫ f.compiledHom = f.sourceHom ≫ B.cover.hom :=
  CoveredTranslation.ext rfl

/-- All four OSLF/modal observations (`semanticDiamond`, `semanticReach`, `allNext`, `mustReach`)
commute bidirectionally between the compiled executions `A.execution` and `B.execution`. -/
theorem modal_observations_iff {A B : Stage} (f : Covered A B)
    (P : EquationPredicate B.execution) (x : Pattern) :
    let Q := f.compiledHom.toOperational.equationMap.pullback P
    (semanticDiamond A.execution Q x ↔ semanticDiamond B.execution P (f.mapTerm x)) ∧
    (semanticReach A.execution Q x ↔ semanticReach B.execution P (f.mapTerm x)) ∧
    (allNext Q x ↔ allNext P (f.mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P (f.mapTerm x)) :=
  ⟨f.compiledHom.semanticDiamond_iff P x,
   f.compiledHom.semanticReach_iff P x,
   f.compiledHom.allNext_iff P x,
   f.compiledHom.mustReach_iff P x⟩

/-- Arbitrary finite Hennessy–Milner formulas and observed bisimilarity commute bidirectionally
between the compiled executions `A.execution` and `B.execution`. -/
theorem hennessyMilner_and_bisim_iff {Atom : Type} {A B : Stage} (f : Covered A B)
    (V : Atom → EquationPredicate B.execution)
    (φ : Mettapedia.GSLT.HennessyMilner.Formula Atom Unit) (x y : Pattern) :
    ((logic V).sat φ (f.mapTerm x) ↔ (logic (f.compiledHom.valuation V)).sat φ x) ∧
    ((observed V).Bisimilar (f.mapTerm x) (f.mapTerm y) ↔
      (observed (f.compiledHom.valuation V)).Bisimilar x y) :=
  ⟨f.compiledHom.formula_iff V φ x, f.compiledHom.observed_iff V x y⟩

/-- Every infinite compiled execution in `B.execution` starting at `f.mapTerm x` lifts to an
infinite compiled execution in `A.execution` starting at `x`. -/
theorem lift_compiled_stream {A B : Stage} (f : Covered A B) (x : Pattern)
    (path : Nat → Pattern) (start : f.mapTerm x = path 0)
    (next : ∀ n, B.execution.Step (path n) (path (n + 1))) :
    ∃ run : Nat → Pattern, run 0 = x ∧
      (∀ n, A.execution.Step (run n) (run (n + 1))) ∧
      ∀ n, f.mapTerm (run n) = path n :=
  f.compiledHom.lift_stream x path start next

/-- View a `Covered` morphism as an arrow in `AuthoredStages.Covered.Language`. -/
def toCoveredHom {A B : AuthoredStages.Covered.Language} (f : Covered A B) : A ⟶ B :=
  ⟨f.sourceHom⟩

/-- Compose two `Covered` morphisms; the compiled covered arrows paste strictly. -/
def comp {A B C : Stage} (f : Covered A B) (g : Covered B C)
    (hArities : f.tgtArities = g.srcArities) :
    Covered A C where
  toStageInterpretation := f.toStageInterpretation.comp g.toStageInterpretation hArities
  mapEquiv h := by
    rw [StageInterpretation.comp_mapTerm]; exact g.mapEquiv (f.mapEquiv h)
  cover := by
    rw [StageInterpretation.comp_mapTerm]; exact f.cover.comp g.cover

theorem comp_compiledHom {A B C : Stage} (f : Covered A B) (g : Covered B C)
    (hArities : f.tgtArities = g.srcArities) :
    (f.comp g hArities).compiledHom = f.compiledHom ≫ g.compiledHom :=
  CoveredTranslation.ext (StageInterpretation.comp_mapTerm f.toStageInterpretation g.toStageInterpretation hArities)

end Covered

/-! ## Part 3: Wiring `SourceTheoryInterpretation` into `IndDiagram` Consumers -/

section IndWiring

/-- **Ind-diagram Step-Preserving Transport**: an ind-morphism between `IndDiagram AuthoredStages.Language`s
represented at `(i, j)` by a `StepPreserving` morphism `f` carries every finite observation (`Test`)
across compiled stages. -/
theorem ind_step_carry {X Y : IndDiagram AuthoredStages.Language}
    {m : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    (f : StepPreserving (X.F.obj i) (Y.F.obj j))
    (rep : Represents m i j f.toStageHom)
    (q : Test) (x y : Pattern)
    (yes : q.holds (IndexedOperational.OperationalColimits.theory (AuthoredStages.system X))
      (AuthoredStages.atStage X i x) (AuthoredStages.atStage X i y)) :
    q.holds (IndexedOperational.OperationalColimits.theory (AuthoredStages.system Y))
      (AuthoredStages.atStage Y j (f.mapTerm x)) (AuthoredStages.atStage Y j (f.mapTerm y)) := by
  have carried := q.carry (IndexedOperational.OperationalColimits.transport AuthoredStages.program m) yes
  unfold AuthoredStages.atStage AuthoredStages.system at carried ⊢
  erw [IndexedOperational.OperationalColimits.transport_inject AuthoredStages.program rep,
       IndexedOperational.OperationalColimits.transport_inject AuthoredStages.program rep] at carried
  exact carried

/-- **Ind-diagram Path-Preserving Transport**: an ind-morphism between `IndDiagram AuthoredStages.Paths.Language`s
represented by `PathPreserving` morphisms carries compiled reachability across stages. -/
theorem ind_path_carry {X Y : IndDiagram AuthoredStages.Paths.Language}
    {m : X.value ⟶ Y.value} {i j : X.I} {u v : Y.I}
    (f : PathPreserving (X.F.obj i) (Y.F.obj u))
    (g : PathPreserving (X.F.obj j) (Y.F.obj v))
    (repL : Represents m i u f.toPathsHom)
    (repR : Represents m j v g.toPathsHom)
    (x y : Pattern)
    (reachable : IndexedOperational.OperationalColimits.Reduction (AuthoredStages.Paths.system X)
      (AuthoredStages.Paths.atStage X i x) (AuthoredStages.Paths.atStage X j y)) :
    IndexedOperational.OperationalColimits.Reduction (AuthoredStages.Paths.system Y)
      (AuthoredStages.Paths.atStage Y u (f.mapTerm x))
      (AuthoredStages.Paths.atStage Y v (g.mapTerm y)) :=
  AuthoredStages.Paths.carry repL repR x y reachable

/-- **Ind-diagram Covered Modal Transport**: an ind-morphism between `IndDiagram AuthoredStages.Covered.Language`s
preserves all four modal observations and lifts infinite executions on the realized compiled colimit. -/
theorem ind_covered_modal {X Y : IndDiagram AuthoredStages.Covered.Language}
    (m : X.value ⟶ Y.value)
    (P : EquationPredicate (IndexedOperational.OperationalColimits.theory (AuthoredStages.Covered.system Y)))
    (x : IndexedOperational.OperationalColimits.Term (AuthoredStages.Covered.system X)) :
    let S := IndexedOperational.OperationalColimits.theory (AuthoredStages.Covered.system X)
    let T := IndexedOperational.OperationalColimits.theory (AuthoredStages.Covered.system Y)
    let act := AuthoredStages.Covered.action m
    let Q := act.toOperational.equationMap.pullback P
    (semanticDiamond S Q x ↔ semanticDiamond T P (act.mapTerm x)) ∧
    (semanticReach S Q x ↔ semanticReach T P (act.mapTerm x)) ∧
    (allNext Q x ↔ allNext P (act.mapTerm x)) ∧
    (mustReach Q x ↔ mustReach P (act.mapTerm x)) :=
  AuthoredStages.Covered.tests m P x

/-- **Unified `SourceTheoryInterpretation` + `AuthoredStages` Bridge**: the single
`SourceInterpretation` carried by `f : StepPreserving A B` directly constructs a
`ContextualPresentation` arrow `aC := SourceTheoryInterpretation.toTypedArrow f.interp ...`
whose underlying syntax morphism is proved equal to `f.interp.typed` via
`SourceTheoryInterpretation.toTypedArrow_objectMap` (zero external `hSameSyntax` assumption),
transports closed derivations (`Holds`) and `IndDiagram ContextualPresentation` answers
(`indCarried`), AND satisfies the authored-stage compile-on-morphisms square. -/
theorem unified_contextual_and_authored
    {A B : Stage} (f : StepPreserving A B)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature A.definition.terms))}
    {arity' : Head' → List (MetaArity (typedSignature B.definition.terms))}
    {P : Mettapedia.GSLT.Compilation.Correctness.Presentation arity}
    {Q : Mettapedia.GSLT.Compilation.Correctness.Presentation arity'}
    {FmA : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.Frame
      (typedSignature A.definition.terms)}
    {FmB : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.Frame
      (typedSignature B.definition.terms)}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (typedSignature B.definition.terms)
        (Mettapedia.OSLF.Binding.mapArities f.interp.typed.sortMap (arity h))) (arity' (head h)) [])
    (proof : ∀ i, IndCompilation.OpenProof Q
      ((SourceTheoryInterpretation.toTypedJudgmentMap f.interp head arguments).inference (P.rule i)))
    (assign : Mettapedia.OSLF.Binding.ContextualFamily.Assignment
      ((SourceTheoryInterpretation.toTypedJudgmentMap f.interp head arguments).frame FmA).arity FmB.arity)
    {X Y : IndDiagram ContextualPresentation} {mC : X.value ⟶ Y.value}
    {iC : X.I} {jC : Y.I}
    (hX : X.F.obj iC = SourceTheoryInterpretation.typedPresentation A.definition.terms P FmA)
    (hY : Y.F.obj jC = SourceTheoryInterpretation.typedPresentation B.definition.terms Q FmB)
    (repC : Represents mC iC jC
      (eqToHom hX ≫ SourceTheoryInterpretation.toTypedArrow f.interp head arguments proof assign ≫ eqToHom hY.symm)) :
    let aC := SourceTheoryInterpretation.toTypedArrow f.interp head arguments proof assign
    aC.objectMap = f.interp.typed ∧
    (∀ {j : (SourceTheoryInterpretation.typedPresentation A.definition.terms P FmA).Fact},
      P.Holds j → Q.Holds (aC.judgment j)) ∧
    (∀ {x : (X.F.obj iC).Fact},
      ContextualPresentation.Answer X iC x →
        ContextualPresentation.Answer Y jC
          ((eqToHom hX ≫ aC ≫ eqToHom hY.symm).judgment x)) ∧
    (A.comparison.hom ≫ f.compiledHom = f.sourceHom ≫ B.comparison.hom) :=
  ⟨SourceTheoryInterpretation.toTypedArrow_objectMap f.interp head arguments proof assign,
   fun h => SourceTheoryInterpretation.arrow_preserves_holds
     (SourceTheoryInterpretation.toTypedArrow f.interp head arguments proof assign) h,
   fun h => SourceTheoryInterpretation.indCarried repC h,
   f.compile_square⟩

end IndWiring

/-! ## Part 4: Positive and Strict Negative Separation Controls -/

namespace Controls

/-- **Positive control**: the identity `SourceInterpretation` on any stage `A` (backed by
`DerivedSigMor.ident`) is `Covered`, hence `StepPreserving` and `PathPreserving`, and all three
compile-on-morphisms squares hold. -/
def identCovered (A : Stage) : Covered A A where
  toStageInterpretation := StageInterpretation.ident A
  mapEquiv h := h
  cover := StepCover.id A.source

theorem identCovered_all_three_squares (A : Stage) :
    (A.cover.hom ≫ (identCovered A).compiledHom = (identCovered A).sourceHom ≫ A.cover.hom) ∧
    (A.comparison.hom ≫ (identCovered A).toStepPreserving.compiledHom =
      (identCovered A).toStepPreserving.sourceHom ≫ A.comparison.hom) ∧
    (A.paths.hom ≫ (identCovered A).toPathPreserving.compiledHom =
      (identCovered A).toPathPreserving.sourceHom ≫ A.paths.hom) :=
  ⟨(identCovered A).compile_square,
   (identCovered A).toStepPreserving.compile_square,
   (identCovered A).toPathPreserving.compile_square⟩

/-! ### Negative Control 1: Path-Preserving (`DerivedSigMor` doubling) is NOT Step-Preserving -/

inductive TwoStepState where
  | a | m | b
  deriving DecidableEq

inductive SrcOneStep : TwoStepState → TwoStepState → Prop where
  | jump : SrcOneStep .a .b

inductive TgtTwoStep : TwoStepState → TwoStepState → Prop where
  | first : TgtTwoStep .a .m
  | second : TgtTwoStep .m .b

def pathSrc : GSLT.{0} := equalityGSLT TwoStepState SrcOneStep
def pathTgt : GSLT.{0} := equalityGSLT TwoStepState TgtTwoStep

/-- Valid `PathTranslation`: the single source step `a ~> b` maps to the 2-step target path
`a ~> m ~> b`. -/
def doublingPathMap : PathTranslation pathSrc pathTgt where
  mapTerm := id
  mapEquiv h := h
  mapStep h := by
    cases h
    exact ⟨.b, .step .first (.step .second (.refl _)), rfl⟩

/-- **Strict separation**: no step-preserving `OperationalTranslation` has the same term action
as `doublingPathMap`, because `a` does not step directly to `b` in `pathTgt`. -/
theorem pathPreserving_not_stepPreserving :
    ¬ ∃ f : OperationalTranslation pathSrc pathTgt, f.mapTerm = doublingPathMap.mapTerm := by
  rintro ⟨f, hMap⟩
  have hStep : pathTgt.Step (f.mapTerm .a) (f.mapTerm .b) := f.mapStep .jump
  rw [hMap] at hStep
  cases hStep

/-! ### Negative Control 2: Step-Preserving (rule extension) is NOT Covered -/

inductive GrowthState where
  | a | b | w | z
  deriving DecidableEq

inductive BaseStep : GrowthState → GrowthState → Prop where
  | stepA : BaseStep .a .z
  | stepB : BaseStep .b .z
  | stepW : BaseStep .w .z

inductive ExtendedStep : GrowthState → GrowthState → Prop where
  | stepA : ExtendedStep .a .z
  | stepB : ExtendedStep .b .z
  | stepW : ExtendedStep .w .z
  | extraA : ExtendedStep .a .w

def growthSrc : GSLT.{0} := equalityGSLT GrowthState BaseStep
def growthTgt : GSLT.{0} := equalityGSLT GrowthState ExtendedStep

/-- Valid step-preserving `OperationalTranslation`: adding `a ~> w` preserves all source steps. -/
def growthStepMap : OperationalTranslation growthSrc growthTgt where
  mapTerm := id
  mapEquiv h := h
  mapStep h := by
    cases h with
    | stepA => exact .stepA
    | stepB => exact .stepB
    | stepW => exact .stepW

/-- **Strict separation**: `growthStepMap` is NOT covered (`¬ StepCover`) and breaks `allNext`,
because the new target move `a ~> w` has no source lift. -/
theorem stepPreserving_not_covered :
    ¬ StepCover growthSrc growthTgt growthStepMap.mapTerm ∧
    ∃ P : EquationPredicate growthTgt,
      allNext (growthStepMap.equationMap.pullback P) .a ∧
      ¬ growthStepMap.equationMap.pullback (allNext P) .a := by
  constructor
  · intro cov
    obtain ⟨s, hs, hEq⟩ := cov.liftStep (sourceTerm := GrowthState.a) (targetTerm := GrowthState.w) .extraA
    cases hs
    cases hEq
  · let P : EquationPredicate growthTgt := ⟨fun s => s = .z, fun {x y} h => by cases h; exact Iff.rfl⟩
    refine ⟨P, fun y hy => by cases hy; rfl, fun h => ?_⟩
    have hw : GrowthState.w = .z := h .w .extraA
    cases hw

/-! ### Negative Control 3: Mismatched Stage Grammars Cannot Construct a `StageInterpretation` -/

-- Type-level refusal (mismatched source grammar): a `SourceInterpretation` whose source
-- grammar `extra :: A.definition.terms` does not match `A.definition.terms` is rejected when
-- constructing `StageInterpretation A B`.
/--
error: Application type mismatch: The argument
  I
has type
  SourceInterpretation (extra :: A.definition.terms) B.definition.terms (declaredArities (extra :: A.definition.terms))
    (declaredArities B.definition.terms)
but is expected to have type
  SourceInterpretation A.definition.terms B.definition.terms (declaredArities (extra :: A.definition.terms))
    (declaredArities B.definition.terms)
in the application
  StageInterpretation.mk (declaredArities (extra :: A.definition.terms)) (declaredArities B.definition.terms) I
-/
#guard_msgs in
example (A B : Stage) (extra : GrammarRule)
    (I : SourceInterpretation (extra :: A.definition.terms) B.definition.terms
      (declaredArities (extra :: A.definition.terms)) (declaredArities B.definition.terms))
    (m : Pattern → Pattern) (hReal : RealizesPattern I.erased m) :
    StageInterpretation A B :=
  ⟨declaredArities (extra :: A.definition.terms), declaredArities B.definition.terms, I, m, hReal⟩

-- Type-level refusal (mismatched target grammar): a `SourceInterpretation` whose target
-- grammar `extra :: B.definition.terms` does not match `B.definition.terms` is likewise rejected.
/--
error: Application type mismatch: The argument
  I
has type
  SourceInterpretation A.definition.terms (extra :: B.definition.terms) (declaredArities A.definition.terms)
    (declaredArities (extra :: B.definition.terms))
but is expected to have type
  SourceInterpretation A.definition.terms B.definition.terms (declaredArities A.definition.terms)
    (declaredArities (extra :: B.definition.terms))
in the application
  StageInterpretation.mk (declaredArities A.definition.terms) (declaredArities (extra :: B.definition.terms)) I
-/
#guard_msgs in
example (A B : Stage) (extra : GrammarRule)
    (I : SourceInterpretation A.definition.terms (extra :: B.definition.terms)
      (declaredArities A.definition.terms) (declaredArities (extra :: B.definition.terms)))
    (m : Pattern → Pattern) (hReal : RealizesPattern I.erased m) :
    StageInterpretation A B :=
  ⟨declaredArities A.definition.terms, declaredArities (extra :: B.definition.terms), I, m, hReal⟩

/-- **Kernel impossibility**: no equality can ever coerce a grammar with an extra rule
`extra :: A.definition.terms` to `A.definition.terms` (nor `extra :: B.definition.terms` to
`B.definition.terms`), so a mismatched `SourceInterpretation` can never be cast into
`StageInterpretation A B`. -/
theorem mismatched_stage_rules_impossible (A B : Stage) (extra : GrammarRule) :
    (extra :: A.definition.terms ≠ A.definition.terms) ∧
    (extra :: B.definition.terms ≠ B.definition.terms) :=
  ⟨fun h => by have := congrArg List.length h; simp at this,
   fun h => by have := congrArg List.length h; simp at this⟩

end Controls

end Mettapedia.GSLT.Compilation.Correctness.CompilationMorphisms
