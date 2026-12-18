module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
public import Mettapedia.GSLT.Compilation.Correctness.ContextualDiagram

/-!
# Unified Layer-B Interpretation Bridge: Every Source Construct into `ContextualPresentation`

Lifts `SignatureInterpretation.SourceInterpretation` (the single `DerivedSigMor`-backed
source map object) directly into `TheoryMaps.JudgmentMap`, `ContextualPresentation.Interpretation`,
and `IndDiagram ContextualPresentation` arrows (`ContextualPresentation.stages`).

Every source map construct elaborates into ONE categorical morphism `G ⟶ H` in
`ContextualPresentation`:

1. **Replacement** (`replacementArrow`, via `SourceInterpretation.ofReplacement`)
2. **Rename / Export** (`renameArrow`, via `SourceInterpretation.ofRename`)
3. **Import / Inclusion** (`importArrow`, via `SourceInterpretation.ofImport`)
4. **Derived operation** (`derivedOpArrow`, via `SourceInterpretation.ofDerived`)
5. **Quotient** (`equationalQuotientArrow` and `collapseQuotientArrow`, via `SourceInterpretation.ofQuotient`)
6. **Ind-diagram arrow** (`indCarried`, via `ContextualPresentation.stages` and `ContextualPresentation.carried`)

Identity and composition agree strictly with `Category ContextualPresentation` (`𝟙`, `≫`),
and every source derivation / Ind answer is carried soundly along the interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SourceTheoryInterpretation

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Signature Ctx MetaArity Term Args DerivedSigMor mapArities)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.Compilation.Correctness.TheoryMaps (JudgmentMap)
open Mettapedia.GSLT.Compilation.Correctness.IndCompilation (OpenProof at_site forgetHypotheses)
open Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation (Interpretation stages carried)
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

/-! ## Lifting `SourceInterpretation` to `JudgmentMap` -/

/-- Lift a `SourceInterpretation`'s typed `DerivedSigMor` to a head-to-head `JudgmentMap`. -/
def toTypedHeadMap {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature srcRules))}
    {arity' : Head' → List (MetaArity (typedSignature tgtRules))}
    (head : Head → Head')
    (carries : ∀ h, mapArities I.typed.sortMap (arity h) = arity' (head h)) :
    JudgmentMap arity arity' :=
  JudgmentMap.headToHead I.typed head carries

/-- Lift a `SourceInterpretation`'s arity-enforced erased `DerivedSigMor` to a head-to-head
`JudgmentMap`. -/
def toErasedHeadMap {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (aritySignature srcArities))}
    {arity' : Head' → List (MetaArity (aritySignature tgtArities))}
    (head : Head → Head')
    (carries : ∀ h, mapArities I.erased.sortMap (arity h) = arity' (head h)) :
    JudgmentMap arity arity' :=
  JudgmentMap.headToHead I.erased head carries

/-- Lift a `SourceInterpretation`'s typed `DerivedSigMor` with arbitrary judgment-argument
templates to a `JudgmentMap`. -/
def toTypedJudgmentMap {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature srcRules))}
    {arity' : Head' → List (MetaArity (typedSignature tgtRules))}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (typedSignature tgtRules)
        (mapArities I.typed.sortMap (arity h))) (arity' (head h)) []) :
    JudgmentMap arity arity' :=
  ⟨I.typed, head, arguments⟩

/-- Lift a `SourceInterpretation`'s erased `DerivedSigMor` with arbitrary judgment-argument
templates to a `JudgmentMap`. -/
def toErasedJudgmentMap {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (aritySignature srcArities))}
    {arity' : Head' → List (MetaArity (aritySignature tgtArities))}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (aritySignature tgtArities)
        (mapArities I.erased.sortMap (arity h))) (arity' (head h)) []) :
    JudgmentMap arity arity' :=
  ⟨I.erased, head, arguments⟩

/-! ## Packaging a `SourceInterpretation` as a `ContextualPresentation` arrow -/

/-- A `ContextualPresentation` built directly over the typed binding signature of a
declared grammar. -/
abbrev typedPresentation (rules : List GrammarRule) {Head : Type}
    {arity : Head → List (MetaArity (typedSignature rules))}
    (pres : Presentation arity) (frame : Frame (typedSignature rules)) :
    ContextualPresentation :=
  ContextualPresentation.ofTheory pres frame

/-- A `ContextualPresentation` built directly over the arity-enforced binding signature
of declared constructor arities. -/
abbrev erasedPresentation (arities : List (String × Nat)) {Head : Type}
    {arity : Head → List (MetaArity (aritySignature arities))}
    (pres : Presentation arity) (frame : Frame (aritySignature arities)) :
    ContextualPresentation :=
  ContextualPresentation.ofTheory pres frame

/-- Extend a presentation by additional rules/equations (used for quotients and imports). -/
def extendPresentation {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    (base extra : Presentation arity) : Presentation arity where
  Site := Sum base.Site extra.Site
  rule := Sum.elim base.rule extra.rule

/-- Every `SourceInterpretation` accompanied by judgment templates, open proofs of the mapped
rules, and caller-frame specialization is an arrow `G ⟶ H` in `ContextualPresentation`. -/
def toTypedArrow {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature srcRules))}
    {arity' : Head' → List (MetaArity (typedSignature tgtRules))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (typedSignature srcRules)} {B : Frame (typedSignature tgtRules)}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (typedSignature tgtRules)
        (mapArities I.typed.sortMap (arity h))) (arity' (head h)) [])
    (proof : ∀ i, OpenProof Q ((toTypedJudgmentMap I head arguments).inference (P.rule i)))
    (assign : Assignment ((toTypedJudgmentMap I head arguments).frame A).arity B.arity) :
    typedPresentation srcRules P A ⟶ typedPresentation tgtRules Q B where
  forms := toTypedJudgmentMap I head arguments
  proof := proof
  assign := assign

/-- Erased counterpart of `toTypedArrow`, directly using `I.erased : DerivedSigMor`. -/
def toErasedArrow {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (aritySignature srcArities))}
    {arity' : Head' → List (MetaArity (aritySignature tgtArities))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (aritySignature srcArities)} {B : Frame (aritySignature tgtArities)}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (aritySignature tgtArities)
        (mapArities I.erased.sortMap (arity h))) (arity' (head h)) [])
    (proof : ∀ i, OpenProof Q ((toErasedJudgmentMap I head arguments).inference (P.rule i)))
    (assign : Assignment ((toErasedJudgmentMap I head arguments).frame A).arity B.arity) :
    erasedPresentation srcArities P A ⟶ erasedPresentation tgtArities Q B where
  forms := toErasedJudgmentMap I head arguments
  proof := proof
  assign := assign

/-! ## All six source constructs as arrows in `ContextualPresentation` -/

/-- (1) **Replacement** arrow (`SourceInterpretation.ofReplacement`) in `ContextualPresentation`. -/
def replacementArrow (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hMatch : ∀ (idx : Fin rules.length), (rules.get idx).label = old.label → rules.get idx = old)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature rules))}
    {arity' : Head' → List (MetaArity (typedSignature (replaceRules rules old new)))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (typedSignature rules)} {B : Frame (typedSignature (replaceRules rules old new))}
    (head : Head → Head')
    (carries : ∀ h,
      mapArities (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh).typed.sortMap
        (arity h) = arity' (head h))
    (proof : ∀ i, OpenProof Q
      ((toTypedHeadMap (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh)
        head carries).inference (P.rule i)))
    (assign : Assignment
      ((toTypedHeadMap (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh)
        head carries).frame A).arity B.arity) :
    typedPresentation rules P A ⟶ typedPresentation (replaceRules rules old new) Q B where
  forms := toTypedHeadMap (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh)
    head carries
  proof := proof
  assign := assign

/-- (2) **Rename / Export** arrow (`SourceInterpretation.ofRename`) in `ContextualPresentation`. -/
def renameArrow (rules : List GrammarRule) (old target : String)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature rules))}
    {arity' : Head' → List (MetaArity (typedSignature (rules.map (renameGrammarRuleSort old target))))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (typedSignature rules)}
    {B : Frame (typedSignature (rules.map (renameGrammarRuleSort old target)))}
    (head : Head → Head')
    (carries : ∀ h,
      mapArities (SourceInterpretation.ofRename rules old target).typed.sortMap (arity h) =
        arity' (head h))
    (proof : ∀ i, OpenProof Q
      ((toTypedHeadMap (SourceInterpretation.ofRename rules old target) head carries).inference (P.rule i)))
    (assign : Assignment
      ((toTypedHeadMap (SourceInterpretation.ofRename rules old target) head carries).frame A).arity B.arity) :
    typedPresentation rules P A ⟶ typedPresentation (rules.map (renameGrammarRuleSort old target)) Q B where
  forms := toTypedHeadMap (SourceInterpretation.ofRename rules old target) head carries
  proof := proof
  assign := assign

/-- (3) **Import / Inclusion** arrow (`SourceInterpretation.ofImport`) in `ContextualPresentation`,
discharging every imported rule directly via `embedRule : P.Site → Q.Site` and `at_site`. -/
def importArrow (srcRules tgtRules : List GrammarRule)
    (embedOp : Fin srcRules.length → Fin tgtRules.length)
    (hEq : ∀ idx, tgtRules.get (embedOp idx) = srcRules.get idx)
    (hArities : ∀ p, p ∈ declaredArities tgtRules → p ∈ declaredArities srcRules)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature srcRules))}
    {arity' : Head' → List (MetaArity (typedSignature tgtRules))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (typedSignature srcRules)} {B : Frame (typedSignature tgtRules)}
    (head : Head → Head')
    (carries : ∀ h,
      mapArities (SourceInterpretation.ofImport srcRules tgtRules embedOp hEq hArities).typed.sortMap
        (arity h) = arity' (head h))
    (embedRule : P.Site → Q.Site)
    (hRule : ∀ i, Q.rule (embedRule i) =
      (toTypedHeadMap (SourceInterpretation.ofImport srcRules tgtRules embedOp hEq hArities)
        head carries).inference (P.rule i))
    (assign : Assignment
      ((toTypedHeadMap (SourceInterpretation.ofImport srcRules tgtRules embedOp hEq hArities)
        head carries).frame A).arity B.arity) :
    typedPresentation srcRules P A ⟶ typedPresentation tgtRules Q B where
  forms := toTypedHeadMap (SourceInterpretation.ofImport srcRules tgtRules embedOp hEq hArities) head carries
  proof i := by
    rw [← hRule i]
    exact at_site Q (embedRule i)
  assign := assign

/-- (4) **Derived-operation** arrow (`SourceInterpretation.ofDerived`) in `ContextualPresentation`:
supports arbitrary multi-operation and binder-introducing templates whose images are admissible
via open derivations in the target presentation. -/
def derivedOpArrow {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (sortMap : TypeExpr → TypeExpr) (sortNameMap : String → String)
    (typed : DerivedSigMor (typedSignature srcRules) (typedSignature tgtRules))
    (erased : DerivedSigMor (aritySignature srcArities) (aritySignature tgtArities))
    (unitRename : String → String)
    (childPath : String → Nat → Option (List Nat))
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature srcRules))}
    {arity' : Head' → List (MetaArity (typedSignature tgtRules))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (typedSignature srcRules)} {B : Frame (typedSignature tgtRules)}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (typedSignature tgtRules)
        (mapArities typed.sortMap (arity h))) (arity' (head h)) [])
    (proof : ∀ i, OpenProof Q
      ((toTypedJudgmentMap
        (SourceInterpretation.ofDerived sortMap sortNameMap typed erased unitRename childPath)
        head arguments).inference (P.rule i)))
    (assign : Assignment
      ((toTypedJudgmentMap
        (SourceInterpretation.ofDerived sortMap sortNameMap typed erased unitRename childPath)
        head arguments).frame A).arity B.arity) :
    typedPresentation srcRules P A ⟶ typedPresentation tgtRules Q B :=
  toTypedArrow (SourceInterpretation.ofDerived sortMap sortNameMap typed erased unitRename childPath)
    head arguments proof assign

/-- (5a) **Equational quotient** arrow in `ContextualPresentation`: keeps the binding signature
unchanged (`DerivedSigMor.ident`) and adjoins extra equations/rules `extra`, justifying every
base rule automatically by `at_site _ (.inl i)`. -/
def equationalQuotientArrow (rules : List GrammarRule) {Head : Type}
    {arity : Head → List (MetaArity (typedSignature rules))}
    (P extra : Presentation arity) (A : Frame (typedSignature rules)) :
    typedPresentation rules P A ⟶ typedPresentation rules (extendPresentation P extra) A where
  forms := JudgmentMap.ident arity
  proof i := by
    rw [JudgmentMap.inference_ident]
    exact at_site (extendPresentation P extra) (.inl i)
  assign := DerivedSigMor.identityAssignment A.arity

/-- (5b) **Collapse / Quotient** arrow (`SourceInterpretation.ofQuotient`) in
`ContextualPresentation`: supports non-injective sort and constructor identifications. -/
def collapseQuotientArrow {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (sortMap : TypeExpr → TypeExpr) (sortNameMap : String → String)
    (typed : DerivedSigMor (typedSignature srcRules) (typedSignature tgtRules))
    (erased : DerivedSigMor (aritySignature srcArities) (aritySignature tgtArities))
    (unitRename : String → String)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature srcRules))}
    {arity' : Head' → List (MetaArity (typedSignature tgtRules))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (typedSignature srcRules)} {B : Frame (typedSignature tgtRules)}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (typedSignature tgtRules)
        (mapArities typed.sortMap (arity h))) (arity' (head h)) [])
    (proof : ∀ i, OpenProof Q
      ((toTypedJudgmentMap
        (SourceInterpretation.ofQuotient sortMap sortNameMap typed erased unitRename)
        head arguments).inference (P.rule i)))
    (assign : Assignment
      ((toTypedJudgmentMap
        (SourceInterpretation.ofQuotient sortMap sortNameMap typed erased unitRename)
        head arguments).frame A).arity B.arity) :
    typedPresentation srcRules P A ⟶ typedPresentation tgtRules Q B :=
  toTypedArrow (SourceInterpretation.ofQuotient sortMap sortNameMap typed erased unitRename)
    head arguments proof assign

/-! ## Composition, preservation, and (6) Ind-diagram transport -/

/-- Underlying syntax morphism of a `SourceInterpretation`-backed arrow is literally the
`SourceInterpretation`'s `DerivedSigMor`. -/
theorem toTypedArrow_objectMap {srcRules tgtRules : List GrammarRule}
    {srcArities tgtArities : List (String × Nat)}
    (I : SourceInterpretation srcRules tgtRules srcArities tgtArities)
    {Head Head' : Type}
    {arity : Head → List (MetaArity (typedSignature srcRules))}
    {arity' : Head' → List (MetaArity (typedSignature tgtRules))}
    {P : Presentation arity} {Q : Presentation arity'}
    {A : Frame (typedSignature srcRules)} {B : Frame (typedSignature tgtRules)}
    (head : Head → Head')
    (arguments : (h : Head) →
      Args (Mettapedia.OSLF.Binding.withMetas (typedSignature tgtRules)
        (mapArities I.typed.sortMap (arity h))) (arity' (head h)) [])
    (proof : ∀ i, OpenProof Q ((toTypedJudgmentMap I head arguments).inference (P.rule i)))
    (assign : Assignment ((toTypedJudgmentMap I head arguments).frame A).arity B.arity) :
    (toTypedArrow I head arguments proof assign).objectMap = I.typed := rfl

/-- Composing two `SourceInterpretation`-backed arrows in `ContextualPresentation` has
underlying syntax morphism equal to `(I.comp J).typed` (`I.typed.comp J.typed`). -/
theorem comp_objectMap {r₁ r₂ r₃ : List GrammarRule}
    {a₁ a₂ a₃ : List (String × Nat)}
    (I : SourceInterpretation r₁ r₂ a₁ a₂) (J : SourceInterpretation r₂ r₃ a₂ a₃)
    {H₁ H₂ H₃ : Type}
    {ar₁ : H₁ → List (MetaArity (typedSignature r₁))}
    {ar₂ : H₂ → List (MetaArity (typedSignature r₂))}
    {ar₃ : H₃ → List (MetaArity (typedSignature r₃))}
    {P₁ : Presentation ar₁} {P₂ : Presentation ar₂} {P₃ : Presentation ar₃}
    {F₁ : Frame (typedSignature r₁)} {F₂ : Frame (typedSignature r₂)} {F₃ : Frame (typedSignature r₃)}
    (f : typedPresentation r₁ P₁ F₁ ⟶ typedPresentation r₂ P₂ F₂)
    (g : typedPresentation r₂ P₂ F₂ ⟶ typedPresentation r₃ P₃ F₃)
    (hf : f.objectMap = I.typed) (hg : g.objectMap = J.typed) :
    (f ≫ g).objectMap = (I.comp J).typed := by
  change f.objectMap.comp g.objectMap = I.typed.comp J.typed
  rw [hf, hg]

/-- Any `SourceInterpretation`-backed arrow carries closed derivations (`Holds`) soundly
from source presentation `G` to target presentation `H`. -/
theorem arrow_preserves_holds {G H : ContextualPresentation} (f : G ⟶ H)
    {j : G.Fact} (h : G.rules.Holds j) :
    H.rules.Holds (f.judgment j) :=
  (ContextualBaseChange.answer_iff H.rules (f.judgment j)).mp
    (ContextualBaseChange.specialize H.rules f.assign
      ((ContextualBaseChange.answer_iff H.rules (f.forms.judgment j)).mpr
        ((forgetHypotheses f.forms f.proof).holds h)))

/-- (6) **Ind-diagram arrow**: any `SourceInterpretation`-backed arrow representing an
ind-morphism between `IndDiagram ContextualPresentation`s carries compiled answers soundly. -/
theorem indCarried {X Y : IndDiagram ContextualPresentation} {f : X.value ⟶ Y.value}
    {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j} (rep : Represents f i j a)
    {x : (X.F.obj i).Fact} (yes : ContextualPresentation.Answer X i x) :
    ContextualPresentation.Answer Y j (a.judgment x) :=
  carried rep yes

/-- Stage functor preserves composition for every pair of `SourceInterpretation`-backed arrows. -/
theorem stages_map_comp {G H K : ContextualPresentation} (f : G ⟶ H) (g : H ⟶ K) :
    stages.map (f ≫ g) = stages.map f ≫ stages.map g :=
  stages.map_comp f g

#print axioms replacementArrow
#print axioms renameArrow
#print axioms importArrow
#print axioms derivedOpArrow
#print axioms equationalQuotientArrow
#print axioms collapseQuotientArrow
#print axioms comp_objectMap
#print axioms arrow_preserves_holds
#print axioms indCarried
#print axioms stages_map_comp

end Mettapedia.GSLT.Compilation.Correctness.SourceTheoryInterpretation
