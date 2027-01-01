module

public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck
public import Mettapedia.OSLF.MeTTaIL.ScopedReduction

/-!
# The checked step: the entry for authored presentations

The raw contextual engine (`Engine.rewriteStepWithPremisesUsing`, with `ContextualStep.rewriteAt` and
`ReflectiveSubstitution.applyBindingsForRule` beneath it) evaluates a presentation without checking it: it is an
evaluator for presentations already known to be well-formed, and it never consults `LanguageDef.Source.validate`. Run on one
that is not well-formed, it can emit terms the presentation does not describe. A rule that splices a bag rest as a
vector rest emits a vector whose rest is still open, and a later match reads that vector as if the rest were empty
(`CollectionTailBoundary`).

`step?` is the entry for an authored presentation. It steps a presentation only when
`WellFormedCheck.checkWellFormed` accepts it against the relation signatures, the judgment that the compiler's
correctness theorem assumes, and it refuses every other presentation. A presentation it steps is well-formed
(`wellFormed_of_step?_eq_some`). Its alternatives use the fixed-input reference action
at depth one (`step?_mem_iff`), which retains the binding sites of premise outputs.
On aligned languages they are also the raw engine's list, in order
(`step?_eq_raw_of_aligned`). Refusal concerns the presentation (`step?_eq_none_iff`).

The check is sound, not known complete: `step?` may refuse a well-formed presentation that the check does not read,
never the converse.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.CheckedStep

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv rewriteStepWithPremisesUsing)
open Mettapedia.OSLF.MeTTaIL.ScopedReduction (reductsUsing)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck (checkWellFormed wellFormed_of_check)
open Mettapedia.GSLT.Compilation.Uniform.Totality (WellFormed)

/-- **The checked step**: the engine's one-step reducts of a term, for a presentation that the well-formedness check
accepts against the relation signatures, and `none` for any other presentation. -/
def step? (signatures : List LogicRelationDecl) (relations : RelationEnv) (language : LanguageDef.Source) (term : Pattern) :
    Option (List Pattern) :=
  if checkWellFormed signatures language then some (reductsUsing relations language 1 term) else none

theorem step?_eq_some_iff {signatures : List LogicRelationDecl} {relations : RelationEnv} {language : LanguageDef.Source}
    {term : Pattern} {reducts : List Pattern} :
    step? signatures relations language term = some reducts ↔
      checkWellFormed signatures language = true ∧ reductsUsing relations language 1 term = reducts := by
  unfold step?
  split <;> simp_all

theorem step?_mem_iff {signatures : List LogicRelationDecl} {relations : RelationEnv} {language : LanguageDef.Source}
    {term : Pattern} {results : List Pattern} (answered : step? signatures relations language term = some results)
    (target : Pattern) :
    target ∈ results ↔ Mettapedia.OSLF.MeTTaIL.ScopedReduction.StepAt relations language 1 term target := by
  rw [← (step?_eq_some_iff.mp answered).2]
  exact Mettapedia.OSLF.MeTTaIL.ScopedReduction.mem_reducts_iff_stepAt _ _

theorem step?_eq_raw_of_aligned {signatures : List LogicRelationDecl} {relations : RelationEnv}
    {language : LanguageDef.Source} {term : Pattern} (formed : checkWellFormed signatures language = true)
    (aligned : ReferenceProfile language) :
    step? signatures relations language term = some (rewriteStepWithPremisesUsing relations language term) :=
  step?_eq_some_iff.mpr ⟨formed, Mettapedia.OSLF.MeTTaIL.ScopedReduction.root_eq_of_aligned _ _ aligned term⟩

theorem step?_eq_none_iff {signatures : List LogicRelationDecl} {relations : RelationEnv} {language : LanguageDef.Source}
    {term : Pattern} :
    step? signatures relations language term = none ↔ checkWellFormed signatures language = false := by
  unfold step?
  split <;> simp_all

/-- **A presentation the checked step answers for is well-formed.** -/
theorem wellFormed_of_step?_eq_some {signatures : List LogicRelationDecl} {relations : RelationEnv}
    {language : LanguageDef.Source} {term : Pattern} {reducts : List Pattern}
    (answered : step? signatures relations language term = some reducts) : WellFormed signatures language :=
  wellFormed_of_check (step?_eq_some_iff.mp answered).1

namespace Controls

def ty : TypeExpr := .base "T"
def bagTy : TypeExpr := .collection .hashBag ty
def vecTy : TypeExpr := .collection .vec ty

def declare (name : String) (param : Option TypeExpr) : GrammarRule :=
  { label := name, category := "T",
    params := param.toList.map (TermParam.simple "item"),
    syntaxPattern := [.terminal name] ++ param.toList.map (fun _ => .nonTerminal "item"),
    collectionRepresentation := .wrapped }

/-- A bag rest spliced in as a vector rest. -/
def pack : RewriteRule :=
  { name := "pack", typeContext := [("x", ty), ("tail", bagTy)], premises := [],
    left := .apply "f" [.collection .hashBag [.fvar "x"] (some "tail")],
    right := .apply "g" [.collection .vec [.fvar "x"] (some "tail")] }

def one : RewriteRule :=
  { name := "one", typeContext := [("x", ty)], premises := [],
    left := .apply "g" [.collection .vec [.fvar "x"] none],
    right := .apply "h" [.fvar "x"] }

def packLanguage : LanguageDef.Source :=
  { LanguageDef.Source.empty "rekindedTail" with
    types := [TypeDecl.plain "T"],
    terms := [declare "f" (some bagTy), declare "g" (some vecTy), declare "h" (some ty),
      declare "a" none, declare "b" none],
    rewrites := [pack, one] }

/-- The same bag rest spliced in as a bag rest. -/
def repack : RewriteRule :=
  { pack with name := "repack", right := .apply "g" [.collection .hashBag [.fvar "x"] (some "tail")] }

def repackLanguage : LanguageDef.Source :=
  { LanguageDef.Source.empty "sameKindTail" with
    types := [TypeDecl.plain "T"],
    terms := [declare "f" (some bagTy), declare "g" (some bagTy), declare "a" none, declare "b" none],
    rewrites := [repack] }

def nounA : Pattern := .apply "a" []
def nounB : Pattern := .apply "b" []
def source : Pattern := .apply "f" [.collection .hashBag [nounA, nounB] none]

/-- **Negative**: validation accepts the re-kinding rule, and the unchecked engine emits vectors whose rest is still
open; the checked step refuses the presentation. -/
theorem pack_refused :
    packLanguage.validate = [] ∧
      rewriteStepWithPremisesUsing RelationEnv.empty packLanguage source =
        [.apply "g" [.collection .vec [nounA] (some "tail")], .apply "g" [.collection .vec [nounB] (some "tail")]] ∧
      step? [] RelationEnv.empty packLanguage source = none := by
  decide_cbv

/-- **Positive**: the same rest spliced in as a bag is stepped, with the rest filled in. -/
theorem repack_steps :
    step? [] RelationEnv.empty repackLanguage source =
      some [.apply "g" [.collection .hashBag [nounA, nounB] none], .apply "g" [.collection .hashBag [nounB, nounA] none]] := by
  decide_cbv

theorem repack_wellFormed : WellFormed [] repackLanguage :=
  wellFormed_of_step?_eq_some repack_steps

end Controls

end Mettapedia.GSLT.Compilation.Uniform.CheckedStep
